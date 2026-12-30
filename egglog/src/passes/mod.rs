#![doc = include_str!("mod.md")]

pub(crate) mod congruence;
pub(crate) mod construct_into;
pub(crate) mod flatten;
pub(crate) mod globals;
#[cfg(test)]
mod pass_snapshots;
pub(crate) mod provenance;

use crate::ast::remove_globals::{GlobalTables, remove_globals};
use crate::ast::{
    ResolvedAction, ResolvedActions, ResolvedFunctionDecl, ResolvedMerge, ResolvedNCommand,
    ResolvedRule,
};
use crate::proofs::proof_builder::ProofBuilder;
use crate::util::{HashMap, SymbolGen};
use construct_into::{construct_into, construct_into_program};
use flatten::{Source, flat_actions, flat_merge, flat_rule, flatten_program};
use std::cell::RefCell;
use std::rc::Rc;

/// One pass between a checking program and congruence lowering.
pub(crate) struct Pass {
    pub(crate) name: &'static str,
    /// Run the pass over the next commands of a program. The generator and
    /// the global tables are as the commands before them left them.
    pub(crate) lower:
        fn(Vec<ResolvedNCommand>, &mut SymbolGen, &mut GlobalTables) -> Vec<ResolvedNCommand>,
    /// Rewrite proofs about the program after the pass into proofs about the
    /// program before it, whose rule of a name the first argument gives.
    pub(crate) lift: fn(&dyn Fn(&str) -> Rc<ResolvedRule>, &mut ProofBuilder),
}

/// The passes [`lower`] runs, in order.
pub(crate) const PASSES: [Pass; 3] = [
    Pass {
        name: "global_lowering",
        lower: remove_globals,
        lift: globals::lift,
    },
    Pass {
        name: "flattening",
        lower: |program, _, _| flatten_program(program),
        lift: flatten::lift,
    },
    Pass {
        name: "construct_into",
        lower: |program, _, _| construct_into_program(program),
        // A proof about the result is one about the program before.
        lift: |_, _| {},
    },
];

/// Lower the next commands of a checking program to the commands congruence
/// lowering takes. `tables` holds the globals of the commands before them.
pub(crate) fn lower(
    program: Vec<ResolvedNCommand>,
    names: &mut SymbolGen,
    tables: &mut GlobalTables,
) -> Vec<ResolvedNCommand> {
    let passes = PASSES.iter();
    passes.fold(program, |program, pass| {
        (pass.lower)(program, names, tables)
    })
}

/// An action list as congruence lowering takes it.
struct Head {
    actions: Rc<ResolvedActions>,
    /// Where the action list as written states each of `actions`.
    sources: Vec<Source>,
}

impl Head {
    /// `flat` is the action list after flattening, and `sources` the source
    /// of each of its actions.
    fn new(flat: &ResolvedActions, sources: &[Source]) -> Self {
        let (actions, origins) = construct_into(flat);
        let origins = origins.into_iter();
        Self {
            actions: Rc::new(actions),
            sources: origins.map(|origin| sources[origin].clone()).collect(),
        }
    }
}

/// One rule of a checking program through the passes of [`lower`].
struct Rule {
    /// The rule before each of [`PASSES`].
    before: [Rc<ResolvedRule>; 3],
    /// After every pass.
    lowered: Rc<ResolvedRule>,
    head: Head,
}

/// What [`lower`] makes of a checking program, recomputed from the program a
/// rule, a top-level action, or a merge at a time.
pub(crate) struct Lowered<'a> {
    tables: GlobalTables,
    rules: HashMap<&'a str, &'a ResolvedRule>,
    functions: HashMap<&'a str, &'a ResolvedFunctionDecl>,
    actions: Vec<&'a ResolvedAction>,
    lowered_rules: RefCell<HashMap<String, Rc<Rule>>>,
    lowered_actions: RefCell<HashMap<usize, Rc<Head>>>,
    lowered_merges: RefCell<HashMap<String, Rc<ResolvedMerge>>>,
}

impl<'a> Lowered<'a> {
    /// `program` is a checking program. The tables of its globals are named
    /// afresh, so their names can differ from those of the program that ran.
    pub(crate) fn new(program: &'a [ResolvedNCommand]) -> Self {
        let mut rules = HashMap::default();
        let mut functions = HashMap::default();
        let mut actions = Vec::new();
        for command in program {
            match command {
                ResolvedNCommand::NormRule { rule } => {
                    rules.entry(rule.name.as_str()).or_insert(rule);
                }
                ResolvedNCommand::Function(function) => {
                    functions.insert(function.name.as_str(), function);
                }
                ResolvedNCommand::CoreAction(action) => actions.push(action),
                _ => {}
            }
        }
        Self {
            tables: GlobalTables::of(program),
            rules,
            functions,
            actions,
            lowered_rules: RefCell::default(),
            lowered_actions: RefCell::default(),
            lowered_merges: RefCell::default(),
        }
    }

    /// The program's rule named `name`, as written.
    pub(crate) fn source_rule(&self, name: &str) -> Option<&'a ResolvedRule> {
        self.rules.get(name).copied()
    }

    fn staged_rule(&self, name: &str) -> Option<Rc<Rule>> {
        if let Some(rule) = self.lowered_rules.borrow().get(name) {
            return Some(rule.clone());
        }
        let source = self.source_rule(name)?;
        let tables = self.tables.rule(source.clone());
        let (flat, sources) = flat_rule(&tables);
        let head = Head::new(&flat.head, &sources);
        let lowered = ResolvedRule {
            head: (*head.actions).clone(),
            ..flat.clone()
        };
        let rule = Rc::new(Rule {
            before: [source.clone(), tables, flat].map(Rc::new),
            lowered: Rc::new(lowered),
            head,
        });
        let mut rules = self.lowered_rules.borrow_mut();
        rules.insert(name.to_owned(), rule.clone());
        Some(rule)
    }

    /// The rule named `name` as congruence lowering takes it.
    pub(crate) fn rule(&self, name: &str) -> Option<Rc<ResolvedRule>> {
        Some(self.staged_rule(name)?.lowered.clone())
    }

    /// Where the rule named `name` states, as written, the action at `index`
    /// of the head congruence lowering takes.
    pub(crate) fn rule_source(&self, name: &str, index: usize) -> Option<Source> {
        self.staged_rule(name)?.head.sources.get(index).cloned()
    }

    fn staged_action(&self, index: usize) -> Option<Rc<Head>> {
        if let Some(head) = self.lowered_actions.borrow().get(&index) {
            return Some(head.clone());
        }
        let source = *self.actions.get(index)?;
        let action = self.tables.top_level(source.clone());
        let (flat, mut sources) = flat_actions(&ResolvedActions::singleton(action));
        // A global's binding became a `set` of its row, whose value is the
        // second operand where the binding's is the first.
        if matches!(source, ResolvedAction::Let(..)) {
            for (_, path) in &mut sources {
                path.iter_mut().take(1).for_each(|operand| *operand = 0);
            }
        }
        let head = Rc::new(Head::new(&flat, &sources));
        let mut actions = self.lowered_actions.borrow_mut();
        actions.insert(index, head.clone());
        Some(head)
    }

    /// The program's top-level action at `index` as congruence lowering takes
    /// it.
    pub(crate) fn action(&self, index: usize) -> Option<Rc<ResolvedActions>> {
        Some(self.staged_action(index)?.actions.clone())
    }

    /// The path at which the program's top-level action at `index` states, as
    /// written, the action at `position` of the list congruence lowering
    /// takes for it.
    pub(crate) fn action_path(&self, index: usize, position: usize) -> Option<Vec<usize>> {
        let head = self.staged_action(index)?;
        let (_, path) = head.sources.get(position)?;
        Some(path.clone())
    }

    /// The merge of `function` as congruence lowering takes it.
    pub(crate) fn merge(&self, function: &str) -> Option<Rc<ResolvedMerge>> {
        if let Some(merge) = self.lowered_merges.borrow().get(function) {
            return Some(merge.clone());
        }
        let merge = self.functions.get(function)?.merge.clone()?;
        let merge = Rc::new(flat_merge(&self.tables.merge(merge)));
        let mut merges = self.lowered_merges.borrow_mut();
        merges.insert(function.to_owned(), merge.clone());
        Some(merge)
    }

    /// Lift proofs about the program congruence lowering takes to proofs
    /// about the program as written, undoing the passes of [`lower`] last to
    /// first.
    pub(crate) fn lift(&self, proofs: &mut ProofBuilder) {
        for (index, pass) in PASSES.iter().enumerate().rev() {
            let before = |name: &str| {
                let rule = self.staged_rule(name);
                let rule = rule.unwrap_or_else(|| {
                    panic!("lifting {}: a proof names no rule {name}", pass.name)
                });
                rule.before[index].clone()
            };
            (pass.lift)(&before, proofs);
        }
    }
}
