//! Run the passes before congruence lowering again on one rule, top-level
//! action, or merge, so that a lift can ask what those passes made of it.
//!
//! No pass keeps what it produced. A lift is given only the program proofs
//! are checked against, called the checking program here: the user's program,
//! typechecked and in [proof normal form](crate::proofs::proof_normal_form),
//! as it is before any pass.

use super::PASSES;
use super::construct_into::construct_into;
use super::flatten::{Source, flat_actions, flat_merge, flat_rule};
use crate::ast::{
    ResolvedAction, ResolvedActions, ResolvedFunctionDecl, ResolvedMerge, ResolvedNCommand,
    ResolvedRule,
};
use crate::passes::globals::GlobalTables;
use crate::util::HashMap;
use std::cell::RefCell;
use std::rc::Rc;

/// An action list after the passes before congruence lowering.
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

/// One rule of the checking program at each pass before congruence lowering.
struct Rule {
    /// The rule as each of those passes takes it, by the pass's index in
    /// [`PASSES`]. The first is the rule as written.
    before: [Rc<ResolvedRule>; 3],
    /// The rule after all of them, which congruence lowering takes.
    lowered: Rc<ResolvedRule>,
    head: Head,
}

/// The rules, top-level actions, and merges of a checking program after the
/// passes before congruence lowering. Each is lowered when first asked for,
/// and kept.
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
            // A lift is given the checking program alone, not the tables the
            // program that ran stored its globals in: a lowered program can
            // be printed and run again by an e-graph that never saw them.
            // The names do not matter, since lifting drops every read of a
            // global's table from a proof.
            tables: GlobalTables::for_program(program),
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

    /// The rule named `name` as the pass at `pass` of [`PASSES`] takes it.
    /// Panics if the program has no such rule or the pass comes after
    /// congruence lowering.
    pub(crate) fn rule_before(&self, pass: usize, name: &str) -> Rc<ResolvedRule> {
        let rule = self.staged_rule(name);
        let rule = rule.unwrap_or_else(|| {
            let pass = PASSES[pass].name;
            panic!("lifting {pass}: a proof names no rule {name}")
        });
        rule.before[pass].clone()
    }
}
