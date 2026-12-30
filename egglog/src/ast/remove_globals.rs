//! Replace global bindings and references with writes and reads of a shared
//! table for each sort, keyed by the binding name.
//! This requires type information, so it is done after type checking.
//! A rule reads each global it mentions once, in a query fact that binds a
//! fresh variable.

use crate::util::INTERNAL_SYMBOL_PREFIX;
use crate::*;
use crate::{core::ResolvedCall, typechecking::FuncType, util::IndexMap};
use egglog_ast::generic_ast::{GenericAction, GenericExpr, GenericFact, GenericRule};

/// Storage assigned by global desugaring. `push`/`pop` clone and restore this
/// with the rest of the type information.
#[derive(Clone, Debug, Default)]
pub(crate) struct GlobalTables {
    tables: HashMap<String, Arc<FuncType>>,
    pub(crate) bindings: HashMap<String, Arc<FuncType>>,
}

impl GlobalTables {
    /// The tables global lowering gives the globals `program` binds at its
    /// top level. Their names are generated afresh, so they differ from those
    /// of any other lowering of `program`.
    pub(crate) fn of(program: &[ResolvedNCommand]) -> Self {
        let mut tables = Self::default();
        let mut remover = GlobalRemover {
            fresh: &mut SymbolGen::new(INTERNAL_SYMBOL_PREFIX.to_owned()),
            globals: &mut tables,
            declarations: vec![],
        };
        for command in program {
            if let GenericNCommand::CoreAction(GenericAction::Let(span, name, _))
            | GenericNCommand::LetBegin(span, name, _) = command
            {
                remover.bind(span, name);
            }
        }
        tables
    }

    fn read(&self, span: Span, var: &ResolvedVar) -> ResolvedExpr {
        GenericExpr::Call(
            span.clone(),
            ResolvedCall::Func(self.bindings[&var.name].clone()),
            vec![GenericExpr::Lit(span, Literal::String(var.name.clone()))],
        )
    }

    fn replace_global_vars(&self, expr: ResolvedExpr) -> ResolvedExpr {
        match expr.get_global_var() {
            Some(var) => self.read(expr.span(), &var),
            None => expr,
        }
    }

    pub(crate) fn expr(&self, expr: ResolvedExpr) -> ResolvedExpr {
        expr.visit_exprs(&mut |expr| self.replace_global_vars(expr))
    }

    fn action(&self, action: ResolvedAction) -> ResolvedAction {
        action.visit_exprs(&mut |expr| self.replace_global_vars(expr))
    }

    /// Lower a merge of a program whose globals all have tables.
    pub(crate) fn merge(&self, merge: ResolvedMerge) -> ResolvedMerge {
        merge.visit_exprs(&mut |expr| self.replace_global_vars(expr))
    }

    /// The row holding the global `name`, as a table and a key.
    fn row(&self, span: &Span, name: &ResolvedVar) -> (ResolvedCall, Vec<ResolvedExpr>) {
        let table = ResolvedCall::Func(self.bindings[&name.name].clone());
        let key = GenericExpr::Lit(span.clone(), Literal::String(name.name.clone()));
        (table, vec![key])
    }

    /// Lower a top-level action of a program whose globals all have tables.
    pub(crate) fn top_level(&self, action: ResolvedAction) -> ResolvedAction {
        match action {
            GenericAction::Let(span, name, expr) => {
                let (table, key) = self.row(&span, &name);
                GenericAction::Set(span, table, key, self.expr(expr))
            }
            action => self.action(action),
        }
    }

    /// Lower a rule of a program whose globals all have tables. The result
    /// depends on the rule alone.
    pub(crate) fn rule(&self, rule: ResolvedRule) -> ResolvedRule {
        let globals = mentioned_globals(&rule.body, &rule.head);
        if globals.is_empty() {
            return rule;
        }
        let mut taken = HashSet::default();
        for fact in &rule.body {
            fact.visit_vars(&mut |_, var| {
                taken.insert(var.name.clone());
            });
        }
        rule.head.visit_vars(&mut |_, var| {
            taken.insert(var.name.clone());
        });
        let stem = format!("{INTERNAL_SYMBOL_PREFIX}global-");
        let mut names = SymbolGen::apart_from(&stem, &taken);
        // The variable bound to each global the rule mentions, by the
        // global's name.
        let bound: IndexMap<String, (ResolvedVar, ResolvedExpr)> = globals
            .into_iter()
            .map(|global| {
                let local = ResolvedVar {
                    name: names.fresh(&global.name),
                    sort: global.sort.clone(),
                    is_global_ref: false,
                };
                let local = GenericExpr::Var(rule.span.clone(), local);
                (global.name.clone(), (global, local))
            })
            .collect();
        let reads = bound.values().map(|(global, local)| {
            GenericFact::Eq(local.span(), self.read(local.span(), global), local.clone())
        });
        let mut localize = |expr: ResolvedExpr| match expr.get_global_var() {
            Some(global) => bound[&global.name].1.clone(),
            None => expr,
        };
        let facts = rule.body.into_iter();
        let facts = facts.map(|fact| fact.visit_exprs(&mut localize));
        GenericRule {
            body: reads.chain(facts).collect(),
            head: rule.head.visit_exprs(&mut localize),
            ..rule
        }
    }
}

struct GlobalRemover<'a> {
    fresh: &'a mut SymbolGen,
    globals: &'a mut GlobalTables,
    declarations: Vec<ResolvedNCommand>,
}

/// Lower globals directly to one table per sort, keyed by the binding's name:
///
/// ```ignore
/// (let $x 3)
/// (let $y (+ $x 1))
/// ```
/// becomes
/// ```ignore
/// (function @Globals_i64 (String) i64 :no-merge :internal-role global)
/// (set (@Globals_i64 "$x") 3)
/// (set (@Globals_i64 "$y") (+ (@Globals_i64 "$x") 1))
/// ```
/// A rule's query starts with one fact for each global the rule mentions, in
/// the order it first mentions them, binding a fresh variable to the global's
/// row. That variable replaces the global throughout the rule, so its actions
/// do not look up mutable tables:
///
/// ```ignore
/// (rule ((= x (F $g))) ((G x $g)))
/// ```
/// becomes
/// ```ignore
/// (rule ((= (@Globals_E "$g") g1) (= x (F g1))) ((G x g1)))
/// ```
/// Names must be checked before this pass.
pub(crate) fn remove_globals(
    prog: Vec<ResolvedNCommand>,
    fresh: &mut SymbolGen,
    globals: &mut GlobalTables,
) -> Vec<ResolvedNCommand> {
    let mut remover = GlobalRemover {
        fresh,
        globals,
        declarations: vec![],
    };
    let commands = prog
        .into_iter()
        .flat_map(|cmd| remover.remove_globals_cmd(cmd))
        .collect::<Vec<_>>();
    remover.declarations.extend(commands);
    remover.declarations
}

/// The globals a rule with query `body` and actions `head` mentions, in the
/// order it first mentions them.
pub(crate) fn mentioned_globals(body: &[ResolvedFact], head: &ResolvedActions) -> Vec<ResolvedVar> {
    let mut globals: IndexMap<String, ResolvedVar> = IndexMap::default();
    let mut mention = |var: &ResolvedVar| {
        // Type checking marks let binders as local, so only references to
        // globals are kept.
        if var.is_global_ref && !globals.contains_key(&var.name) {
            globals.insert(var.name.clone(), var.clone());
        }
    };
    for fact in body {
        match fact {
            GenericFact::Eq(_, lhs, rhs) => {
                lhs.vars().chain(rhs.vars()).for_each(|var| mention(&var))
            }
            GenericFact::Fact(expr) => expr.vars().for_each(|var| mention(&var)),
        }
    }
    head.visit_vars(&mut |_, var| mention(var));
    globals.into_values().collect()
}

impl GlobalRemover<'_> {
    fn bind(&mut self, span: &Span, name: &ResolvedVar) -> (ResolvedCall, Vec<ResolvedExpr>) {
        let sort = name.sort.name().to_owned();
        let table = self.globals.tables.entry(sort.clone()).or_insert_with(|| {
            let table_name = self.fresh.fresh(&format!("Globals_{sort}"));
            self.declarations
                .push(GenericNCommand::Function(ResolvedFunctionDecl {
                    name: table_name.clone(),
                    subtype: FunctionSubtype::Custom,
                    schema: Schema {
                        input: vec!["String".to_owned()],
                        outputs: vec![sort],
                    },
                    merge: None,
                    cost: None,
                    unextractable: true,
                    internal_hidden: false,
                    role: FunctionRole::Global,
                    span: span.clone(),

                    identity_vals: None,
                    primitives: TablePrimitives::default(),
                }));
            Arc::new(FuncType {
                name: table_name,
                subtype: FunctionSubtype::Custom,
                role: FunctionRole::Global,
                input: vec![StringSort.to_arcsort()],
                outputs: vec![name.sort.clone()],
            })
        });
        self.globals
            .bindings
            .insert(name.name.clone(), table.clone());
        self.globals.row(span, name)
    }

    fn remove_globals_cmd(&mut self, cmd: ResolvedNCommand) -> Vec<ResolvedNCommand> {
        match cmd {
            GenericNCommand::CoreAction(action) => match action {
                GenericAction::Let(span, name, expr) => {
                    let expr = self.globals.expr(expr);
                    let (table, key) = self.bind(&span, &name);
                    vec![GenericNCommand::CoreAction(GenericAction::Set(
                        span, table, key, expr,
                    ))]
                }
                _ => vec![GenericNCommand::CoreAction(self.globals.action(action))],
            },
            // Rewrite global references but leave the block's own `let`s local.
            GenericNCommand::CoreActions(actions) => {
                vec![GenericNCommand::CoreActions(
                    actions.visit_actions(&mut |action| self.globals.action(action)),
                )]
            }
            // Run the block with local bindings, then store its trailing value
            // in the global's row.
            GenericNCommand::LetBegin(span, name, actions) => {
                let mut acts = actions.0;
                let value = match acts.pop() {
                    Some(GenericAction::Expr(_, e)) => e,
                    _ => panic!("`(let _ (begin ...))` must end with an expression"),
                };
                let value = self.globals.expr(value);
                let mut new_acts: Vec<_> = acts
                    .into_iter()
                    .map(|action| self.globals.action(action))
                    .collect();
                let (table, key) = self.bind(&span, &name);
                new_acts.push(GenericAction::Set(span, table, key, value));
                vec![GenericNCommand::CoreActions(GenericActions(new_acts))]
            }
            GenericNCommand::NormRule { rule } => {
                vec![GenericNCommand::NormRule {
                    rule: self.globals.rule(rule),
                }]
            }
            // Handle commands inside fail that reference existing globals.
            GenericNCommand::Fail(span, cmds) => {
                let mut removed = vec![];
                for cmd in cmds {
                    removed.extend(self.remove_globals_cmd(cmd));
                }
                vec![GenericNCommand::Fail(span, removed)]
            }
            _ => vec![cmd.visit_exprs(&mut |expr| self.globals.replace_global_vars(expr))],
        }
    }
}

#[cfg(test)]
mod tests {
    use crate::EGraph;
    use crate::ast::{GenericCommand, GenericExpr, GenericFact};
    use crate::core::ResolvedCall;

    #[test]
    fn a_rule_reads_each_global_it_mentions_once() {
        let resolved = EGraph::default()
            .resolve_program(
                None,
                r#"
                (datatype E (A) (F E) (G E E))
                (let $g (A))
                (let $h 3)
                (function count (E) i64 :no-merge)
                (rule ((= x (F $g)) (= n (+ $h 1)))
                      ((G x $g) (set (count $g) (+ n $h))))
                "#,
            )
            .unwrap();
        let rule = resolved
            .iter()
            .find_map(|command| match command {
                GenericCommand::Rule { rule } => Some(rule),
                _ => None,
            })
            .unwrap();
        // The reads lead the query, in the order the rule first mentions
        // each global.
        let reads: Vec<(String, &str)> = rule
            .body
            .iter()
            .map_while(|fact| match fact {
                GenericFact::Eq(
                    _,
                    GenericExpr::Call(_, ResolvedCall::Func(table), key),
                    GenericExpr::Var(_, local),
                ) if table.role.is_global() => Some((key[0].to_string(), local.name.as_str())),
                _ => None,
            })
            .collect();
        let keys: Vec<&str> = reads.iter().map(|(key, _)| key.as_str()).collect();
        assert_eq!(keys, ["\"$g\"", "\"$h\""]);
        // The rest of the rule uses the variables the reads bind.
        let rest: Vec<String> = rule.body[reads.len()..]
            .iter()
            .map(ToString::to_string)
            .chain([rule
                .head
                .0
                .iter()
                .map(ToString::to_string)
                .collect::<Vec<_>>()
                .join(" ")])
            .collect();
        assert_eq!(rest.len(), 3);
        for (part, (_, local)) in rest.iter().zip([&reads[0], &reads[1], &reads[0]]) {
            assert!(!part.contains("Globals_"), "{part} reads a table");
            assert!(part.contains(local), "{part} does not mention {local}");
        }
        assert!(rest[2].contains(reads[1].1));
        let mut globals = 0;
        rule.head
            .visit_vars(&mut |_, var| globals += usize::from(var.is_global_ref));
        assert_eq!(globals, 0);
    }

    #[test]
    fn globals_in_rule_actions_preserve_local_bindings() {
        EGraph::default()
            .parse_and_run_program(
                None,
                r#"
                (let $offset 3)
                (function result (i64) i64 :no-merge)
                (relation seed (i64))
                (seed 1)
                (rule ((seed n) (= $offset 3))
                      ((let local (+ n $offset))
                       (set (result n) (+ local $offset))))
                (run 1)
                (check (= (result 1) 7))
                "#,
            )
            .unwrap();
    }
}
