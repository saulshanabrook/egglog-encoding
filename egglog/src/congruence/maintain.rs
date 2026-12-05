use super::{LoweredCommand, Origin, Pass, View};
use crate::ast::{Command, FunctionRole, FunctionSubtype, ResolvedFunctionDecl, ResolvedNCommand};
use crate::typechecking::FuncType;
use crate::util::FreshGen;

impl Pass<'_> {
    pub(super) fn declare_parent(&mut self, sort: &str) -> Vec<Command> {
        let parent = self.parent(sort);
        let name = self.parser.symbol_gen.fresh("uf_path_compress");
        self.origins.insert(name.clone(), Origin::Compress);
        let ruleset = &self.state.compression;
        self.parse(&format!(
            "(function {parent} ({sort}) {sort}
               :merge ((set ({parent} (ordering-max old new)) (ordering-min old new))
                       (ordering-min old new))
               :unextractable :internal-hidden :internal-identity-vals 1)
             (rule ((= b ({parent} a)) (= c ({parent} b)) (!= b c))
                   ((set ({parent} a) c)) :ruleset {ruleset} :name {name:?})"
        ))
    }

    pub(super) fn function(&mut self, decl: &ResolvedFunctionDecl) -> Vec<Command> {
        let output = decl.schema.output();
        let eclass = decl.subtype == FunctionSubtype::Constructor
            || (decl.role.is_global() && self.sort(output).is_eq_sort());
        if decl.role.is_global() && !eclass {
            return vec![
                ResolvedNCommand::Function(decl.clone())
                    .to_command()
                    .make_unresolved(),
            ];
        }
        let name = &decl.name;
        let inputs = decl.schema.input.join(" ");
        let columns: Vec<_> = decl
            .schema
            .input
            .iter()
            .chain(&decl.schema.outputs)
            .map(|name| self.sort(name))
            .collect();
        let mut view = View {
            columns,
            eclass,
            indexes: Vec::new(),
        };
        let mut flags = String::new();
        if decl.unextractable {
            flags.push_str(" :unextractable");
        }
        if decl.internal_hidden {
            flags.push_str(" :internal-hidden");
        }
        if let Some(cost) = decl.cost {
            flags.push_str(&format!(" :internal-cost {cost}"));
        }
        let role = if decl.role.is_global() {
            FunctionRole::GlobalView
        } else if eclass {
            FunctionRole::ConstructorView
        } else {
            FunctionRole::FunctionView
        };
        let merge = if eclass {
            let parent = self.parent(output);
            format!(
                ":merge ((set ({parent} (ordering-max old new)) (ordering-min old new)) (ordering-min old new))"
            )
        } else if let Some(merge) = &decl.merge {
            let mut actions = Vec::new();
            let value = self.expr(&merge.result, &mut actions);
            if actions.is_empty() {
                format!(":merge {value}")
            } else {
                format!(":merge ({} {value})", actions.join(" "))
            }
        } else {
            ":no-merge".to_owned()
        };
        let mut commands = self.parse(&format!(
            "(function {name} ({inputs}) {output} {merge} :internal-role {role}{flags} :internal-identity-vals 1)"
        ));
        let indexable = if eclass {
            view.columns.len()
        } else {
            view.columns.len() - 1
        };
        let mut sorts: Vec<(String, Vec<usize>)> = Vec::new();
        for (index, sort) in view.columns[..indexable].iter().enumerate() {
            if sort.is_eq_container_sort() || !sort.is_eq_sort() {
                continue;
            }
            match sorts.iter_mut().find(|(name, _)| name == sort.name()) {
                Some((_, positions)) => positions.push(index),
                None => sorts.push((sort.name().to_owned(), vec![index])),
            }
        }
        for (sort, positions) in sorts {
            let index = self.parser.symbol_gen.fresh(&format!("{name}Occ_{sort}"));
            let positions: Vec<_> = positions.iter().map(ToString::to_string).collect();
            commands.extend(self.parse(&format!(
                "(index {index} {name} (any {}))",
                positions.join(" ")
            )));
            view.indexes.push((index, sort));
        }
        self.state.views.insert(name.clone(), view.clone());
        commands.extend(self.rebuild_view(name, &view));
        commands
    }

    fn maintenance_rule(
        &mut self,
        facts: &[String],
        actions: &[String],
        reads: bool,
    ) -> Vec<Command> {
        let name = self.parser.symbol_gen.fresh("rebuild_rule");
        let ruleset = &self.state.rebuilding;
        let eval = if reads { ":unsafe-seminaive" } else { "" };
        self.parse(&format!(
            "(rule ({}) ({}) :ruleset {ruleset} {eval} :name {name:?} :internal-include-subsumed)",
            facts.join(" "),
            actions.join(" ")
        ))
    }

    fn rebuild_view(&mut self, name: &str, view: &View) -> Vec<Command> {
        let nkeys = view.columns.len() - 1;
        let keys: Vec<_> = (0..nkeys).map(|i| format!("c{i}")).collect();
        let key_string = keys.join(" ");
        let mut commands = Vec::new();
        for (index, sort) in &view.indexes {
            let parent = self.parent(sort);
            let facts = [
                format!("(= leader ({parent} follower))"),
                "(!= follower leader)".to_owned(),
                format!("({index} follower {key_string} value)"),
            ];
            let mut actions = Vec::new();
            let mut updated = keys.clone();
            let mut value = "value".to_owned();
            for (column, ty) in view.columns.iter().enumerate() {
                if !ty.is_eq_sort()
                    || ty.is_eq_container_sort()
                    || (column == nkeys && !view.eclass)
                {
                    continue;
                }
                let before = if column == nkeys {
                    "value"
                } else {
                    &keys[column]
                };
                let parent = self.parent(ty.name());
                let after = format!("canonical{column}");
                actions.push(format!("(let {after} ({parent}_canon {before} {before}))"));
                if column == nkeys {
                    value = after;
                } else {
                    updated[column] = after;
                }
            }
            actions.push(format!("(delete ({name} {key_string}))"));
            actions.push(format!("(set ({name} {}) {value})", updated.join(" ")));
            let rules = self.maintenance_rule(&facts, &actions, true);
            let columns = view
                .columns
                .iter()
                .enumerate()
                .filter_map(|(i, ty)| {
                    (ty.is_eq_sort() && !ty.is_eq_container_sort() && (i != nkeys || view.eclass))
                        .then_some(i)
                })
                .collect();
            self.mark_rebuild(&rules, name, columns);
            commands.extend(rules);
        }
        for (column, ty) in view.columns.iter().enumerate() {
            let output = column == nkeys;
            if !ty.is_eq_container_sort() && (!output || view.eclass || !ty.is_eq_sort()) {
                continue;
            }
            let before = if output { "value" } else { &keys[column] };
            let lookup = if ty.is_eq_container_sort() {
                let primitive = &self.state.containers[ty.name()];
                format!("({primitive} {before})")
            } else {
                let parent = self.parent(ty.name());
                format!("({parent} {before})")
            };
            let facts = [
                format!("(= value ({name} {key_string}))"),
                format!("(= canonical {lookup})"),
                format!("(!= {before} canonical)"),
            ];
            let mut updated = keys.clone();
            let value = if output {
                "canonical"
            } else {
                updated[column] = "canonical".to_owned();
                "value"
            };
            let insert = format!("(set ({name} {}) {value})", updated.join(" "));
            let delete = format!("(delete ({name} {key_string}))");
            let actions = if output {
                vec![delete, insert]
            } else {
                vec![insert, delete]
            };
            let rule_name = self.parser.symbol_gen.fresh("rebuild_rule");
            self.origins.insert(
                rule_name.clone(),
                Origin::Rebuild {
                    function: name.to_owned(),
                    columns: vec![column],
                },
            );
            let ruleset = &self.state.rebuilding;
            let eval = if ty.is_eq_container_sort() {
                ":naive"
            } else {
                ""
            };
            commands.extend(self.parse(&format!("(rule ({}) ({}) :ruleset {ruleset} {eval} :name {rule_name:?} :internal-include-subsumed)", facts.join(" "), actions.join(" "))));
        }
        commands
    }

    fn mark_rebuild(&mut self, commands: &[Command], function: &str, columns: Vec<usize>) {
        for command in commands {
            if let Command::Rule { rule } = command {
                self.origins.insert(
                    rule.name.clone(),
                    Origin::Rebuild {
                        function: function.to_owned(),
                        columns: columns.clone(),
                    },
                );
            }
        }
    }

    pub(super) fn subsume_marker(&mut self, function: &FuncType) -> String {
        let name = &function.name;
        let marker = match self.state.markers.get(name) {
            Some(name) => name.clone(),
            None => {
                let marker = self.parser.symbol_gen.fresh(&format!("to_subsume_{name}"));
                self.state.markers.insert(name.clone(), marker.clone());
                marker
            }
        };
        if !self.state.marker_declarations.insert(name.clone()) {
            return marker;
        }
        let columns = &function.input;
        let keys: Vec<_> = (0..columns.len()).map(|i| format!("c{i}")).collect();
        let key_string = keys.join(" ");
        let sorts: Vec<_> = columns.iter().map(|sort| sort.name()).collect();
        let rule = self.parser.symbol_gen.fresh("subsume_rule");
        let ruleset = &self.state.subsumption;
        let mut commands = self.parse(&format!(
            "(function {marker} ({}) Unit :no-merge :internal-hidden)
             (rule (({marker} {key_string}) (= value ({name} {key_string})))
                   ((subsume ({name} {key_string}))) :ruleset {ruleset} :name {rule:?})",
            sorts.join(" ")
        ));
        for (column, ty) in columns.iter().enumerate() {
            if !ty.is_eq_sort() {
                continue;
            }
            let parent = self.parent(ty.name());
            let before = &keys[column];
            let mut updated = keys.clone();
            updated[column] = "leader".to_owned();
            commands.extend(self.maintenance_rule(
                &[
                    format!("({marker} {key_string})"),
                    format!("(= leader ({parent} {before}))"),
                    format!("(!= {before} leader)"),
                ],
                &[
                    format!("(set ({marker} {}) ())", updated.join(" ")),
                    format!("(delete ({marker} {key_string}))"),
                ],
                false,
            ));
        }
        self.pending
            .extend(commands.into_iter().map(|command| LoweredCommand {
                command,
                origin: Origin::Subsume,
            }));
        marker
    }
}
