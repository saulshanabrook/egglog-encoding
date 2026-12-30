use super::{CongruencePass, LoweredCommand, Origin, View};
use crate::ast::{FunctionRole, FunctionSubtype, ResolvedFunctionDecl};
use crate::typechecking::FuncType;
use crate::util::FreshGen;

impl CongruencePass<'_> {
    pub(super) fn declare_parent(&mut self, sort: &str) -> Vec<LoweredCommand> {
        let parent = self.parent(sort);
        let canon = self.canonicalizer(sort);
        let name = self.parser.symbol_gen.fresh("uf_path_compress");
        let table = format!(
            "(function {parent} ({sort}) {sort}
               :merge ((set ({parent} (ordering-max old new)) (ordering-min old new))
                       (ordering-min old new))
               :unextractable :internal-hidden :internal-identity-vals 1
               :internal-primitives ((canon {canon})))"
        );
        let ruleset = &self.state.compression;
        let compress = format!(
            "(rule ((= b ({parent} a)) (= c ({parent} b)) (!= b c))
                   ((set ({parent} a) c)) :ruleset {ruleset} :name {name:?})"
        );
        let mut commands = self.emit(&table, Some(Origin::ParentCollision));
        commands.extend(self.emit(&compress, Some(Origin::Compress)));
        commands
    }

    pub(super) fn function(&mut self, decl: &ResolvedFunctionDecl) -> Vec<LoweredCommand> {
        let output = decl.schema.output();
        let eclass = decl.subtype == FunctionSubtype::Constructor;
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
        let (merge, origin) = if eclass {
            let parent = self.parent(output);
            let merge = format!(
                ":merge ((set ({parent} (ordering-max old new)) (ordering-min old new)) (ordering-min old new))"
            );
            (merge, Some(Origin::ViewCollision))
        } else if let Some(merge) = &decl.merge {
            let (actions, value) = self.value(&merge.actions.0, &merge.result);
            let merge = if actions.is_empty() {
                format!(":merge {value}")
            } else {
                format!(":merge ({} {value})", actions.join(" "))
            };
            (merge, Some(Origin::Merge(name.clone())))
        } else {
            (":no-merge".to_owned(), None)
        };
        let primitive = if eclass {
            let intern = self.parser.symbol_gen.fresh(&format!("intern_{name}"));
            self.state.interners.insert(name.clone(), intern.clone());
            format!("(intern {intern})")
        } else {
            let root = self.parser.symbol_gen.fresh(&format!("root_{name}"));
            self.state.roots.insert(name.clone(), root.clone());
            format!("(root {root})")
        };
        let table = format!(
            "(function {name} ({inputs}) {output} {merge} :internal-role {role}{flags} :internal-identity-vals 1 :internal-primitives ({primitive}))"
        );
        let mut commands = self.emit(&table, origin);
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
            let code = format!("(index {index} {name} (any {}))", positions.join(" "));
            commands.extend(self.emit(&code, None));
            view.indexes.push((index, sort));
        }
        commands.extend(self.rebuild_view(name, &view));
        commands
    }

    /// A rule of the rebuilding ruleset. `eval` is its evaluation flag, or
    /// empty.
    fn maintenance_rule(
        &mut self,
        facts: &[String],
        actions: &[String],
        eval: &str,
        origin: Option<Origin>,
    ) -> Vec<LoweredCommand> {
        let name = self.parser.symbol_gen.fresh("rebuild_rule");
        let ruleset = &self.state.rebuilding;
        let code = format!(
            "(rule ({}) ({}) :ruleset {ruleset} {eval} :name {name:?} :internal-include-subsumed)",
            facts.join(" "),
            actions.join(" ")
        );
        self.emit(&code, origin)
    }

    fn rebuild_view(&mut self, name: &str, view: &View) -> Vec<LoweredCommand> {
        let nkeys = view.columns.len() - 1;
        let keys: Vec<_> = (0..nkeys).map(|i| format!("c{i}")).collect();
        let key_string = keys.join(" ");
        let mut commands = Vec::new();
        // The columns holding an e-class, which rebuilding canonicalizes.
        let rebuilt: Vec<usize> = (0..view.columns.len())
            .filter(|&column| {
                let ty = &view.columns[column];
                ty.is_eq_sort() && !ty.is_eq_container_sort() && (column != nkeys || view.eclass)
            })
            .collect();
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
            for &column in &rebuilt {
                let ty = &view.columns[column];
                let before = if column == nkeys {
                    "value"
                } else {
                    &keys[column]
                };
                let canon = self.canonicalizer(ty.name());
                let after = format!("canonical{column}");
                actions.push(format!("(let {after} ({canon} {before} {before}))"));
                if column == nkeys {
                    value = after;
                } else {
                    updated[column] = after;
                }
            }
            actions.push(format!("(delete ({name} {key_string}))"));
            actions.push(format!("(set ({name} {}) {value})", updated.join(" ")));
            let origin = Origin::Rebuild {
                function: name.to_owned(),
                columns: rebuilt.clone(),
            };
            commands.extend(self.maintenance_rule(
                &facts,
                &actions,
                ":unsafe-seminaive",
                Some(origin),
            ));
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
            let eval = if ty.is_eq_container_sort() {
                ":naive"
            } else {
                ""
            };
            let origin = Origin::Rebuild {
                function: name.to_owned(),
                columns: vec![column],
            };
            commands.extend(self.maintenance_rule(&facts, &actions, eval, Some(origin)));
        }
        commands
    }

    pub(super) fn subsume_marker(&mut self, function: &FuncType) -> String {
        let name = &function.name;
        if let Some(marker) = self.state.markers.get(name) {
            return marker.clone();
        }
        let marker = self.parser.symbol_gen.fresh(&format!("to_subsume_{name}"));
        self.state.markers.insert(name.clone(), marker.clone());
        let columns = &function.input;
        let keys: Vec<_> = (0..columns.len()).map(|i| format!("c{i}")).collect();
        let key_string = keys.join(" ");
        let sorts: Vec<_> = columns.iter().map(|sort| sort.name()).collect();
        let rule = self.parser.symbol_gen.fresh("subsume_rule");
        let ruleset = &self.state.subsumption;
        let code = format!(
            "(function {marker} ({}) Unit :no-merge :internal-hidden)
             (rule (({marker} {key_string}) (= value ({name} {key_string})))
                   ((subsume ({name} {key_string}))) :ruleset {ruleset} :name {rule:?})",
            sorts.join(" ")
        );
        let mut commands = self.emit(&code, None);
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
                "",
                None,
            ));
        }
        self.pending.extend(commands);
        marker
    }
}
