#[cfg(test)]
mod tests {
    use crate::ast::{
        GenericAction, GenericNCommand, Literal, ResolvedAction, ResolvedCommand, ResolvedExpr,
        ResolvedFact, RuleEvalMode, remove_globals::remove_globals, sanitize_internal_names,
    };
    use crate::core::ResolvedCall;
    use crate::proofs::congruence_lifting::{ProofBuilder, Synthesis};
    use crate::proofs::proof_checker::eval_expr_with_subst;
    use crate::proofs::proof_encoding_helpers::recomputable_premises;
    use crate::proofs::proof_extraction::ProveExistsError;
    use crate::proofs::proof_format::{ProofId, ProofStore, Proposition};
    use crate::proofs::proof_head::{Firing, HeadPlan, HeadProof, ProofAlgebra};
    use crate::util::{HashMap, HashSet, IndexMap, SymbolGen};
    use crate::{
        CommandOutput, EGraph, Error, ProofEncodingUnsupportedReason, TermDag, TermId,
        add_primitive_with_validator,
    };

    fn term_encode(source: &str) -> Vec<ResolvedCommand> {
        let mut egraph = crate::EGraph::new_with_term_encoding();
        egraph.resolve_program(None, source).unwrap()
    }

    #[test]
    fn recorded_ground_proofs_keep_their_original_global_bindings_after_pop() {
        let mut graph = EGraph::new_with_proofs();
        graph
            .parse_and_run_program(
                None,
                "(datatype E (A) (B) (F E)) (push)
             (let value (A)) (let root (F value))",
            )
            .unwrap();
        let mut terms = TermDag::default();
        let root = terms.app("root".into(), vec![]);
        let sort = graph.get_sort_by_name("E").unwrap().clone();
        let recorded = graph
            .record_existing_terms(&terms, &[(root, sort)])
            .unwrap();
        graph
            .parse_and_run_program(None, "(pop) (let value (B)) (let root (F value))")
            .unwrap();
        let mut visited = 0;
        let (mut store, roots) = recorded.lift_with_visitor(&graph, &mut |store, id, _| {
            store.get(id);
            visited += 1;
        });
        assert!(visited > 0);
        assert_eq!(
            store.term_dag().to_string(store.get(roots[0]).lhs()),
            "(F (A))"
        );
        assert_eq!(store.get(roots[0]).lhs(), store.get(roots[0]).rhs());
        store
            .check_proof(roots[0], &graph.proof_check_program[..recorded.program_len])
            .unwrap();
    }

    #[test]
    fn global_proof_origins_follow_action_order_for_reversed_roots() {
        let mut graph = EGraph::new_with_proofs();
        graph
            .parse_and_run_program(
                None,
                "(datatype E (Num i64) (Pair E E))
             (let first (Num 1))
             (push) (let discarded (Num 0)) (pop)
             (let second (Pair (Num 2) (Num 2)))
             (let third (Num 3))",
            )
            .unwrap();
        let mut terms = TermDag::default();
        let sort = graph.get_sort_by_name("E").unwrap().clone();
        let inputs = ["third", "second", "first", "second"]
            .map(|name| (terms.app(name.into(), vec![]), sort.clone()));
        let recorded = graph.record_existing_terms(&terms, &inputs).unwrap();
        let mut origins = Vec::new();
        let (mut store, roots) = recorded.lift_with_visitor(&graph, &mut |store, id, origin| {
            if let crate::proof::ProofOrigin::GlobalTerm { action, path, .. } = origin {
                origins.push((
                    action,
                    path.to_vec(),
                    store.term_dag().to_string(store.get(id).lhs()),
                ));
            }
        });
        assert!(origins.windows(2).all(|pair| pair[0].0 <= pair[1].0));
        assert_eq!(
            origins
                .iter()
                .map(|entry| entry.0)
                .collect::<HashSet<_>>()
                .len(),
            3
        );
        assert!(
            origins
                .iter()
                .any(|(_, path, term)| path == &[0] && term == "(Pair (Num 2) (Num 2))")
        );
        assert!(origins.iter().all(|(_, _, term)| term != "(Num 0)"));
        assert_eq!(
            store.get(roots[1]).proposition(),
            store.get(roots[3]).proposition()
        );
        for root in roots {
            store
                .check_proof(root, recorded.checking_program(&graph))
                .unwrap();
        }
    }

    #[test]
    fn proof_origins_name_original_head_operands_after_union_normalization() {
        let mut graph = EGraph::new_with_proofs();
        graph
            .parse_and_run_program(
                None,
                "(datatype E (A) (F E) (G E))
             (let input (A))
             (rule ((= x (A))) ((let child (F x)) (union x (G child))) :name \"build\")
             (run 1)",
            )
            .unwrap();
        let mut terms = TermDag::default();
        let a = terms.app("A".into(), vec![]);
        let f = terms.app("F".into(), vec![a]);
        let g = terms.app("G".into(), vec![f]);
        let sort = graph.get_sort_by_name("E").unwrap().clone();
        let recorded = graph.record_existing_terms(&terms, &[(g, sort)]).unwrap();
        let mut positions = HashMap::default();
        let (mut store, roots) = recorded.lift_with_visitor(&graph, &mut |store, id, origin| {
            let crate::proof::ProofOrigin::Rule {
                rule, action, path, ..
            } = origin
            else {
                return;
            };
            if rule.name != "build" || store.get(id).lhs() != store.get(id).rhs() {
                return;
            }
            let crate::Term::App(head, _) = store.term_dag().get(store.get(id).lhs()) else {
                return;
            };
            positions.insert(head.clone(), (action, path.to_vec()));
        });
        assert_eq!(positions.get("F"), Some(&(0, vec![0])));
        assert_eq!(positions.get("G"), Some(&(1, vec![1])));
        store
            .check_proof(roots[0], &graph.proof_check_program)
            .unwrap();
    }

    #[test]
    fn rule_origins_keep_distinct_firings_across_shared_roots() {
        let mut graph = EGraph::new_with_proofs();
        graph
            .parse_and_run_program(
                None,
                "(datatype E (Num i64) (F E) (G E))
                 (Num 1) (Num 2)
                 (rule ((= x (Num n))) ((let child (F x)) (G child)) :name \"build\")
                 (run 1)",
            )
            .unwrap();
        let mut terms = TermDag::default();
        let roots = [1, 2, 1].map(|n| {
            let n = terms.lit(Literal::Int(n));
            let num = terms.app("Num".into(), vec![n]);
            let f = terms.app("F".into(), vec![num]);
            let g = terms.app("G".into(), vec![f]);
            (g, graph.get_sort_by_name("E").unwrap().clone())
        });
        let recorded = graph.record_existing_terms(&terms, &roots).unwrap();
        let mut origins = HashMap::default();
        let (mut store, roots) = recorded.lift_with_visitor(&graph, &mut |store, id, origin| {
            let crate::proof::ProofOrigin::Rule {
                rule, action, path, ..
            } = origin
            else {
                return;
            };
            if rule.name == "build" {
                assert!(
                    origins
                        .insert(
                            id,
                            (
                                action,
                                path.to_vec(),
                                store.term_dag().to_string(store.get(id).lhs()),
                            )
                        )
                        .is_none()
                );
            }
        });
        assert_eq!(roots[0], roots[2]);
        assert_ne!(roots[0], roots[1]);
        for n in [1, 2] {
            assert!(origins.values().any(|(action, path, term)| *action == 0
                && path == &[0]
                && term == &format!("(F (Num {n}))")));
            assert!(origins.values().any(|(action, path, term)| *action == 1
                && path == &[0]
                && term == &format!("(G (F (Num {n})))")));
        }
        for root in roots {
            store
                .check_proof(root, recorded.checking_program(&graph))
                .unwrap();
        }
    }

    #[test]
    fn positional_fiats_share_large_actions_without_changing_endpoints() {
        let mut level: Vec<String> = (0..32).map(|i| format!("(Num {i})")).collect();
        let mut terms = level.clone();
        while level.len() > 1 {
            level = level
                .chunks_exact(2)
                .map(|children| format!("(Pair {} {})", children[0], children[1]))
                .collect();
            terms.extend(level.clone());
        }
        let mut source = format!(
            "(datatype E (Num i64) (Pair E E))\n(function saved (i64) E :merge old)\n\
             (let root {})\n(set (saved 0) root)\n",
            level[0]
        );
        // Distinct positions in one action must keep their distinct terms, and
        // successive extraction requests must not reuse another store's term IDs.
        for term in terms.iter().chain(terms.iter().rev()) {
            source.push_str(&format!("(check {term})\n"));
        }
        source.push_str("(check (= (saved 0) value))\n(fail (check (= (Num 0) (Num 31))))");
        EGraph::new_with_proofs()
            .with_proof_testing()
            .parse_and_run_program(None, &source)
            .unwrap();
    }

    #[test]
    fn constructor_merge_reads_a_dirty_view() {
        let source = r#"
            (datatype Bound (IntB i64) (Join Bound Bound) (Other i64))
            (function bound (i64) Bound :merge (Join old new))
            (relation seed (i64))
            (seed 1)
            (seed 2)
            (rule ((seed n))
                  ((set (bound 0) (IntB n))
                   (Join (IntB n) (IntB n))
                   (Other n)))
            (run 1)
            (check (= joined (bound 0)) (= joined (Join a b)))
            (fail (check (= (IntB 1) (IntB 2))))
            (fail (check (= (bound 0) (IntB 1))))
            (fail (check (= (bound 0) (IntB 2))))
        "#;
        // The rule dirties Join's view while bound's merge needs to intern a Join.
        // Other keeps enough tables dirty to exercise the dependency-ordered merge path
        // even without proof recording's additional tables.
        for threads in [1, 2] {
            for mut egraph in [
                EGraph::default(),
                EGraph::new_with_term_encoding(),
                EGraph::new_with_proofs(),
                EGraph::new_with_proofs().with_proof_testing(),
            ] {
                egraph.set_num_threads(threads);
                egraph.parse_and_run_program(None, source).unwrap();
            }
        }
    }

    #[test]
    fn custom_set_rows_keep_canonical_input_and_output_proofs() {
        let inputs = [
            // The custom fact and constructor fact must bind the same term.
            "(= (f expr) value) (= expr (K1))",
            // Fact order cannot change which term a variable denotes.
            "(= expr (K1)) (= (f expr) value)",
            // A nested constructor query composes the same input connector.
            "(= (f (K1)) value)",
        ];
        for body in inputs {
            let source = format!(
                r#"
                (datatype K (K1) (K2))
                (datatype E (Root) (Unrelated))
                (Unrelated)
                (function f (K) i64 :merge (min old new))
                (union (K1) (K2))
                (set (f (K2)) 1)
                (rule ({body}) ((Root)))
                (run 1)
                (check (Root))
                (extract (Root))
                (fail (check (= (Root) (Unrelated))))
                "#
            );
            EGraph::new_with_proofs()
                .with_proof_testing()
                .parse_and_run_program(None, &source)
                .unwrap();
        }
        // The output is a child of the custom row's application term too.
        let source = r#"
            (datatype E (Root) (A) (B) (Unrelated))
            (Unrelated)
            (function f () E :merge old)
            (union (A) (B))
            (set (f) (B))
            (rule ((= (f) expr) (= expr (A))) ((union (Root) expr)))
            (run 1)
            (check (Root))
            (extract (Root))
            (fail (check (= (Root) (Unrelated))))
        "#;
        EGraph::new_with_proofs()
            .with_proof_testing()
            .parse_and_run_program(None, source)
            .unwrap();
    }

    #[test]
    fn ordinary_extract_function_root_reads_existing_output() {
        let source = r#"
            (datatype E (A) (B))
            (function root () E :merge old)
            (ruleset initialization)
            (rule () ((set (root) (A))) :ruleset initialization)
            (run initialization 1)
            (union (A) (B))
            (subsume (A))
        "#;
        for variants in [0, 2] {
            let command = format!("(extract (root) {variants})");
            let mut plain = EGraph::default();
            plain.parse_and_run_program(None, source).unwrap();
            let expected = plain.parse_and_run_program(None, &command).unwrap()[0].to_string();
            for mut egraph in [EGraph::new_with_term_encoding(), EGraph::new_with_proofs()] {
                egraph.parse_and_run_program(None, source).unwrap();
                let shape = (egraph.num_nodes(), egraph.get_size("root"));
                let actions = crate::proofs::proof_checker::gather_global_actions(
                    &egraph.proof_check_program,
                )
                .count();
                let outputs = egraph.parse_and_run_program(None, &command).unwrap();
                let result = outputs
                    .iter()
                    .find(|output| {
                        matches!(
                            output,
                            CommandOutput::ExtractBest(..) | CommandOutput::ExtractVariants(..)
                        )
                    })
                    .unwrap();
                assert_eq!(result.to_string(), expected, "variants={variants}");
                assert_eq!((egraph.num_nodes(), egraph.get_size("root")), shape);
                assert_eq!(
                    crate::proofs::proof_checker::gather_global_actions(
                        &egraph.proof_check_program
                    )
                    .count(),
                    actions
                );
                assert!(outputs.iter().all(|output| !matches!(
                    output,
                    CommandOutput::ProveExists { .. } | CommandOutput::ProveExtract { .. }
                )));
            }
        }
    }

    #[test]
    fn ordinary_extract_function_root_instruments_variant_count() {
        let source = r#"
            (datatype E (A) (B))
            (sort Es (Vec E))
            (function root () E :merge old)
            (set (root) (A))
            (let a (A))
        "#;
        for command in [
            "(extract (root) (vec-length (vec-of (B) (B))))",
            "(extract (root) (vec-length (vec-of a)))",
        ] {
            let mut plain = EGraph::default();
            plain.parse_and_run_program(None, source).unwrap();
            let expected = plain.parse_and_run_program(None, command).unwrap()[0].to_string();
            for mut egraph in [EGraph::new_with_term_encoding(), EGraph::new_with_proofs()] {
                egraph.parse_and_run_program(None, source).unwrap();
                let outputs = egraph.parse_and_run_program(None, command).unwrap();
                let result = outputs
                    .iter()
                    .find(|output| matches!(output, CommandOutput::ExtractVariants(..)))
                    .unwrap();
                assert_eq!(result.to_string(), expected, "{command}");
                assert!(outputs.iter().all(|output| !matches!(
                    output,
                    CommandOutput::ProveExists { .. } | CommandOutput::ProveExtract { .. }
                )));
            }
        }
    }

    #[test]
    fn ordinary_extract_function_root_preserves_output_sorts() {
        let source = r#"
            (datatype E (A) (B))
            (sort Es (Vec E))
            (function roots () Es :merge old)
            (function empty-roots () Es :merge old)
            (function number () i64 :merge old)
            (set (roots) (vec-of (A) (A)))
            (set (empty-roots) (vec-empty))
            (set (number) 7)
            (union (A) (B))
            (subsume (A))
        "#;
        for root in ["roots", "empty-roots", "number"] {
            let command = format!("(extract ({root}))");
            let mut plain = EGraph::default();
            plain.parse_and_run_program(None, source).unwrap();
            let expected = plain.parse_and_run_program(None, &command).unwrap()[0].to_string();
            for mut egraph in [EGraph::new_with_term_encoding(), EGraph::new_with_proofs()] {
                egraph.parse_and_run_program(None, source).unwrap();
                let shape = (egraph.num_nodes(), egraph.get_size(root));
                let outputs = egraph.parse_and_run_program(None, &command).unwrap();
                let result = outputs
                    .iter()
                    .find(|output| matches!(output, CommandOutput::ExtractBest(..)))
                    .unwrap();
                assert_eq!(result.to_string(), expected, "root={root}");
                assert_eq!((egraph.num_nodes(), egraph.get_size(root)), shape);
                assert!(outputs.iter().all(|output| !matches!(
                    output,
                    CommandOutput::ProveExists { .. } | CommandOutput::ProveExtract { .. }
                )));
            }
        }
    }

    #[test]
    fn ordinary_extract_function_root_survives_encoded_replay() {
        let source = r#"
            (datatype E (A) (B))
            (sort Es (Vec E))
            (function root () E :merge old)
            (ruleset initialization)
            (rule () ((set (root) (A))) :ruleset initialization)
            (run initialization 1)
            (union (A) (B))
            (subsume (A))
            (extract (root))
            (extract (root) (vec-length (vec-of (B))))
        "#;
        let mut plain = EGraph::default();
        let expected = plain.parse_and_run_program(None, source).unwrap();
        for mut encoder in [EGraph::new_with_term_encoding(), EGraph::new_with_proofs()] {
            let encoded = encoder
                .resolve_program(None, source)
                .unwrap()
                .iter()
                .map(ToString::to_string)
                .collect::<Vec<_>>()
                .join("\n");
            let mut replay = EGraph::default();
            let program = replay.parse_program(None, source).unwrap();
            replay.set_proof_checking_program(program, false).unwrap();
            replay.ensure_no_reserved_symbols(false);
            let outputs = replay.parse_and_run_program(None, &encoded).unwrap();
            let extractions = [&expected, &outputs].map(|outputs| {
                outputs
                    .iter()
                    .filter(|output| {
                        matches!(
                            output,
                            CommandOutput::ExtractBest(..) | CommandOutput::ExtractVariants(..)
                        )
                    })
                    .map(ToString::to_string)
                    .collect::<Vec<_>>()
            });
            assert_eq!(extractions[0], extractions[1]);
        }
    }

    #[test]
    fn ordinary_extract_function_root_does_not_insert_missing_rows() {
        for mut egraph in [EGraph::new_with_term_encoding(), EGraph::new_with_proofs()] {
            egraph
                .parse_and_run_program(
                    None,
                    r#"
                    (datatype E (A) (Wrap E))
                    (sort Es (Vec E))
                    (function root () E :merge old)
                    (function keyed (i64) E :merge old)
                    (function count () i64 :merge old)
                    (set (count) 2)
                    "#,
                )
                .unwrap();
            for command in [
                "(extract (root))",
                "(extract (root) (vec-length (vec-of (A))))",
            ] {
                let shape = (egraph.num_nodes(), egraph.get_size("root"));
                let error = egraph.parse_and_run_program(None, command).unwrap_err();
                assert_eq!((egraph.num_nodes(), egraph.get_size("root")), shape);
                assert!(
                    !matches!(error, Error::UnsupportedProofCommand { .. }),
                    "{error}"
                );
            }
            for command in [
                "(extract (Wrap (root)))",
                "(extract (keyed 7))",
                "(extract (A) (count))",
                "(let missing (root))",
            ] {
                assert!(matches!(
                    egraph.parse_and_run_program(None, command),
                    Err(Error::UnsupportedProofCommand {
                        reason: ProofEncodingUnsupportedReason::FunctionLookupInAction,
                        ..
                    })
                ));
            }
        }
    }

    #[test]
    fn eq_globals_keep_written_values_through_canonicalization() {
        for binding in [
            "(let $b (B)) (union (A) (B))",
            "(union (A) (B)) (let $b (B))",
        ] {
            let source = format!(
                r#"
                (datatype E (A) (B) (Unrelated) (Wrap E) (Root E))
                (let $input (Root (Wrap (A))))
                {binding}
                (let $alias $b)
                (let $selected (Root (Wrap $alias)))
                (check (= $input $selected))
                (extract $selected)
                (fail (check (= $selected (Root (Wrap (Unrelated))))))

                (function pinned () E :merge (Wrap $alias))
                (set (pinned) (A))
                (set (pinned) (Unrelated))
                (check (= (pinned) (Wrap (A))))
                "#
            );
            for mut egraph in [
                EGraph::default(),
                EGraph::new_with_term_encoding(),
                EGraph::new_with_proofs(),
                EGraph::new_with_proofs().with_proof_testing(),
            ] {
                let outputs = egraph.parse_and_run_program(None, &source).unwrap();
                if egraph.proof_state.proof_testing {
                    let (store, id) = outputs
                        .iter()
                        .find_map(|output| match output {
                            CommandOutput::ProveExists {
                                proof_store,
                                proof_id,
                            } => Some((proof_store, *proof_id)),
                            _ => None,
                        })
                        .expect("strict checking must produce the requested equality proof");
                    let proof = store.get(id);
                    assert_eq!(store.term_dag().to_string(proof.lhs()), "(Root (Wrap (A)))");
                    assert_eq!(store.term_dag().to_string(proof.rhs()), "(Root (Wrap (B)))");
                }
            }
        }
    }

    #[test]
    fn expression_reflexive_propositions_cover_shared_and_normalized_subterms() {
        let mut egraph = EGraph::default();
        egraph
            .parse_and_run_program(
                None,
                "(datatype N (Z) (S N) (Pair N N)) (sort V (Vec N)) (sort SN (Set N))",
            )
            .unwrap();
        for (source, sort) in [
            ("x", "N"),
            ("(Pair x (Pair x x))", "N"),
            ("(vec-get (vec-of x x) 0)", "N"),
            ("(set-insert (set-of x x) (Z))", "SN"),
            ("(vec-get (vec-of x) 3)", "N"),
        ] {
            let expr = egraph.parser.get_expr_from_string(None, source).unwrap();
            let n = egraph.get_sort_by_name("N").unwrap().clone();
            let output = egraph.get_sort_by_name(sort).unwrap().clone();
            let expr = egraph
                .typecheck_expr_with_bindings_and_output(
                    &expr,
                    &[("x".into(), crate::Span::Panic, n)],
                    output,
                    crate::Context::Read,
                )
                .unwrap();
            let mut dag = TermDag::default();
            dag.app("unrelated".into(), vec![]);
            let z = dag.app("Z".into(), vec![]);
            let mut x = z;
            let mut expected = vec![z];
            for _ in 0..4 {
                x = dag.app("S".into(), vec![x]);
                expected.push(x);
            }
            let bindings = [("x".into(), x)].into_iter().collect();
            let result = eval_expr_with_subst("subterm-closure", &expr, &mut dag, &bindings);
            if source == "(vec-get (vec-of x) 3)" {
                assert!(result.is_err());
                continue;
            }
            let (term, propositions) = result.unwrap();
            let root = match source {
                "x" => x,
                "(Pair x (Pair x x))" => {
                    let inner = dag.app("Pair".into(), vec![x, x]);
                    let outer = dag.app("Pair".into(), vec![x, inner]);
                    expected.extend([inner, outer]);
                    outer
                }
                "(vec-get (vec-of x x) 0)" => {
                    expected.extend([
                        dag.app("vec-of".into(), vec![x, x]),
                        dag.lit(Literal::Int(0)),
                    ]);
                    x
                }
                "(set-insert (set-of x x) (Z))" => {
                    let input = dag.app("set-of".into(), vec![x]);
                    let output = dag.app("set-of".into(), vec![x, z]);
                    expected.extend([input, output]);
                    output
                }
                _ => unreachable!(),
            };
            assert_eq!(term, root, "{source}");
            assert_eq!(
                propositions,
                expected
                    .into_iter()
                    .map(|term| Proposition::new(term, term))
                    .collect(),
                "{source}"
            );
        }
    }

    #[test]
    fn primitive_globals_work_in_actions_queries_and_rule_heads() {
        let source = r#"
            (datatype Math (Num i64))
            (relation Result (i64 String bool BigRat))
            (let $two (+ 1 1))
            (let $alias $two)
            (let $text "two")
            (let $yes true)
            (let $half (bigrat (bigint 1) (bigint 2)))
            (let $unit ())
            (Num $alias)
            (rule ((= n $two) (= (Num n) term))
                  ((Result (+ n $alias) $text $yes $half)))
            (run 1)
            (check (= $unit ()))
            (check (= $alias 2))
            (check (Result 4 "two" true (bigrat (bigint 1) (bigint 2))))
            (fail (check (= $two 3)))
            (push)
            (let $temporary (+ $two 1))
            (check (= $temporary 3))
            (pop)
            (check (= $two 2))
        "#;
        for mut egraph in [
            EGraph::default(),
            EGraph::new_with_term_encoding(),
            EGraph::new_with_proofs().with_proof_testing(),
        ] {
            egraph.parse_and_run_program(None, source).unwrap();
        }
    }

    #[test]
    fn merge_bodies_read_global_values() {
        let source = r#"
            (datatype Math (Num i64) (Neg Math))
            (Num 0)
            (let $step 10)
            (let $fallback (Num 9))
            (function running (i64) i64 :merge (+ old $step))
            (set (running 1) 3)
            (set (running 1) 99)
            (check (= (running 1) 13))
            (function pinned (i64) Math :merge $fallback)
            (set (pinned 1) (Num 1))
            (set (pinned 1) (Num 2))
            (check (= (pinned 1) (Num 9)))
            (function wrapped (i64) Math :merge (Num (+ $step 1)))
            (set (wrapped 1) (Num 1))
            (set (wrapped 1) (Num 2))
            (check (= (wrapped 1) (Num 11)))

            (union $fallback (Num 0))
            (set (pinned 2) (Num 1))
            (set (pinned 2) (Num 2))
            (check (= (pinned 2) (Num 0)))
            (function nested (i64) Math :merge (Neg $fallback))
            (set (nested 1) (Num 1))
            (set (nested 1) (Num 2))
            (check (= (nested 1) (Neg (Num 0))))

            (sort V (Vec Math))
            (constructor Holder (V) Math)
            (function boxes (i64) V :merge (vec-of $fallback))
            (set (boxes 1) (vec-of (Num 1)))
            (set (boxes 1) (vec-of (Num 2)))
            (rule ((= v (boxes 1))) ((Holder v)))
            (run 1)
            (check (Holder (vec-of (Num 0))))
        "#;
        for threads in [1, 4] {
            for mut egraph in [
                EGraph::default(),
                EGraph::new_with_term_encoding(),
                EGraph::new_with_proofs().with_proof_testing(),
            ] {
                egraph.set_num_threads(threads);
                egraph.parse_and_run_program(None, source).unwrap();
            }
        }
    }

    #[test]
    fn primitive_global_premises_are_checked_against_the_program() {
        let source = r#"
            (let $n 2)
            (relation Result (i64))
            (rule ((= value $n)) ((Result value)) :name "global-premise")
            (run 1)
        "#;
        let mut egraph = EGraph::new_with_proofs();
        egraph.parse_and_run_program(None, source).unwrap();
        let outputs = egraph
            .parse_and_run_program(None, "(prove (Result 2))")
            .unwrap();
        let mut other_program = EGraph::new_with_proofs();
        other_program
            .parse_and_run_program(None, &source.replace("$n 2", "$n 3"))
            .unwrap();
        let mut proofs_checked = 0;
        for output in outputs {
            if let CommandOutput::ProveExists {
                mut proof_store,
                proof_id,
            } = output
            {
                proof_store
                    .check_proof(proof_id, &egraph.proof_check_program)
                    .unwrap();
                assert!(
                    proof_store
                        .check_proof(proof_id, &other_program.proof_check_program)
                        .is_err()
                );
                proofs_checked += 1;
            }
        }
        assert_eq!(proofs_checked, 1);
    }

    #[test]
    fn container_globals_are_rejected_in_popped_scopes_too() {
        for (sort, value) in [("i64", "1"), ("Math", "(Num 1)")] {
            let source = format!(
                "(datatype Math (Num i64)) (sort V (Vec {sort})) \
                 (push) (let $v (vec-of {value})) (pop)"
            );
            assert!(matches!(
                proof_rejection_reason(&source),
                ProofEncodingUnsupportedReason::LetBindingWithContainer
            ));
            let mut egraph = EGraph::default();
            let resolved = egraph.resolve_program(None, &source).unwrap();
            assert!(!crate::program_supports_proofs(
                &resolved,
                &egraph.type_info
            ));
        }
    }

    #[test]
    fn proof_support_recognizes_resolved_globals_after_pop() {
        let scoped = r#"
            (datatype Math (Num i64))
            (push)
            (let $value 1)
            (let $term (Num $value))
            (extract $term)
            (pop)
        "#;
        let mut egraph = EGraph::default();
        let resolved = egraph.resolve_program(None, scoped).unwrap();
        assert!(crate::program_supports_proofs(&resolved, &egraph.type_info));

        // Reusing a popped binding's name does not make a new function a global.
        let source = format!(
            "{scoped} (function $value () i64 :merge old) \
             (set ($value) 2) (extract (+ ($value) 0))"
        );
        let mut egraph = EGraph::default();
        let resolved = egraph.resolve_program(None, &source).unwrap();
        assert!(!crate::program_supports_proofs(
            &resolved,
            &egraph.type_info
        ));
    }

    /// A bridge supply for a firing where every term the head builds is new, so
    /// each one interns into itself. It never runs dry, so a walk drawing on it
    /// reaches the end of the head.
    fn interns_into_itself(store: &mut ProofBuilder<'_>, to_canonical: ProofId) -> Option<ProofId> {
        Some(store.reflexive(to_canonical))
    }

    #[test]
    fn rule_head_continuations_keep_shared_columns_and_proof_ids() {
        let mut graph = EGraph::new_with_proofs();
        graph
            .parse_and_run_program(
                None,
                "(datatype E (A) (F E) (G E))
                 (rule ((= x (A))) ((let first (F x)) (let second (G first))) :name \"build\")",
            )
            .unwrap();
        let rule = graph
            .proof_check_program
            .iter()
            .find_map(|command| match command {
                GenericNCommand::NormRule { rule } if rule.name == "build" => Some(rule),
                _ => None,
            })
            .unwrap();
        let mut next = 0;
        let plan = HeadPlan::new(&rule.head.0, &mut || {
            next += 1;
            format!("@test{next}")
        });
        let mut dag = TermDag::default();
        let inputs = head_input_bindings(&rule.head.0, &mut dag);
        let mut whole = ProofStore::new(dag.clone(), HashMap::default(), HashSet::default());
        let mut whole_synthesis = Synthesis::default();
        let mut uninterrupted = Firing::new(
            &rule.name,
            &plan,
            inputs.clone(),
            vec![],
            IndexMap::default(),
            Box::new(interns_into_itself),
        );
        let expected = uninterrupted
            .proofs(&mut ProofBuilder {
                store: &mut whole,
                synthesis: &mut whole_synthesis,
            })
            .to_vec();

        let mut resumed = ProofStore::new(dag, HashMap::default(), HashSet::default());
        let mut resumed_synthesis = Synthesis::default();
        let mut remaining = 1;
        let mut partial = Firing::new(
            &rule.name,
            &plan,
            inputs,
            vec![],
            IndexMap::default(),
            Box::new(move |store, proof| {
                if remaining == 0 {
                    return None;
                }
                remaining -= 1;
                interns_into_itself(store, proof)
            }),
        );
        partial.proofs(&mut ProofBuilder {
            store: &mut resumed,
            synthesis: &mut resumed_synthesis,
        });
        let walk = partial.into_walk();
        assert!(walk.reaches() > 0);
        let mut continuation = Firing::new(
            &rule.name,
            &plan,
            HashMap::default(),
            vec![],
            IndexMap::default(),
            Box::new(interns_into_itself),
        );
        continuation.carry_on(walk);
        assert_eq!(
            continuation.proofs(&mut ProofBuilder {
                store: &mut resumed,
                synthesis: &mut resumed_synthesis
            }),
            expected
        );
        assert_eq!(resumed.id_to_proof, whole.id_to_proof);
        assert_eq!(resumed.term_dag, whole.term_dag);
    }

    /// Stand a distinct constant in for every variable a rule head reads but
    /// does not itself bind, so the head can be processed without a match.
    fn head_input_bindings(
        actions: &[ResolvedAction],
        term_dag: &mut TermDag,
    ) -> HashMap<String, TermId> {
        fn read(expr: &ResolvedExpr, bound: &HashSet<String>, inputs: &mut Vec<String>) {
            expr.visit_vars(&mut |_, var| {
                if !bound.contains(&var.name) && !inputs.contains(&var.name) {
                    inputs.push(var.name.clone());
                }
            });
        }
        let mut bound: HashSet<String> = HashSet::default();
        let mut inputs = vec![];
        for action in actions {
            match action {
                GenericAction::Let(_, var, expr) => {
                    read(expr, &bound, &mut inputs);
                    bound.insert(var.name.clone());
                }
                GenericAction::Expr(_, expr) => read(expr, &bound, &mut inputs),
                GenericAction::Union(_, lhs, rhs) => {
                    read(lhs, &bound, &mut inputs);
                    read(rhs, &bound, &mut inputs);
                }
                GenericAction::Set(_, _, args, value) => {
                    for arg in args {
                        read(arg, &bound, &mut inputs);
                    }
                    read(value, &bound, &mut inputs);
                }
                GenericAction::Panic(..) | GenericAction::Change(..) => {}
            }
        }
        inputs
            .into_iter()
            .map(|name| {
                let term = term_dag.app(name.clone(), vec![]);
                (name, term)
            })
            .collect()
    }

    /// A rule head's proofs are the flat array the encoder names positions of and
    /// proof lifting rebuilds, so the array has to reach everything the head
    /// concludes — nothing may be left with no column to be named by. Pin it:
    /// walking each head states every proposition processing that head derives.
    #[test]
    fn walking_a_rule_head_states_every_proposition_it_concludes() {
        let source = r#"
            (datatype Math (Num i64) (Add Math Math) (Neg Math))
            (relation Seen (Math))
            (function Cost (Math) i64 :no-merge)

            (Add (Num 1) (Num 2))

            (rule ((= e (Add a b)))
                  ((union e (Add b a)))
                  :name "commute")

            (rule ((= e (Add a b)))
                  ((let inner (Neg a))
                   (let outer (Add inner b))
                   (union e outer)
                   (Seen outer))
                  :name "nest")

            (rule ((= e (Num n)))
                  ((set (Cost e) 1))
                  :name "cost")

            ;; A `union` neither of whose operands is a matched variable, so the
            ;; orientation check has to read both operands' own conclusions.
            (rule ((Seen s))
                  ((union (Neg s) (Add s s)))
                  :name "both_built")

            (run 2)
            (prove (= (Add (Num 1) (Num 2)) (Add (Num 2) (Num 1))))
        "#;

        let mut egraph = EGraph::new_with_proofs();
        egraph.parse_and_run_program(None, source).unwrap();

        let rules: Vec<_> = egraph
            .proof_check_program
            .iter()
            .filter_map(|cmd| match cmd {
                GenericNCommand::NormRule { rule } => Some(rule),
                _ => None,
            })
            .collect();
        let names: Vec<_> = rules.iter().map(|rule| rule.name.as_str()).collect();
        for expected in ["commute", "nest", "cost", "both_built"] {
            assert!(
                names.contains(&expected),
                "rule '{expected}' not in {names:?}"
            );
        }

        for rule in rules {
            let actions = &rule.head.0;
            let mut term_dag = TermDag::default();
            let inputs = head_input_bindings(actions, &mut term_dag);

            let mut minted = 0usize;
            let mut fresh = || {
                minted += 1;
                format!("@union-operand-{minted}")
            };
            let plan = HeadPlan::new(actions, &mut fresh);
            let mut store = ProofStore::new(term_dag, HashMap::default(), HashSet::default());
            let mut store_synthesis = Synthesis::default();
            let expected = head_conclusions(&rule.name, actions, inputs.clone(), &mut store);
            // No premises, and every term the head builds interns into itself, so
            // each column states the head's conclusion there rather than one about
            // an e-class it interned into — and the walk reaches the whole head.
            let mut firing = Firing::new(
                &rule.name,
                &plan,
                inputs,
                vec![],
                IndexMap::default(),
                Box::new(interns_into_itself),
            );
            let columns: Vec<_> = firing
                .proofs(&mut ProofBuilder {
                    store: &mut store,
                    synthesis: &mut store_synthesis,
                })
                .iter()
                .flatten()
                .copied()
                .collect();
            let stated: HashSet<_> = columns
                .into_iter()
                .map(|proof| store.get(proof).proposition().clone())
                .collect();
            for (what, prop) in expected {
                assert!(
                    stated.contains(&prop),
                    "rule '{}' concludes {what}, which no column of its head states",
                    rule.name
                );
            }
        }
    }

    /// The encoder names each rule proof row by the column its walk of the head
    /// is at, and proof lifting reads that column out of the array [`Firing`]
    /// builds by walking the same head. Both claim their runs from
    /// [`HeadLayout`], which checks the position each is at as it goes, so the
    /// two cannot disagree about a run's length. Pin what is left: every column
    /// an encoded head writes names a proof the walk produces, and one the head
    /// writes a row for — so a numbering that slipped within a run fails here.
    #[test]
    fn every_column_an_encoded_head_writes_is_one_the_walk_produces() {
        let source = r#"
            (datatype Math (Num i64) (Add Math Math) (Neg Math))
            (relation Seen (Math))
            (function Cost (Math) i64 :no-merge)
            (let g (Num 7))

            (Add (Num 1) (Num 2))

            (rule ((= e (Add a b)))
                  ((union e (Add b a)))
                  :name "commute")

            (rule ((= e (Add a b)))
                  ((let inner (Neg a))
                   (let outer (Add inner b))
                   (union e outer)
                   (Seen outer))
                  :name "nest")

            (rule ((= e (Num n)))
                  ((set (Cost e) 1))
                  :name "cost")

            ;; A head reading a global, so `remove_globals` appends a body fact.
            (rule ((Seen s))
                  ((Seen (Add s g)))
                  :name "with_global")

            ;; A `union` of two matched variables: neither operand is built, so
            ;; the orientation reads both endpoints' own conclusions.
            (rule ((= e (Add a b)) (= f (Add b a)))
                  ((union e f))
                  :name "matched_union")

            ;; A second `union` on an already-optimized variable stays a `union`,
            ;; with a connector on each operand, so the orientation reads two
            ;; composed columns.
            (rule ((Seen s))
                  ((let p (Neg s))
                   (union p s)
                   (union p (Add s s)))
                  :name "chained_union")
        "#;

        // Nothing above runs, so the columns below are read by this test alone
        // rather than by proof lifting firing the rules.
        //
        // The rules as the checker replays them: the heads [`Firing`] walks.
        let mut checker = EGraph::new_with_proofs();
        checker.parse_and_run_program(None, source).unwrap();
        let written: HashMap<&str, &crate::ast::ResolvedRule> = checker
            .proof_check_program
            .iter()
            .filter_map(|cmd| match cmd {
                GenericNCommand::NormRule { rule } => Some((rule.name.as_str(), rule)),
                _ => None,
            })
            .collect();

        let mut encoder = EGraph::new_with_proofs();
        let commands = encoder.resolve_program(None, source).unwrap();
        let names = encoder.proof_state.proof_names.clone();

        let mut covered: Vec<(&str, usize)> = vec![];
        for command in &commands {
            let ResolvedCommand::Rule { rule } = command else {
                continue;
            };
            let Some(walked) = written.get(rule.name.as_str()) else {
                continue;
            };
            // Every rule proof row the head writes: `(mint-Rule_k! … col)` or
            // `(mint-RuleLink! prev bridge col)`. The column is the last
            // argument, as a literal or as the `proof-of-max` over the two
            // columns a `union` orients between.
            let columns: Vec<i64> = rule
                .head
                .0
                .iter()
                .filter_map(|action| {
                    let (relation, args) = mint_call(action)?;
                    (names.fused_rule_arity(relation).is_some()
                        || relation == names.rule_link_constructor)
                        .then(|| args.last())
                        .flatten()
                })
                .flat_map(|column| {
                    let mut out = vec![];
                    int_literals(column, &mut out);
                    out
                })
                .collect();
            if columns.is_empty() {
                continue;
            }

            let actions = &walked.head.0;
            let mut term_dag = TermDag::default();
            let inputs = head_input_bindings(actions, &mut term_dag);
            let mut minted = 0usize;
            let mut fresh = || {
                minted += 1;
                format!("@union-operand-{minted}")
            };
            let plan = HeadPlan::new(actions, &mut fresh);
            let layout = &plan.layout;
            let mut store = ProofStore::new(term_dag, HashMap::default(), HashSet::default());
            let mut store_synthesis = Synthesis::default();
            let mut firing = Firing::new(
                &walked.name,
                &plan,
                inputs,
                vec![],
                IndexMap::default(),
                Box::new(interns_into_itself),
            );
            let filled: Vec<bool> = firing
                .proofs(&mut ProofBuilder {
                    store: &mut store,
                    synthesis: &mut store_synthesis,
                })
                .iter()
                .map(Option::is_some)
                .collect();

            let mut named = 0usize;
            for column in &columns {
                // `-1` is the encoder's placeholder for a position the head
                // concludes nothing about, whose proof nothing reads back.
                if *column < 0 {
                    continue;
                }
                let column = *column as usize;
                assert!(
                    filled.get(column).copied().unwrap_or(false),
                    "rule '{}' writes column {column}, which its head walk does not \
                     produce (columns filled: {filled:?})",
                    rule.name
                );
                // A head writes no row for a guest's dropped `union` — that is
                // folded into the view row beside it — so a column landing on one
                // is a column the walk numbers differently.
                let held = layout.proof_at(column);
                assert!(
                    !matches!(held, Some(HeadProof::DroppedEdge)),
                    "rule '{}' writes column {column}, which its head walk fills \
                     with {held:?} — a proof no head writes a row for",
                    rule.name
                );
                named += 1;
            }
            covered.push((rule.name.as_str(), named));
        }

        // Guard against a vacuous pass: every rule above must write a numbered
        // column, so a head that stops writing them fails here rather than
        // silently dropping out of the check.
        for expected in [
            "commute",
            "nest",
            "cost",
            "with_global",
            "matched_union",
            "chained_union",
        ] {
            let named = covered
                .iter()
                .find(|(name, _)| *name == expected)
                .map(|(_, named)| *named)
                .unwrap_or_else(|| {
                    panic!("rule '{expected}' wrote no rule proof row: {covered:?}")
                });
            assert!(
                named > 0,
                "rule '{expected}' wrote only unnumbered columns: {covered:?}"
            );
        }
    }

    /// The relation `action` mints a row of, with the row's arguments (the
    /// minted id excluded); `None` for any other action.
    fn mint_call(action: &ResolvedAction) -> Option<(&str, &[ResolvedExpr])> {
        let ResolvedAction::Let(_, _, ResolvedExpr::Call(_, ResolvedCall::Primitive(prim), args)) =
            action
        else {
            return None;
        };
        let relation = crate::proofs::proof_fresh::mint_prim_relation(prim.name())?;
        Some((relation, args))
    }

    /// Every integer literal in `expr`, in order.
    fn int_literals(expr: &ResolvedExpr, out: &mut Vec<i64>) {
        match expr {
            ResolvedExpr::Lit(_, Literal::Int(n)) => out.push(*n),
            ResolvedExpr::Call(_, _, args) => {
                for arg in args {
                    int_literals(arg, out);
                }
            }
            ResolvedExpr::Lit(..) | ResolvedExpr::Var(..) => {}
        }
    }

    /// What a rule head concludes, derived independently of the walk that
    /// produces its proofs: every call it evaluates exists, and every `union`
    /// holds in both directions.
    fn head_conclusions(
        rule_name: &str,
        actions: &[ResolvedAction],
        mut bindings: HashMap<String, TermId>,
        store: &mut ProofStore,
    ) -> Vec<(String, Proposition)> {
        fn eval(
            rule_name: &str,
            expr: &ResolvedExpr,
            bindings: &HashMap<String, TermId>,
            store: &mut ProofStore,
        ) -> TermId {
            eval_expr_with_subst(rule_name, expr, &mut store.term_dag, bindings)
                .unwrap_or_else(|e| panic!("rule '{rule_name}' head did not evaluate: {e}"))
                .0
        }
        fn exists(
            rule_name: &str,
            expr: &ResolvedExpr,
            bindings: &HashMap<String, TermId>,
            store: &mut ProofStore,
            out: &mut Vec<(String, Proposition)>,
        ) {
            let ResolvedExpr::Call(_, _, args) = expr else {
                return;
            };
            for arg in args {
                exists(rule_name, arg, bindings, store, out);
            }
            let term = eval(rule_name, expr, bindings, store);
            out.push((format!("that {expr} exists"), Proposition::new(term, term)));
        }

        let mut out = vec![];
        for action in actions {
            match action {
                GenericAction::Let(_, var, expr) => {
                    exists(rule_name, expr, &bindings, store, &mut out);
                    let term = eval(rule_name, expr, &bindings, store);
                    bindings.insert(var.name.clone(), term);
                }
                GenericAction::Expr(_, expr) => exists(rule_name, expr, &bindings, store, &mut out),
                GenericAction::Union(_, lhs, rhs) => {
                    exists(rule_name, lhs, &bindings, store, &mut out);
                    exists(rule_name, rhs, &bindings, store, &mut out);
                    let lhs_term = eval(rule_name, lhs, &bindings, store);
                    let rhs_term = eval(rule_name, rhs, &bindings, store);
                    out.push((
                        format!("{lhs} = {rhs}"),
                        Proposition::new(lhs_term, rhs_term),
                    ));
                    out.push((
                        format!("{rhs} = {lhs}"),
                        Proposition::new(rhs_term, lhs_term),
                    ));
                }
                GenericAction::Set(span, func, args, value) => {
                    let mut row = args.to_vec();
                    row.push(value.clone());
                    let row = ResolvedExpr::Call(span.clone(), func.clone(), row);
                    exists(rule_name, &row, &bindings, store, &mut out);
                }
                GenericAction::Panic(..) | GenericAction::Change(..) => {}
            }
        }
        out
    }

    /// A rule proof records no terms, so a body variable bound to a value the
    /// body computed — a primitive's result, a container's — reaches the
    /// checker only by replaying the rule. Each case below binds one that way
    /// and proves a conclusion that needs it.
    #[test]
    fn rule_proofs_check_with_computed_body_values() {
        let cases = [
            // a computed String
            r#"(relation Strings (String String))
               (Strings "hello" "world")
               (rule ((Strings a b) (= res (+ a " " b)))
                     ((Strings "found" "hello world")) :name "concat")
               (run 1)
               (prove (Strings "found" "hello world"))"#,
            // a non-eq container matched in the body and read
            r#"(sort IVec (Vec i64))
               (relation HasVec (IVec))
               (relation VLen (i64))
               (HasVec (vec-of 1 2 3))
               (rule ((HasVec v) (= n (vec-length v))) ((VLen n)) :name "vec-len")
               (run 1)
               (prove (VLen 3))"#,
            // a non-eq container whose read computes a base value
            r#"(sort SMap (Map String i64))
               (relation HasMap (SMap))
               (relation MapVal (i64))
               (HasMap (map-insert (map-empty) "a" 7))
               (rule ((HasMap m) (= v (map-get m "a"))) ((MapVal v)) :name "map-get")
               (run 1)
               (prove (MapVal 7))"#,
        ];

        for source in cases {
            let mut egraph = EGraph::new_with_proofs();
            egraph
                .parse_and_run_program(None, source)
                .unwrap_or_else(|e| panic!("{source}\nfailed: {e}"));
        }
    }

    /// The encoding reads `@UF` from rule actions under
    /// `:unsafe-seminaive` — in user rule heads and in the indexed rebuild
    /// rule. Assert this produces the same database as the safe baseline (the
    /// same rules annotated `:naive`), for a hardcoded handful of files
    /// (running it across all tests would be too slow).
    #[test]
    fn unsafe_seminaive_matches_naive() {
        let files = [
            "tests/calc.egg",
            "tests/integer_math.egg",
            "tests/fibonacci-demand.egg",
            "tests/until.egg",
        ];

        for file in files {
            let source = std::fs::read_to_string(file)
                .unwrap_or_else(|e| panic!("couldn't read {file}: {e}"));

            let encode = |naive: bool| -> String {
                let mut egraph = crate::EGraph::new_with_proofs();
                egraph.proof_state.force_proof_naive = naive;
                egraph
                    .resolve_program(Some(file.to_string()), &source)
                    .unwrap_or_else(|e| panic!("{file} resolve (naive={naive}) failed: {e}"))
                    .iter()
                    .map(|cmd| cmd.to_string())
                    .collect::<Vec<_>>()
                    .join("\n")
            };

            // Guard against a vacuous comparison: both `:unsafe-seminaive`
            // sites must be present, and the knob must flip every one of them,
            // since a rule left `:unsafe-seminaive` runs identically on both
            // sides. Only the rebuild rules carry `:internal-include-subsumed`.
            let unsafe_encoding = encode(false);
            let (rebuild, rule_head): (Vec<&str>, Vec<&str>) = unsafe_encoding
                .lines()
                .filter(|line| line.contains(":unsafe-seminaive"))
                .partition(|line| line.contains(":internal-include-subsumed"));
            assert!(
                !rule_head.is_empty(),
                "expected {file} to encode a rule head `:unsafe-seminaive`"
            );
            assert!(
                !rebuild.is_empty(),
                "expected {file} to encode the rebuild rule `:unsafe-seminaive`"
            );
            assert!(
                !encode(true).contains(":unsafe-seminaive"),
                "`force_proof_naive` left `:unsafe-seminaive` in {file}, so the \
                 comparison does not cover those rules"
            );

            // `print-size` summarizes the whole database (per-function row
            // counts, sorted) deterministically.
            let program = format!("{source}\n(print-size)");

            let run = |naive: bool| -> Vec<CommandOutput> {
                let mut egraph = crate::EGraph::new_with_proofs();
                egraph.proof_state.force_proof_naive = naive;
                egraph
                    .parse_and_run_program(Some(file.to_string()), &program)
                    .unwrap_or_else(|e| panic!("{file} (naive={naive}) failed: {e}"))
            };

            let unsafe_seminaive = CommandOutput::snapshot_stable_under_proof_encoding(&run(false));
            let naive = CommandOutput::snapshot_stable_under_proof_encoding(&run(true));

            assert_eq!(
                unsafe_seminaive, naive,
                ":unsafe-seminaive and :naive proof encodings disagree for {file}"
            );
        }
    }

    /// A user rule marked `:naive` must stay `:naive` through proof encoding;
    /// dropping it would silently switch the rule to seminaive evaluation.
    #[test]
    fn proof_encoding_preserves_naive() {
        // The second case binds an eq-sort body var. Both must stay naive.
        let cases = [
            r#"(relation r (i64))
               (relation s (i64))
               (rule ((r x)) ((s x)) :naive :name "keep")"#,
            r#"(sort Math)
               (constructor Num (i64) Math)
               (constructor Neg (Math) Math)
               (relation seen (Math))
               (rule ((Neg m)) ((seen m)) :naive :name "keep")"#,
        ];
        for source in cases {
            let mut egraph = crate::EGraph::new_with_proofs();
            let resolved = egraph.resolve_program(None, source).unwrap();
            let rule = resolved
                .iter()
                .find_map(|c| match c {
                    ResolvedCommand::Rule { rule } if rule.name == "keep" => Some(rule),
                    _ => None,
                })
                .expect("instrumented rule not found");
            assert_eq!(
                rule.eval_mode,
                RuleEvalMode::Naive,
                "proof encoding did not preserve :naive for:\n{source}"
            );
        }
    }

    #[test]
    fn proof_encoding_hoists_unnamed_rule_name_in_actions() {
        let source = r#"
            (datatype VeryLongExpressionForRuleNameHoisting
              (VeryLongLeafConstructorForRuleNameHoisting i64)
              (VeryLongUnaryConstructorForRuleNameHoisting VeryLongExpressionForRuleNameHoisting)
              (VeryLongBinaryConstructorForRuleNameHoisting
                VeryLongExpressionForRuleNameHoisting
                VeryLongExpressionForRuleNameHoisting))
            (relation VeryLongSeedRelationForRuleNameHoisting
              (VeryLongExpressionForRuleNameHoisting))

            (VeryLongSeedRelationForRuleNameHoisting
              (VeryLongLeafConstructorForRuleNameHoisting 1))

            (rule
              ((VeryLongSeedRelationForRuleNameHoisting original))
              ((let wrapped
                 (VeryLongUnaryConstructorForRuleNameHoisting original))
               (let paired
                 (VeryLongBinaryConstructorForRuleNameHoisting wrapped original))
               (union wrapped paired)))

            (run 1)
            (prove
              (= (VeryLongUnaryConstructorForRuleNameHoisting
                   (VeryLongLeafConstructorForRuleNameHoisting 1))
                 (VeryLongBinaryConstructorForRuleNameHoisting
                   (VeryLongUnaryConstructorForRuleNameHoisting
                     (VeryLongLeafConstructorForRuleNameHoisting 1))
                   (VeryLongLeafConstructorForRuleNameHoisting 1))))
        "#;

        let mut egraph = EGraph::new_with_proofs();
        let commands = egraph.resolve_program(None, source).unwrap();
        // Only the rows carrying premises inline name the rule; a later column's
        // link reads the name off the row it chains onto.
        let names = &egraph.proof_state.proof_names;
        let rule_constructors: HashSet<String> = names
            .rule_fused_declared
            .iter()
            .map(|arity| names.fused_rule(*arity))
            .collect();
        let rule = commands
            .iter()
            .find_map(|command| match command {
                ResolvedCommand::Rule { rule }
                    if rule
                        .name
                        .contains("VeryLongSeedRelationForRuleNameHoisting") =>
                {
                    Some(rule)
                }
                _ => None,
            })
            .expect("instrumented unnamed rule not found");
        assert!(
            rule.name.len() > 256,
            "expected a long synthesized rule name"
        );

        let rule_name_vars = rule
            .head
            .0
            .iter()
            .filter_map(|action| match action {
                ResolvedAction::Let(_, var, ResolvedExpr::Lit(_, Literal::String(value)))
                    if value == &rule.name =>
                {
                    Some(var.name.as_str())
                }
                _ => None,
            })
            .collect::<Vec<_>>();
        assert_eq!(
            rule_name_vars.len(),
            1,
            "the synthesized rule name should be bound once in the actions"
        );
        let rule_name_var = rule_name_vars[0];

        // Proof constructors are relations, so a rule proof carrying its premises
        // inline is emitted as a `(let <id> (mint-@Rule_1! <rule-name> <premise>
        // <column>))` action — the rule has one body fact. Count those mints and
        // check they reuse the hoisted rule-name variable as their first
        // argument.
        let rule_uses = rule
            .head
            .0
            .iter()
            .filter(|action| {
                let Some((relation, args)) = mint_call(action) else {
                    return false;
                };
                if !rule_constructors.contains(relation) {
                    return false;
                }
                assert!(
                    matches!(
                        args.first(),
                        Some(ResolvedExpr::Var(_, var)) if var.name == rule_name_var
                    ),
                    "generated Rule constructor did not reuse the rule-name variable"
                );
                true
            })
            .count();
        assert!(
            rule_uses > 0,
            "expected the rule to emit a Rule constructor carrying its premises"
        );

        EGraph::new_with_proofs()
            .parse_and_run_program(None, source)
            .expect("hoisted rule-name proof should pass the checker");
    }

    /// A rule proof carries its premises inline, in a constructor declared per
    /// premise count ahead of the program that needs it. A program run in pieces
    /// must therefore declare the arities each piece introduces, not just the
    /// first.
    #[test]
    fn rule_premise_arities_are_declared_per_program() {
        let mut egraph = EGraph::new_with_proofs();
        egraph
            .parse_and_run_program(
                None,
                "(datatype Math (Add Math Math) (Num i64))
                 (rewrite (Add a b) (Add b a))",
            )
            .unwrap();
        assert!(
            !egraph
                .proof_state
                .proof_names
                .rule_fused_declared
                .contains(&2),
            "the first program has no two-premise rule, so it must not declare that arity"
        );
        // Two body facts, so a premise count the first program never declared.
        egraph
            .parse_and_run_program(
                None,
                "(relation Seed (Math))
                 (rule ((Seed x) (= x (Add a b))) ((union x (Add b (Add a b)))))
                 (Seed (Add (Num 1) (Num 2)))
                 (run 2)
                 (prove (= (Add (Num 1) (Num 2))
                           (Add (Num 2) (Add (Num 1) (Num 2)))))",
            )
            .unwrap();
        assert!(
            egraph
                .proof_state
                .proof_names
                .rule_fused_declared
                .contains(&2),
            "the second program's two-premise rule should have declared that arity"
        );
    }

    /// The encoder records non-recomputable flat facts, plus trailing global
    /// lookups. Congruence lifting recovers flat premises in order; flattening's
    /// lifter then reconstructs the written facts for the source checker.
    #[test]
    fn rule_premises_cover_the_written_body_facts() {
        let source = r#"
            (datatype Math (Add Math Math) (Num i64))
            (relation Seen (Math))
            (let g (Num 7))
            ;; One written body fact, and a head that reads a global.
            (rule ((Seen x)) ((Seen (Add x g))) :name "with_global")
            ;; Two written body facts and no global.
            (rule ((Seen x) (= x (Add a b))) ((Seen a)) :name "without_global")
            ;; Three written body facts, of which the guard's premise is a
            ;; reflexive fiat over a base value, so no premise records it.
            (rule ((Seen x) (= x (Add (Num n) b)) (> n 0)) ((Seen b)) :name "with_guard")
            (Seen (Num 1))
            (run 2)
            (prove (Seen (Add (Num 1) (Num 7))))
        "#;

        // The rules as the checker replays them: before `remove_globals`.
        let mut checker = EGraph::new_with_proofs();
        checker.parse_and_run_program(None, source).unwrap();
        let written: HashMap<String, Vec<ResolvedFact>> = checker
            .proof_check_program
            .iter()
            .filter_map(|cmd| match cmd {
                GenericNCommand::NormRule { rule } => Some((rule.name.clone(), rule.body.clone())),
                _ => None,
            })
            .collect();
        let flattened: HashMap<String, Vec<ResolvedFact>> = checker
            .proof_check_program
            .iter()
            .filter_map(|cmd| match cmd {
                GenericNCommand::NormRule { rule } => Some((
                    rule.name.clone(),
                    super::super::flatten::FlatQuery::for_rule(rule).facts,
                )),
                _ => None,
            })
            .collect();

        // The rules as the encoder emits them: the premise count is the arity of
        // the `Rule_<k>` constructor each head writes.
        let mut encoder = EGraph::new_with_proofs();
        let commands = encoder.resolve_program(None, source).unwrap();
        let names = encoder.proof_state.proof_names.clone();
        let mut recorded: HashMap<String, usize> = HashMap::default();
        for command in &commands {
            let ResolvedCommand::Rule { rule } = command else {
                continue;
            };
            if !written.contains_key(&rule.name) {
                continue;
            }
            let premises = rule
                .head
                .0
                .iter()
                .filter_map(|action| names.fused_rule_arity(mint_call(action)?.0))
                .max()
                .unwrap_or_else(|| panic!("rule '{}' wrote no inline rule proof", rule.name));
            recorded.insert(rule.name.clone(), premises);
        }

        // Holds for every rule the checker replays, including the one `prove`
        // generates: lifting recomputes a gated premise instead of reading a
        // recorded one, so only the ungated facts need covering.
        for (name, premises) in &recorded {
            let facts = recomputable_premises(&flattened[name], &|_| false)
                .iter()
                .filter(|gated| !**gated)
                .count();
            assert!(
                *premises >= facts,
                "rule '{name}' recorded {premises} premises for a flat body of {facts} recorded facts"
            );
        }
        // Pin both sides of the inequality, so neither half can drift unnoticed:
        // the global reference adds exactly one trailing lookup fact, a rule
        // without one records exactly its flat facts, and a gated fact records
        // none.
        assert_eq!(
            recorded.get("with_global").copied(),
            Some(flattened["with_global"].len() + 1),
            "a head reading a global should record one extra premise"
        );
        assert_eq!(
            recorded.get("without_global").copied(),
            Some(flattened["without_global"].len()),
            "a rule mentioning no global should record one premise per flat fact"
        );
        assert_eq!(
            recorded.get("with_guard").copied(),
            Some(flattened["with_guard"].len() - 1),
            "a base-value guard should record no premise"
        );

        assert_eq!(
            flattened["with_guard"].len(),
            written["with_guard"].len() + 1
        );

        // The extras being *trailing* is what makes pairing by position correct,
        // and it rests entirely on `remove_globals` mapping the flat facts in
        // place and appending the lookups after them. No written body here
        // mentions a global, so the mapping is the identity and the prefix
        // compares exactly.
        let removed = remove_globals(
            super::super::flatten::flatten_program(checker.proof_check_program.clone()),
            &mut SymbolGen::new("premise_order".to_string()),
            &mut Default::default(),
        );
        let mut compared = 0;
        for command in &removed {
            let GenericNCommand::NormRule { rule } = command else {
                continue;
            };
            let before = &flattened[&rule.name];
            assert!(
                rule.body.len() >= before.len(),
                "`remove_globals` dropped a body fact of rule '{}'",
                rule.name
            );
            for (at, (after, before)) in rule.body.iter().zip(before).enumerate() {
                assert_eq!(
                    after, before,
                    "rule '{}' fact {at} is not the written one after `remove_globals`",
                    rule.name
                );
            }
            compared += 1;
        }
        assert_eq!(
            compared,
            written.len(),
            "every rule the checker replays should have been compared"
        );
    }

    /// An e-graph with proofs on and `proof-id`: a primitive returning an
    /// eq-sort value it was handed no container to read out of.
    fn proof_id_egraph() -> EGraph {
        let mut egraph = EGraph::default();
        let validator =
            |_: &mut TermDag, args: &[TermId]| -> Option<TermId> { args.first().copied() };
        add_primitive_with_validator!(
            &mut egraph,
            "proof-id" = |x: #| -> # { x },
            validator
        );
        egraph.with_proofs_enabled()
    }

    /// The prelude the `proof-id` rules below run against.
    const PROOF_ID_PRELUDE: &str = r#"
        (datatype Math
          (Done)
          (Num i64))
        (relation Seed (Math))
        (relation Seen (Math))

        (Seed (Num 1))
    "#;

    // An eq-sort value a primitive computes without being handed a container is
    // named by no view row, so there is no reflexive anchor for it. The premise
    // of the fact binding it *is* that anchor, so the rule is rejected whether
    // or not the actions read the value.
    #[test]
    fn proof_support_rejects_eq_sort_primitive_results_without_a_container() {
        for head in ["((Done))", "((Seen x))"] {
            let err = proof_id_egraph()
                .parse_and_run_program(
                    None,
                    &format!(
                        r#"{PROOF_ID_PRELUDE}
                        (rule ((Seed y)
                               (= x (proof-id y)))
                              {head}
                              :name "use-proof-id")
                        "#
                    ),
                )
                .unwrap_err();
            assert!(
                matches!(
                    err,
                    Error::UnsupportedProofCommand {
                        reason:
                            ProofEncodingUnsupportedReason::EqSortPrimitiveResultWithoutContainer,
                        ..
                    }
                ),
                "expected EqSortPrimitiveResultWithoutContainer for head {head}, got {err:?}"
            );
        }
    }

    // The same value, in a body position whose premise drops its anchor: a view
    // atom's argument, and the right-hand side of a term the query builds. Each
    // rule encodes, and the proof of what it concludes checks.
    #[test]
    fn proof_mode_allows_an_eq_sort_primitive_result_whose_anchor_goes_unread() {
        for body in [
            "(Seed (proof-id y))",
            "(= (Num n) (proof-id y))",
            // The value is also matched by a view atom, which anchors it.
            "(= x (proof-id y)) (Seed x)",
            // The value is aliased to a variable a view atom anchors.
            "(= x (proof-id y)) (Seed z) (= x z)",
        ] {
            proof_id_egraph()
                .parse_and_run_program(
                    None,
                    &format!(
                        r#"{PROOF_ID_PRELUDE}
                        (rule ((Seed y) {body})
                              ((Seen y))
                              :name "read-a-proof-id")
                        (run 1)
                        (prove (Seen (Num 1)))
                        "#
                    ),
                )
                .unwrap_or_else(|err| panic!("body `{body}` should encode, got {err:?}"));
        }
    }

    /// A guard reads its own expression's premise — there is no second side to
    /// drop it against — so a guard over an unanchored value must be rejected by
    /// proof support rather than reaching the encoder's anchor assertion.
    #[test]
    fn proof_support_rejects_a_guard_over_an_unanchored_value() {
        for (body, expected) in [
            (
                "(proof-id y)",
                ProofEncodingUnsupportedReason::EqSortPrimitiveResultWithoutContainer,
            ),
            (
                "(= v (vec-of y)) (vec-get v 0)",
                ProofEncodingUnsupportedReason::ContainerCreatedInQueryProvedAbout,
            ),
        ] {
            let err = proof_id_egraph()
                .parse_and_run_program(
                    None,
                    &format!(
                        r#"{PROOF_ID_PRELUDE}
                        (sort MathVec (Vec Math))
                        (rule ((Seed y) {body})
                              ((Seen y))
                              :name "guard-over-an-unanchored-value")
                        "#
                    ),
                )
                .unwrap_err();
            let reason = match &err {
                Error::UnsupportedProofCommand { reason, .. } => format!("{reason:?}"),
                other => panic!("expected an unsupported-proof error for `{body}`, got {other:?}"),
            };
            assert_eq!(
                reason,
                format!("{expected:?}"),
                "wrong rejection reason for guard `{body}`"
            );
        }
    }

    #[test]
    fn proof_support_rejects_naive_eq_sort_primitive_results_in_facts() {
        let err = proof_id_egraph()
            .parse_and_run_program(
                None,
                &format!(
                    r#"{PROOF_ID_PRELUDE}
                    (rule ((Seed y)
                           (= x (proof-id y)))
                          ((Done))
                          :naive
                          :name "naive-use-proof-id")
                    "#
                ),
            )
            .unwrap_err();

        assert!(
            matches!(
                err,
                Error::UnsupportedProofCommand {
                    reason: ProofEncodingUnsupportedReason::NaiveEqSortPrimitiveFact,
                    ..
                }
            ),
            "expected NaiveEqSortPrimitiveFact, got {err:?}"
        );
    }

    #[test]
    fn proof_mode_allows_eq_container_primitive_results_in_facts() {
        // A real (presort-declared) eq-container sort, so the term/proof
        // encoding builds its rebuild primitive. A custom identity primitive
        // returns an existing eq-container value, exercising the
        // eq-container-primitive-result-in-a-fact path under proofs.
        let mut egraph = EGraph::new_with_proofs();
        egraph
            .parse_and_run_program(
                None,
                r#"
                (datatype E (Mk))
                (sort EqContainer (Vec E))
                "#,
            )
            .unwrap();

        let eq_container_sort = egraph
            .type_info
            .get_sort_by_name("EqContainer")
            .expect("EqContainer sort")
            .clone();
        let validator =
            |_: &mut TermDag, args: &[TermId]| -> Option<TermId> { args.first().copied() };
        add_primitive_with_validator!(
            &mut egraph,
            "proof-container-id" = |x: # (eq_container_sort)| -> # (eq_container_sort) { x },
            validator
        );

        egraph
            .parse_and_run_program(
                None,
                r#"
                (relation SeedContainer (EqContainer))
                (relation Done ())

                (SeedContainer (vec-of (Mk)))

                (rule ((SeedContainer ys)
                       (= xs (proof-container-id ys)))
                      ((Done))
                      :name "use-proof-container-id")

                (run 1)
                (prove (Done))
                "#,
            )
            .unwrap();
    }

    #[test]
    #[should_panic(expected = "Primitive 'proof-container-reject' validation failed")]
    fn proof_checker_validates_container_primitive_facts() {
        let mut egraph = EGraph::new_with_proofs();
        egraph
            .parse_and_run_program(
                None,
                r#"
                (datatype E (Mk))
                (sort EqContainer (Vec E))
                "#,
            )
            .unwrap();

        let eq_container_sort = egraph
            .type_info
            .get_sort_by_name("EqContainer")
            .expect("EqContainer sort")
            .clone();
        let validator = |_: &mut TermDag, _: &[TermId]| -> Option<TermId> { None };
        add_primitive_with_validator!(
            &mut egraph,
            "proof-container-reject" = |x: # (eq_container_sort)| -> # (eq_container_sort) { x },
            validator
        );

        egraph
            .parse_and_run_program(
                None,
                r#"
                (relation SeedContainer (EqContainer))
                (relation Done ())

                (SeedContainer (vec-of (Mk)))

                (rule ((SeedContainer ys)
                       (proof-container-reject ys))
                      ((Done))
                      :name "reject-invalid-container-fact")

                (run 1)
                (prove (Done))
                "#,
            )
            .unwrap();
    }

    #[test]
    fn proof_extraction_skips_container_primitive_validation() {
        let mut egraph = EGraph::default().with_proof_extraction();
        egraph
            .parse_and_run_program(
                None,
                r#"
                (datatype E (Mk))
                (sort EqContainer (Vec E))
                "#,
            )
            .unwrap();

        let eq_container_sort = egraph
            .type_info
            .get_sort_by_name("EqContainer")
            .expect("EqContainer sort")
            .clone();
        let validator = |_: &mut TermDag, _: &[TermId]| -> Option<TermId> { None };
        add_primitive_with_validator!(
            &mut egraph,
            "proof-container-reject" = |x: # (eq_container_sort)| -> # (eq_container_sort) { x },
            validator
        );

        let outputs = egraph
            .parse_and_run_program(
                None,
                r#"
                (relation SeedContainer (EqContainer))
                (relation Done ())

                (SeedContainer (vec-of (Mk)))

                (rule ((SeedContainer ys)
                       (proof-container-reject ys))
                      ((Done))
                      :name "reject-invalid-container-fact")

                (run 1)
                (check (Done))
                "#,
            )
            .unwrap();
        assert!(
            outputs
                .iter()
                .any(|output| matches!(output, CommandOutput::ProveExists { .. }))
        );
    }

    #[test]
    fn proof_extraction_still_rejects_a_false_check() {
        let error = EGraph::default()
            .with_proof_extraction()
            .parse_and_run_program(
                None,
                r#"
                (relation Done ())
                (check (Done))
                "#,
            )
            .unwrap_err();

        assert!(
            matches!(
                error,
                Error::ProofError {
                    error: ProveExistsError::QueryDidNotMatch { .. },
                    ..
                }
            ),
            "expected QueryDidNotMatch, got {error:?}"
        );
    }

    // A container constructed in the query body and not used in an action: the
    // binding fact's proof is the container's reflexive `Eval`, which the rule
    // check re-derives with the typed primitive.
    #[test]
    fn proof_mode_query_constructed_container_not_used_in_action() {
        let mut egraph = EGraph::new_with_proofs();
        egraph
            .parse_and_run_program(
                None,
                r#"
                (datatype E (Mk))
                (sort EqContainer (Vec E))
                (relation SeedElem (E))
                (relation Done ())

                (SeedElem (Mk))

                (rule ((SeedElem e)
                       (= xs (vec-of e)))
                      ((Done))
                      :name "new-container-in-body")

                (run 1)
                (prove (Done))
                "#,
            )
            .unwrap();
    }

    // Two elements read out of a container a view row anchors: each read's
    // reflexive anchor is a projection off that row, so the fact between them
    // gets a real premise.
    #[test]
    fn proof_mode_equates_two_container_element_reads() {
        let mut egraph = EGraph::new_with_proofs();
        egraph
            .parse_and_run_program(
                None,
                r#"
                (datatype Math (Num i64))
                (sort MathVec (Vec Math))
                (constructor Holder (MathVec) Math)
                (Holder (vec-of (Num 1) (Num 1)))

                (rule ((= h (Holder v))
                       (= (vec-get v 0) (vec-get v 1)))
                      ((Num 99))
                      :name "elements-agree")

                (run 1)
                (prove (= (Num 99) (Num 99)))
                "#,
            )
            .unwrap();
    }

    // The same, with each read bound to a variable first: the variables are
    // aliased to the reads, so the anchor is found through the alias.
    #[test]
    fn proof_mode_equates_two_container_elements_bound_to_variables() {
        let mut egraph = EGraph::new_with_proofs();
        egraph
            .parse_and_run_program(
                None,
                r#"
                (datatype Math (Num i64))
                (sort MathVec (Vec Math))
                (constructor Holder (MathVec) Math)
                (Holder (vec-of (Num 1) (Num 1)))

                (rule ((= h (Holder v))
                       (= e (vec-get v 0))
                       (= f (vec-get v 1))
                       (= e f))
                      ((Num 99))
                      :name "element-variables-agree")

                (run 1)
                (prove (= (Num 99) (Num 99)))
                "#,
            )
            .unwrap();
    }

    // The same read against a term the query builds is not a side condition, so
    // the fact keeps a real premise rather than an `Eval` marker.
    #[test]
    fn proof_mode_proves_a_built_term_against_a_container_element_read() {
        let mut egraph = EGraph::new_with_proofs();
        egraph
            .parse_and_run_program(
                None,
                r#"
                (datatype Math (Num i64) (Add Math Math))
                (sort MathVec (Vec Math))
                (constructor Holder (MathVec) Math)
                (relation Seen (Math))
                (let $held (Holder (vec-of (Add (Num 1) (Num 2)) (Num 3))))

                (rule ((= h (Holder v))
                       (= (Add p q) (vec-get v 0)))
                      ((Seen h))
                      :name "sum-in-slot-zero")

                (run 1)
                (prove (Seen $held))
                "#,
            )
            .unwrap();
    }

    // A container constructed in the query is a side condition with no carryable
    // proof (just an `Eval` marker), so it can't be used in an action. Proof mode
    // rejects such a rule rather than producing an unsound proof.
    #[test]
    fn proof_support_rejects_query_constructed_container_used_in_action() {
        let mut egraph = EGraph::new_with_proofs();
        let err = egraph
            .parse_and_run_program(
                None,
                r#"
                (datatype E (Mk))
                (sort EqContainer (Vec E))
                (relation SeedElem (E))
                (relation Out (EqContainer))

                (rule ((SeedElem e)
                       (= xs (vec-of e)))
                      ((Out xs))
                      :name "new-container-in-action")
                "#,
            )
            .unwrap_err();
        assert!(
            matches!(
                err,
                Error::UnsupportedProofCommand {
                    reason: ProofEncodingUnsupportedReason::ContainerCreatedInQueryUsedInAction,
                    ..
                }
            ),
            "expected ContainerCreatedInQueryUsedInAction, got {err:?}"
        );
    }

    /// Run `program` under proofs and return the reason it was rejected.
    fn proof_rejection_reason(program: &str) -> ProofEncodingUnsupportedReason {
        let err = EGraph::new_with_proofs()
            .parse_and_run_program(None, program)
            .unwrap_err();
        match err {
            Error::UnsupportedProofCommand { reason, .. } => reason,
            other => panic!("expected UnsupportedProofCommand, got {other:?}"),
        }
    }

    /// The rules below all read an eq-sort value out of a container the query
    /// itself built. Nothing anchors such a container — no view row mentions it —
    /// so the encoding has no proof to project the value out of.
    fn assert_query_built_container_rejected(program: &str) {
        let reason = proof_rejection_reason(program);
        assert!(
            matches!(
                reason,
                ProofEncodingUnsupportedReason::ContainerCreatedInQueryProvedAbout
            ),
            "expected ContainerCreatedInQueryProvedAbout, got {reason:?}"
        );
    }

    // The premise of the fact binding the element *is* its reflexive anchor, so
    // the rule is rejected whether or not the actions read the element.
    #[test]
    fn proof_support_rejects_element_read_from_query_built_container() {
        for head in ["((Seen e))", "((Seen a))"] {
            assert_query_built_container_rejected(&format!(
                r#"
                (datatype Math (Num i64))
                (sort MathVec (Vec Math))
                (relation HasElem (Math))
                (relation Seen (Math))

                (rule ((HasElem a) (HasElem b)
                       (= xs (vec-of a b))
                       (= e (vec-get xs 1)))
                      {head}
                      :name "read-out-of-a-built-vec")
                "#
            ));
        }
    }

    // The same read, in a body position whose premise drops its anchor: a view
    // atom's argument, and the right-hand side of a term the query builds. Each
    // rule encodes, and the proof of what it concludes checks.
    #[test]
    fn proof_mode_reads_a_query_built_container_element_whose_anchor_goes_unread() {
        for body in [
            "(HasElem (vec-get xs 1))",
            "(= (Num n) (vec-get xs 1))",
            // The element is also matched by a view atom, which anchors it.
            "(= e (vec-get xs 1)) (HasElem e)",
            // The element is aliased to a variable a view atom anchors.
            "(= e (vec-get xs 1)) (HasElem z) (= e z)",
        ] {
            EGraph::new_with_proofs()
                .parse_and_run_program(
                    None,
                    &format!(
                        r#"
                        (datatype Math (Num i64))
                        (sort MathVec (Vec Math))
                        (relation HasElem (Math))
                        (relation Seen (Math))
                        (HasElem (Num 1))

                        (rule ((HasElem a) (HasElem b) (= xs (vec-of a b)) {body})
                              ((Seen a))
                              :name "read-out-of-a-built-vec")

                        (run 1)
                        (prove (Seen (Num 1)))
                        "#
                    ),
                )
                .unwrap_or_else(|err| panic!("body `{body}` should encode, got {err:?}"));
        }
    }

    #[test]
    fn proof_support_rejects_element_reads_equated_from_query_built_container() {
        assert_query_built_container_rejected(
            r#"
            (datatype Math (Num i64))
            (sort MathVec (Vec Math))
            (constructor Holder (MathVec) Math)

            (rule ((= h (Holder v))
                   (= ys (vec-of (vec-get v 0) (vec-get v 0)))
                   (= (vec-get ys 0) (vec-get ys 1)))
                  ((Num 99))
                  :name "built-vec-elements-agree")
            "#,
        );
    }

    #[test]
    fn proof_support_rejects_element_variables_from_query_built_container() {
        assert_query_built_container_rejected(
            r#"
            (datatype Math (Num i64))
            (sort MathVec (Vec Math))
            (constructor Holder (MathVec) Math)

            (rule ((= h (Holder v))
                   (= ys (vec-of (vec-get v 0) (vec-get v 0)))
                   (= e (vec-get ys 0))
                   (= f (vec-get ys 1))
                   (= e f))
                  ((Num 99))
                  :name "built-vec-element-variables-agree")
            "#,
        );
    }

    #[test]
    fn proof_support_rejects_two_query_built_containers_equated() {
        assert_query_built_container_rejected(
            r#"
            (datatype Math (Num i64))
            (sort MathVec (Vec Math))
            (constructor Holder (MathVec) Math)

            (rule ((= h (Holder v))
                   (= ys (vec-of (vec-get v 0)))
                   (= zs (vec-of (vec-get v 0)))
                   (= ys zs))
                  ((Num 99))
                  :name "built-vecs-agree")
            "#,
        );
    }

    // A container the query built is still free to produce a base-sorted value,
    // which needs no proof about the container.
    #[test]
    fn proof_mode_reads_a_base_value_out_of_a_query_built_container() {
        let mut egraph = EGraph::new_with_proofs();
        egraph
            .parse_and_run_program(
                None,
                r#"
                (datatype Math (Num i64))
                (sort MathVec (Vec Math))
                (relation HasElem (Math))
                (relation Len (i64))
                (HasElem (Num 1))

                (rule ((HasElem a) (= xs (vec-of a a)) (= n (vec-length xs)))
                      ((Len n))
                      :name "length-of-a-built-vec")

                (run 1)
                (prove (Len 2))
                "#,
            )
            .unwrap();
    }

    /// A `subsume` may arrive in a batch long after the datatype's, so the
    /// scaffolding cannot be emitted by a pass over the whole program.
    #[test]
    fn subsume_declared_in_a_later_batch() {
        let mut egraph = EGraph::new_with_term_encoding();
        egraph
            .parse_and_run_program(None, "(datatype Math (Num i64) (Add Math Math))")
            .unwrap();
        egraph
            .parse_and_run_program(None, "(Add (Num 1) (Num 2))")
            .unwrap();
        egraph
            .parse_and_run_program(None, "(subsume (Add (Num 1) (Num 2)))")
            .unwrap();
        // A subsumed row is excluded from matching but still present.
        egraph
            .parse_and_run_program(
                None,
                r#"
                (rule ((= x (Add a b))) ((panic "a subsumed row matched")))
                (run 1)
                (check (= (Add (Num 1) (Num 2)) (Add (Num 1) (Num 2))))
                "#,
            )
            .unwrap();
    }

    /// `push` clones the whole [`EGraph`], so the memo saying a function's
    /// subsumption scaffolding is declared rolls back with the declaration it
    /// tracks: subsuming the same function again after the `pop` re-declares it.
    #[test]
    fn subsume_scaffolding_survives_push_pop() {
        let mut egraph = EGraph::new_with_term_encoding();
        egraph
            .parse_and_run_program(
                None,
                r#"
                (datatype Math (Num i64) (Add Math Math))
                (Add (Num 1) (Num 2))
                (push)
                (subsume (Add (Num 1) (Num 2)))
                (pop)
                (subsume (Add (Num 1) (Num 2)))
                "#,
            )
            .unwrap();
        egraph
            .parse_and_run_program(
                None,
                r#"
                (rule ((= x (Add a b))) ((panic "a subsumed row matched")))
                (run 1)
                "#,
            )
            .unwrap();
    }

    /// The same, for a `delete` — which needs no scaffolding at all.
    #[test]
    fn delete_across_push_pop_and_later_batches() {
        let mut egraph = EGraph::new_with_term_encoding();
        egraph
            .parse_and_run_program(None, "(datatype Math (Num i64) (Add Math Math))")
            .unwrap();
        egraph
            .parse_and_run_program(
                None,
                r#"
                (Add (Num 1) (Num 2))
                (push)
                (delete (Add (Num 1) (Num 2)))
                (pop)
                "#,
            )
            .unwrap();
        // The pop restored the row, so the later delete has something to remove.
        egraph
            .parse_and_run_program(
                None,
                r#"
                (check (= (Add (Num 1) (Num 2)) (Add (Num 1) (Num 2))))
                (delete (Add (Num 1) (Num 2)))
                (fail (check (= (Add (Num 1) (Num 2)) (Add (Num 1) (Num 2)))))
                "#,
            )
            .unwrap();
    }

    /// The encoded `delete` keeps the uninstrumented meaning: execution stages
    /// removals and applies them ahead of the insertions committed in the same
    /// batch, so a row another rule inserts in that batch survives the delete.
    #[test]
    fn delete_loses_to_a_same_batch_insert() {
        for mut egraph in [EGraph::default(), EGraph::new_with_term_encoding()] {
            let outputs = egraph
                .parse_and_run_program(
                    None,
                    r#"
                    (function F (i64) i64 :no-merge)
                    (relation Go ())
                    (Go)
                    (rule ((Go)) ((set (F 2) 20)) :name "inserter")
                    (rule ((Go)) ((delete (F 2))) :name "deleter")
                    (run 1)
                    (print-size F)
                    "#,
                )
                .unwrap();
            let sizes: Vec<usize> = outputs
                .iter()
                .filter_map(|output| match output {
                    CommandOutput::PrintFunctionSize(size) => Some(*size),
                    _ => None,
                })
                .collect();
            assert_eq!(sizes, vec![1]);
        }
    }

    #[test]
    fn doc_example_add_function2() {
        let commands = term_encode(
            r#"
            (function add (i64 i64) i64 :merge old)
            (check (= (add 0 0) 0))
            "#,
        );

        let snapshot = sanitize_internal_names(&commands)
            .iter()
            .map(|cmd| cmd.to_string())
            .collect::<Vec<_>>()
            .join("\n");

        insta::assert_snapshot!("doc_example_add_function2", snapshot);
    }

    #[test]
    fn doc_example_add_function1() {
        let commands = term_encode(
            r#"
(sort Math)
(constructor Add (i64 i64) Math)
(Add 1 2)
(rule ((Add a b))
      ((union (Add a b) (Add b a)))
     :name "commutativity")
(check (= (Add 1 2) (Add 2 1)))
            "#,
        );

        let snapshot = sanitize_internal_names(&commands)
            .iter()
            .map(|cmd| cmd.to_string())
            .collect::<Vec<_>>()
            .join("\n");

        insta::assert_snapshot!("doc_example_add_function1", snapshot);
    }

    /// `doc_example_add_function1` with the same shape over eq-sort children, so
    /// the snapshot shows what a view's child columns cost: one declared index
    /// and one rebuild rule per eq-sort column, rather than only the output's.
    #[test]
    fn doc_example_add_eqsort_children() {
        let commands = term_encode(
            r#"
(sort Math)
(constructor Num (i64) Math)
(constructor Add (Math Math) Math)
(Add (Num 1) (Num 2))
(rule ((Add a b))
      ((union (Add a b) (Add b a)))
     :name "commutativity")
(check (= (Add (Num 1) (Num 2)) (Add (Num 2) (Num 1))))
            "#,
        );

        let snapshot = sanitize_internal_names(&commands)
            .iter()
            .map(|cmd| cmd.to_string())
            .collect::<Vec<_>>()
            .join("\n");

        insta::assert_snapshot!("doc_example_add_eqsort_children", snapshot);
    }

    // A `fail`-wrapped action can leave a term behind when it errors part way,
    // and a failed command is not one proof checking reads, so there is no
    // global action for that term's fiat to name. Rejected up front rather than
    // left to name whichever action comes next.
    /// Proof lifting projects an element out of exactly one container, so a
    /// primitive that could have read it out of either of two is rejected. No
    /// builtin takes two containers of its own output sort, so this registers one.
    #[test]
    fn proof_mode_rejects_an_element_read_from_several_containers() {
        use crate::constraint::{SimpleTypeConstraint, TypeConstraint};
        use crate::{
            ArcSort, Primitive, PrimitiveValidator, PurePrim, PureState, Span, TermDag, TermId,
            Value,
        };

        #[derive(Clone)]
        struct EitherGet {
            vn: ArcSort,
            n: ArcSort,
        }
        impl Primitive for EitherGet {
            fn name(&self) -> &str {
                "either-get"
            }
            fn get_type_constraints(&self, span: &Span) -> Box<dyn TypeConstraint> {
                SimpleTypeConstraint::new(
                    self.name(),
                    vec![self.vn.clone(), self.vn.clone(), self.n.clone()],
                    span.clone(),
                )
                .into_box()
            }
        }
        impl PurePrim for EitherGet {
            fn apply<'a, 'db>(&self, _state: PureState<'a, 'db>, _args: &[Value]) -> Option<Value> {
                None
            }
        }

        let mut egraph = EGraph::new_with_proofs();
        egraph
            .parse_and_run_program(
                None,
                "(datatype N (Z) (S N)) (sort VN (Vec N)) (relation holds (VN))",
            )
            .unwrap();
        let vn = egraph.get_sort_by_name("VN").unwrap().clone();
        let n = egraph.get_sort_by_name("N").unwrap().clone();
        // Present only so the rule reaches the several-containers check.
        let validator: PrimitiveValidator =
            std::sync::Arc::new(|_: &mut TermDag, _: &[TermId]| None);
        egraph.add_pure_primitive(EitherGet { vn, n }, Some(validator));

        let err = egraph
            .parse_and_run_program(
                None,
                r#"
                (relation seen (N))
                (rule ((holds v1) (holds v2) (= x (either-get v1 v2)))
                      ((seen x)))
                "#,
            )
            .unwrap_err();
        assert!(
            matches!(
                err,
                Error::UnsupportedProofCommand {
                    reason: ProofEncodingUnsupportedReason::ElementFromSeveralContainers,
                    ..
                }
            ),
            "expected ElementFromSeveralContainers, got {err:?}"
        );
    }

    #[test]
    fn proof_mode_rolls_back_a_fail_action_that_partially_builds_terms() {
        EGraph::new_with_proofs()
            .parse_and_run_program(
                None,
                r#"
                (datatype N (Z) (S N))
                (sort VN (Vec N))
                (fail (vec-get (vec-of (Z)) 5) (panic "stop"))
                (fail (check (Z)))
                "#,
            )
            .unwrap();
    }

    // Only when the action builds one: a `fail` over a base-sorted computation
    // leaves nothing behind to justify.
    #[test]
    fn proof_mode_allows_a_fail_wrapping_an_action_that_builds_no_term() {
        EGraph::new_with_proofs()
            .parse_and_run_program(
                None,
                r#"
                (datatype N (Z))
                (fail (log 0.0))
                (Z)
                (check (Z))
                "#,
            )
            .unwrap();
    }
}
