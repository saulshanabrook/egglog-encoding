use crate::EGraph;

const PROGRAM: &str = r#"
    (datatype N (Z) (S N))
    (sort VN (Vec N))
    (sort MN (Map N N))
    (sort PN (Pair N N))
    (relation HasV (VN))
    (relation HasM (MN))
    (relation HasP (PN))
    (relation Got (N))
    (rule ((HasV v) (= e (vec-get v 0))) ((Got e)) :name "read-vec")
    (rule ((HasM m) (= w (map-get m (Z)))) ((Got w)) :name "read-map")
    (rule ((HasP p) (= a (pair-first p))) ((Got a)) :name "read-pair")
    (HasV (vec-of (Z) (S (Z))))
    (HasM (map-insert (map-empty) (Z) (S (Z))))
    (HasP (pair (Z) (S (Z))))
    (run 2)
    (prove (Got (S (Z))))
"#;

#[test]
fn provenance_reconstructs_container_elements() {
    let mut egraph = EGraph::new_with_proofs().with_proof_testing();
    egraph.parse_and_run_program(None, PROGRAM).unwrap();
}
