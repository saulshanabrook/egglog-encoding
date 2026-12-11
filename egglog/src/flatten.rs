//! Pattern flattening with an explicit correspondence to the source tree.
//!
//! Callers decide which arguments need bindings. In particular, slotted patterns
//! keep rigid names and constant children inline, while ordinary queries keep
//! primitive expressions in proof normal form. Atom order is source preorder;
//! query planners may reorder atoms without changing their identities or paths.

/// One application in a flattened pattern.
#[derive(Clone, Debug)]
pub struct PatternAtom<'a, T, B> {
    /// The original application, before replacing any children by bindings.
    pub source: &'a T,
    /// The variable naming this application's result.
    pub binding: B,
    /// Argument positions from the root of the original pattern.
    pub path: Vec<usize>,
    /// Arguments with selected nested applications replaced by variables.
    pub arguments: Vec<T>,
    /// Argument position and atom index for each replaced child.
    pub children: Vec<(usize, usize)>,
}

/// Flatten a pattern, retaining source paths and the edges needed to lift proofs.
///
/// `arguments` exposes an application's children. `bind` selects arguments to
/// flatten, and `fresh` returns both their binding and the variable expression
/// used in the parent. Names for siblings are allocated before descending into
/// their children. All returned atom indices are stable and in source preorder.
pub fn flatten_pattern<'a, T: Clone, B>(
    source: &'a T,
    root: B,
    arguments: &impl Fn(&T) -> &[T],
    bind: &impl Fn(&T, usize, &T) -> bool,
    fresh: &mut impl FnMut(&T) -> (B, T),
) -> Vec<PatternAtom<'a, T, B>> {
    fn visit<'a, T: Clone, B>(
        source: &'a T,
        binding: B,
        path: Vec<usize>,
        arguments: &impl Fn(&T) -> &[T],
        bind: &impl Fn(&T, usize, &T) -> bool,
        fresh: &mut impl FnMut(&T) -> (B, T),
        atoms: &mut Vec<PatternAtom<'a, T, B>>,
    ) -> usize {
        let mut args = Vec::new();
        let mut nested = Vec::new();
        for (index, arg) in arguments(source).iter().enumerate() {
            if bind(source, index, arg) {
                let (binding, variable) = fresh(arg);
                args.push(variable);
                nested.push((index, arg, binding));
            } else {
                args.push(arg.clone());
            }
        }
        let id = atoms.len();
        atoms.push(PatternAtom {
            source,
            binding,
            path,
            arguments: args,
            children: Vec::new(),
        });
        for (index, child, binding) in nested {
            let mut path = atoms[id].path.clone();
            path.push(index);
            let child = visit(child, binding, path, arguments, bind, fresh, atoms);
            atoms[id].children.push((index, child));
        }
        id
    }
    let mut atoms = Vec::new();
    visit(source, root, Vec::new(), arguments, bind, fresh, &mut atoms);
    atoms
}
