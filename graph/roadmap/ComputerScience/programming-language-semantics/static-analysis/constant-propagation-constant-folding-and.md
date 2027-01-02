# Constant propagation, constant folding and definite initialization

Constant propagation is the monotone framework over the flat lattice $\mathbb{Z}_\top^\bot$ for each variable, with transfer functions that evaluate assignments abstractly; its solution is sound: at every program point, a variable mapped to a constant $c$ has the value $c$ in every execution reaching that point. Replacing expressions whose operands are known constants by their values preserves the behavior of the program. Definite-initialization analysis, the forward must-analysis of assigned variables, is sound: under a semantics in which reading an uninitialized variable is an error, programs accepted by the analysis never read an uninitialized variable.

## Depends on

- [Small steps of IMP with uninitialized variables](classical-dataflow-analyses/definite-initialization/initialization-sensitive-imp-steps.md)
- [Definite initialization of IMP commands](classical-dataflow-analyses/definite-initialization/definite-initialization-judgment.md)

## Proof depends on

- [Soundness of definite initialization for IMP](classical-dataflow-analyses/definite-initialization/definite-initialization-soundness.md)
- [Monotone frameworks and the work-list algorithm](monotone-frameworks-and-the-worklist-algorithm.md)
- [Simulation diagrams for compiler correctness](../compilers-parsing-translation-and-code-generation/compiler-correctness/simulation-diagrams-for-compiler-correctness.md)
- [Constant folding preserves terminating IMP executions when the table agrees with the initial state](../compilers-parsing-translation-and-code-generation/constant-folding-for-imp/fold-equiv.md), for folding in IMP
- [The outgoing constant table of IMP constant folding approximates the final state](../compilers-parsing-translation-and-code-generation/constant-folding-for-imp/outgoing-table-approximates-the-final-state.md), for the soundness of the propagated constants in IMP

## Expansion

For IMP with its big-step semantics, a structured constant propagation and folding pass, its preservation of terminating executions and the soundness of its outgoing constant tables have pages, listed above. It remains to:

- specify the concrete states, expression semantics and abstract transfers for integer constant propagation as a monotone framework on the flat lattice at the program points of a control-flow graph, and state the soundness of its solution at each program point;
- specify which further behaviours (for example non-terminating executions) the folding transformation preserves.

## Sources

- A. Møller and M. I. Schwartzbach, *Static Program Analysis*, lecture notes, Aarhus University, 2022, <https://cs.au.dk/~amoeller/spa/>
- F. Nielson, H. R. Nielson and C. Hankin, *Principles of Program Analysis*, Springer, 1999
