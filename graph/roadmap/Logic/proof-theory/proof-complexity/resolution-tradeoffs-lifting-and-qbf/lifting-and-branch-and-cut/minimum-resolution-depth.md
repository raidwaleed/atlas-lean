# Minimum resolution depth

Let $F$ be an unsatisfiable CNF formula. Consider the [tree-like resolution derivations](../../../../propositional-logic/resolution-size-and-width/resolution-tree.md) of the empty clause from $F$: finite trees whose leaves carry clauses of $F$, in which each other node carries either the resolvent of the clauses at its two children or, by weakening, a clause that contains every literal of the clause at its only child, and whose root carries the empty clause. The depth of such a tree is the number of edges on a longest branch.

The **minimum resolution depth** $\mathrm{depth}_{\mathrm{Res}}(F)$ is the least depth of such a tree. Such a tree exists for every unsatisfiable $F$.

See [Refutation Depth](../../resolution-separations-and-supercritical-tradeoffs/refutation-depth.md).

## Sources

- N. Fleming, M. Göös, R. Impagliazzo, T. Pitassi, R. Robere, L.-Y. Tan, A. Wigderson, "On the power and limitations of branch and cut", *CCC 2021*, LIPIcs 200, doi:10.4230/LIPIcs.CCC.2021.6, arXiv:2102.05019v2 (version read: Section 5.1).
