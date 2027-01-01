# A partial F matrix for three leaves without completion

There is no [fully heterochronous ranked tree shape](f-matrix-bijection-for-fully-heterochronous-ranked-tree-shapes.md) with $3$ leaves whose F matrix $F$, a $4\times 4$ matrix with rows and columns numbered from $0$, has the entries

- $F_{0,0}=2$;
- $F_{1,0}=1$ and $F_{1,1}=3$;
- $F_{2,0}=0$, $F_{2,1}=2$ and $F_{2,2}=2$;
- $F_{3,0}=0$ and $F_{3,1}=2$.

These entries satisfy the constraints on fully heterochronous F matrices as far as they go, so without condition 3 of [filling fully heterochronous F matrices entry by entry](filling-fully-heterochronous-f-matrices-entry-by-entry.md) a partial filling need not have a completion. This is not part of the formal statement.

See [filling fully heterochronous F matrices entry by entry](filling-fully-heterochronous-f-matrices-entry-by-entry.md) for a condition that these entries violate: $F_{2,1}=F_{2,2}$, but $F_{3,1}\ne F_{2,2}-1$.

## Proof sketch

The [constraints on fully heterochronous F matrices](f-matrix-bijection-for-fully-heterochronous-ranked-tree-shapes.md) force $F_{3,3}=1$ and $F_{3,2}=F_{2,2}-1=1$. The last row must be nondecreasing, so $F_{3,1}\le F_{3,2}=1$, but $F_{3,1}=2$.

## Sources

- C. Jennings-Shaffer, Z. Chen, J. A. Palacios and F. A. Matsen IV, "Generalizing matrix representations to fully heterochronous ranked tree shapes", *Bulletin of Mathematical Biology* 88(5) (2026), 85, Proposition 1, <https://doi.org/10.1007/s11538-026-01632-4> (preprint arXiv:2510.27030).
