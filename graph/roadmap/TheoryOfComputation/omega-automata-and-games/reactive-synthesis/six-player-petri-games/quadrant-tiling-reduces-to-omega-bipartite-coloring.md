# Quadrant tiling reduces to the ω bipartite coloring problem

For a [quadrant tiling instance](../../../undecidable-problems/wang-tiles/quadrant-tiling/quadrant-tiling-problem.md) $P=(T,H,V)$ let $R(P)$ be the [$\omega$ bipartite coloring problem](omega-bipartite-coloring-problem.md) instance with colors $C=T$ and coloring constraint

$$
C_i=T,\qquad DP=\emptyset,\qquad HP=(T\times T)\setminus H,\qquad VP=(T\times T)\setminus V .
$$

1. A map $\tau\colon\mathbb N\times\mathbb N\to T$ solves $P$ if and only if the coloring $f(x,y)=\tau(x-1,y-1)$, for positive integers $x,y$, satisfies the constraint of $R(P)$; and every coloring satisfying it arises in this way from a unique solution. So $P$ has a solution exactly when $R(P)$ has a satisfying coloring.
2. On codes, with a quadrant instance with $k$ types coded by $k$ and two Boolean $k\times k$ tables as on the page on [plane and quadrant tilings](../../../undecidable-problems/wang-tiles/quadrant-tiling/plane-and-quadrant-tilings.md), and a coloring instance with $k$ colors coded by $k$, a Boolean list of length $k$ for $C_i$ and three Boolean $k\times k$ tables, true for the forbidden pairs, for $DP$, $HP$ and $VP$, with malformed codes counted as no-instances: the map sending the code of $(k,H,V)$ to the code of $(k,\text{all true},\text{all false},\neg H,\neg V)$, and every malformed code to the code of the instance with no colors, is primitive recursive, and it is a [mapping reduction](../../../computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md) from quadrant tiling to the $\omega$ bipartite coloring problem.

## Depends on

- [The quadrant tiling problem](../../../undecidable-problems/wang-tiles/quadrant-tiling/quadrant-tiling-problem.md)
- [The ω bipartite coloring problem](omega-bipartite-coloring-problem.md)

## Proof depends on

- [The quadrant tiling problem](../../../undecidable-problems/wang-tiles/quadrant-tiling/quadrant-tiling-problem.md): a solution is a map on $\mathbb N\times\mathbb N$ with $(\tau(i,j),\tau(i+1,j))\in H$ and $(\tau(i,j),\tau(i,j+1))\in V$, with no origin condition.
- [The ω bipartite coloring problem](omega-bipartite-coloring-problem.md): colorings are maps on pairs of positive integers, the sets $DP$, $HP$ and $VP$ are forbidden pairs, and $C_i$ constrains only the color at $(1,1)$.
- The shift $(x,y)\mapsto(x-1,y-1)$ is a bijection from pairs of positive integers onto $\mathbb N\times\mathbb N$ that maps horizontal and vertical neighbours to horizontal and vertical neighbours (plain text).
- On codes: a code is decoded to an optional tuple of $k$ and its Boolean lists and tables, and results are encoded back (Mathlib, `Primrec.decode`, `Primrec.encode`, `Primrec.option_bind`, `Primrec.option_getD`); well-formedness checks that each table has $k$ rows, each of length $k$, and that the list for $C_i$ has length $k$ (Mathlib, `Primrec.list_all`, `Primrec.list_length`, `Primrec.eq`, `Primrec.ite`); after decoding, the constant list and tables are built by mapping over ranges and the tables $\neg H$, $\neg V$ by mapping Boolean negation over the rows (Mathlib, `Primrec.list_map`, `Primrec.list_range`, `Primrec.not`). The instance with no colors has no coloring, as the set of pairs of positive integers is nonempty (plain text).
- The code map is primitive recursive, hence computable (Mathlib, `Primrec.to_comp`), and [a computable function is computed by a finite multi-stack machine](../../../equivalence-of-models/equivalence-of-turing-machines-and-recursive-fun/computable-iff-nonempty-tm2-computable.md), which is the form of a mapping reduction on the page on mapping reductions.

## Expansion

- Formalize the reduction.

## Sources

- The result is derived here.
