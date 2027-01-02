# Hemicompact spaces and first countability

Let $X$ be a topological space, which may be empty. No separation axiom is assumed, and compact subsets need not be closed. The space $X$ is *hemicompact* if there are compact subsets $K_1, K_2, \dots$ of $X$ such that every compact subset of $X$ is contained in one of them. It is *σ-compact* if it is the union of countably many compact subsets. It is *first countable* if every point $x$ has a countable set of neighbourhoods such that every neighbourhood of $x$ contains one of them.

Let $X$ be first countable. Then $X$ is hemicompact if and only if $X$ is σ-compact and every point of $X$ has a compact neighbourhood.

## Expansion

Suppose that $X$ is σ-compact and that every point has a compact neighbourhood. Then $X$ is the union of compact sets $K_0, K_1, \dots$ such that each $K_j$ is contained in the interior of $K_{j+1}$. These interiors cover every compact subset of $X$, and as they increase, one of them contains it. Conversely, let $X$ be hemicompact. Points are compact, so $X$ is σ-compact. Replacing $K_n$ by $K_1 \cup \dots \cup K_n$, one can assume that the sets $K_n$ increase. Let $x$ be a point with the neighbourhoods $U_1 \supseteq U_2 \supseteq \dots$, such that every neighbourhood of $x$ contains one of them. If no $K_n$ were a neighbourhood of $x$, there would be points $x_n \in U_n \setminus K_n$ for all $n$. The sequence of these points converges to $x$, so $x$ and the points $x_n$ form a compact set. It would be contained in some $K_m$, but $x_m$ is not in $K_m$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the article of Arens for hemicompact spaces and for first countable spaces among them, compare the statement and the separation that is assumed with it and give the place.

## Depends on

- [Topological space](../../../topological-spaces/topological-space.md)
- [Compact subset](../../compact-subsets/compact-subset.md)
- [A countable union of compact sets](../../sigma-compact-subsets/a-countable-union-of-compact-sets.md)

## Proof depends on

- [A choice of compact exhaustion](../../../../MeasureTheory/differentiation-of-measures/differentiation-of-measures/lebesgue-points-of-sobolev-functions/compact-exhaustion.md)
- [Compactness by finite subcovers](../../compact-subsets/finite-subcover.md)

## Sources

- R. Arens, *A topology for spaces of transformations*, Annals of Mathematics 47 (1946), 480–495 (not read; unverified).
