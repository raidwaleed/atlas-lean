# Convergent sequences in extremally disconnected Hausdorff spaces

A topological space is *extremally disconnected* if the closure of each of its open subsets is open.

Let $X$ be an extremally disconnected Hausdorff space, and let $(x_n)_{n \in \mathbb{N}}$ be a sequence in $X$ that converges to a point $x \in X$: every open set that contains $x$ contains $x_n$ for all but finitely many $n$. Then $x_n = x$ for all but finitely many $n$.

## Expansion

Suppose that $x_n \ne x$ for infinitely many $n$. As $X$ is Hausdorff, one can choose step by step indices $n_1 < n_2 < \dots$ and pairwise disjoint open sets $U_1, U_2, \dots$ with $x_{n_k} \in U_k$; for this one keeps at each step an open set that contains $x$ and does not meet the sets chosen so far. Let $V$ be the union of the sets $U_k$ with $k$ even, and $W$ the union of those with $k$ odd. Then $V$ and $W$ are disjoint open sets, and $x$ lies in the closure of each of them. The closure of $V$ is open, and it does not meet the open set $W$, because $V$ does not. So it is an open set that contains $x$ and does not meet $W$, which is a contradiction. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the article of Gleason for convergent sequences in extremally disconnected spaces, compare the statement with it and give the place.

## Depends on

- [Topological space](../../../topological-spaces/topological-space.md): for the spaces of the statement
- [Hausdorff space](../../hausdorff-separation/hausdorff-space.md): for the separation that is assumed
- [Closure of a subset](../../../topological-spaces/open-and-closed-sets/closure-of-subset.md): for the definitions

## Proof depends on

- [A point lies in the closure of a subset of a topological space iff every open set containing the point meets the subset](../../../topological-spaces/closure-neighbourhood-characterization.md): for disjoint open sets and the closure of one of them

## Related topics

- [Stonean spaces](../../../categorical-topology/category-of-stonean-spaces/stonean-spaces.md)

## Sources

- A. M. Gleason, *Projective topological spaces*, Illinois Journal of Mathematics 2 (1958), 482–489 (not read; unverified).
