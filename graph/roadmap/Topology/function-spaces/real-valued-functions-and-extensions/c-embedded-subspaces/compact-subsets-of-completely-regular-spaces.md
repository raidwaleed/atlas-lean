# Extension of functions from compact subsets of completely regular spaces

A topological space $X$ is *completely regular* if for every open set $U \subseteq X$ and every point $x \in U$ there is a continuous function $h : X \to [0, 1]$ with $h(x) = 0$ and $h(y) = 1$ for all $y \in X \setminus U$; points need not be closed, and $X$ need not be Hausdorff.

Let $X$ be a completely regular space, and let $K$ be a compact subset of $X$, which may be empty and need not be closed in $X$. Then $K$ is $C$-embedded in $X$: every continuous function $K \to \mathbb{R}$, for the subspace topology of $K$, is the restriction of a continuous function $X \to \mathbb{R}$.

## Expansion

A continuous real function on $K$ is bounded, so by Urysohn's extension theorem it is enough that two subsets of $K$ that are completely separated in $K$ are completely separated in $X$. Let $A$ and $B$ be the closures in $K$ of two such subsets. They are disjoint and compact. No point of $A$ lies in the closure of $B$ in $X$, because $B$ is closed in $K$. So for every $a \in A$ there is a continuous function $X \to [0, 1]$ that is $0$ at $a$ and $1$ on $B$. Finitely many of the open sets on which one of these functions is less than $1/2$ cover $A$. Let $h$ be the minimum of the constant $1$ and the finitely many corresponding functions. Then $h$ is less than $1/2$ on $A$ and $1$ on $B$, and the maximum of $0$ and $2h - 1$ separates $A$ and $B$ completely in $X$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the book of Gillman and Jerison for compact subsets of completely regular spaces, compare the statement and the separation that is assumed with it and give the place.

## Depends on

- [Compact space](../../../topological-spaces/compact-space.md)
- [Continuous map between topological spaces](../../../topological-spaces/continuous-map.md)
- [Subspace topology](../../../topological-spaces/lattice-of-topologies-and-induced-topologies/subspace-topology.md)
- [$C$-embedded and $C^\ast$-embedded subspaces](c-embedded-and-c-star-embedded-subspaces.md)

## Proof depends on

- [Urysohn's extension theorem for $C^\ast$-embedded subspaces](urysohn-extension-theorem.md)
- [A closed subset of a compact space is compact](../../../compactness/closed-subset-compact.md)
- [The continuous image of a compact space is compact](../../../compactness/compact-image.md)

## Sources

- L. Gillman and M. Jerison, *Rings of Continuous Functions*, Van Nostrand, 1960 (not read; unverified).
