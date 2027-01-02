# $C$-embedded and $C^\ast$-embedded subspaces

Let $X$ be a topological space; no separation axiom is assumed.

- A subspace $S$ of $X$ is *$C$-embedded* in $X$ if every continuous function $S \to \mathbb{R}$ is the restriction of a continuous function $X \to \mathbb{R}$.
- A subspace $S$ of $X$ is *$C^\ast$-embedded* in $X$ if every bounded continuous function $S \to \mathbb{R}$ is the restriction of a bounded continuous function $X \to \mathbb{R}$.
- Two subsets $A$ and $B$ of $X$, which may be empty, are *completely separated* in $X$ if there is a continuous function $h : X \to [0, 1]$ with $h(x) = 0$ for all $x \in A$ and $h(x) = 1$ for all $x \in B$.
- A *zero-set* of $X$ is a set of the form $\{x \in X : h(x) = 0\}$ for a continuous function $h : X \to \mathbb{R}$.

Let $S$ be a $C^\ast$-embedded subspace of $X$. Then $S$ is $C$-embedded in $X$ if and only if $S$ is completely separated in $X$ from every zero-set of $X$ that is disjoint from $S$.

## Expansion

Let $S$ be $C$-embedded, and let $h$ be a continuous real function on $X$ whose zero-set is disjoint from $S$. The function $1/h$ on $S$ extends to a continuous function $g$ on $X$. The function $1 - \min(1, \max(0, gh))$ is $0$ on $S$ and $1$ on the zero-set of $h$. For the converse, let $f$ be a continuous real function on $S$. The function $\arctan f$ is bounded, so it extends to a continuous real function $g$ on $X$. The set where $|g| \ge \pi/2$ is a zero-set of $X$ that is disjoint from $S$, so there is a continuous function $k : X \to [0, 1]$ that is $0$ on this set and $1$ on $S$. The product $gk$ has its values in the open interval from $-\pi/2$ to $\pi/2$, and $\tan(gk)$ is a continuous function on $X$ that extends $f$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the book of Gillman and Jerison for the condition under which a $C^\ast$-embedded subspace is $C$-embedded, compare the statement and the definitions with it and give the place.

## Depends on

- [Topological space](../../../topological-spaces/topological-space.md)
- [Continuous map between topological spaces](../../../topological-spaces/continuous-map.md)
- [Subspace topology](../../../topological-spaces/lattice-of-topologies-and-induced-topologies/subspace-topology.md)

## Proof depends on

None.

## Sources

- L. Gillman and M. Jerison, *Rings of Continuous Functions*, Van Nostrand, 1960 (not read; unverified).
