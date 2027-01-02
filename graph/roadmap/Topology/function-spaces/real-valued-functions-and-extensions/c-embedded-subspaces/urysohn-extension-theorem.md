# Urysohn's extension theorem for $C^\ast$-embedded subspaces

Let $X$ be a topological space; no separation axiom is assumed. Two subsets $A$ and $B$ of $X$, which may be empty, are *completely separated* in $X$ if there is a continuous function $h : X \to [0, 1]$ with $h(x) = 0$ for all $x \in A$ and $h(x) = 1$ for all $x \in B$. A subspace $S$ of $X$ is *$C^\ast$-embedded* in $X$ if every bounded continuous function $S \to \mathbb{R}$ is the restriction of a bounded continuous function $X \to \mathbb{R}$.

Let $S$ be a subspace of $X$. Then $S$ is $C^\ast$-embedded in $X$ if and only if any two subsets of $S$ that are completely separated in $S$ are completely separated in $X$.

## Expansion

Let $S$ be $C^\ast$-embedded. A continuous function $S \to [0, 1]$ that is $0$ on one subset of $S$ and $1$ on another extends to $X$, and the extension can be cut off at $0$ and $1$. For the converse, let $f : S \to \mathbb{R}$ be continuous with $|f| \le c$, where $c > 0$. The subsets of $S$ where $f \le -c/3$ and where $f \ge c/3$ are completely separated in $S$, and so in $X$. Hence there is a continuous function $g : X \to [-c/3, c/3]$ that is $-c/3$ on the first and $c/3$ on the second, and $|f - g| \le 2c/3$ on $S$. The same step for $f - g$ and $2c/3$ in place of $f$ and $c$, and so on, gives a uniformly convergent series of continuous functions on $X$ whose sum is $f$ on $S$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the book of Gillman and Jerison for Urysohn's extension theorem, compare the statement and its definitions with it and give the place.

## Depends on

- [Topological space](../../../topological-spaces/topological-space.md)
- [Continuous map between topological spaces](../../../topological-spaces/continuous-map.md)
- [Subspace topology](../../../topological-spaces/lattice-of-topologies-and-induced-topologies/subspace-topology.md)

## Proof depends on

None.

## Related topics

- [Tietze extension theorem for functions into a closed interval](../../../general-topology/tietze-extension.md)

## Sources

- L. Gillman and M. Jerison, *Rings of Continuous Functions*, Van Nostrand, 1960 (not read; unverified).
