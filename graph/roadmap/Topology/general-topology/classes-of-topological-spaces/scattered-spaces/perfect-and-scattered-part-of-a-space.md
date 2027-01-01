# The perfect and the scattered part of a space

Let $X$ be a topological space, which may be empty; no separation axiom is assumed. A point $a$ of a subset $A \subseteq X$ is *isolated in* $A$ if there is an open set $U$ of $X$ with $U \cap A = \{a\}$. A subset $P$ of $X$ is *perfect* if it is closed in $X$ and no point of $P$ is isolated in $P$; the empty set is perfect. A subset $S$ of $X$ is *scattered* if every nonempty subset $A$ of $S$ has a point that is isolated in $A$; the empty set is scattered.

Then there is exactly one pair of disjoint subsets $P$ and $S$ of $X$ with $P \cup S = X$ such that $P$ is perfect and $S$ is scattered. The set $S$ is open in $X$.

## Expansion

Let $P$ be the union of all subsets $A$ of $X$ such that no point of $A$ is isolated in $A$. No point of $P$ is isolated in $P$, and the same holds for the closure of $P$, so $P$ is closed. If a nonempty subset of $X \setminus P$ had no isolated point, it would be contained in $P$. So $X \setminus P$ is scattered. Let $P'$ and $S'$ be another pair as in the statement. Then $P' \subseteq P$. The set $P \setminus P'$ is open in $P$, so none of its points is isolated in it. It is a subset of the scattered set $S'$, so it is empty. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the book of Kuratowski for the decomposition of a space into a perfect and a scattered set, compare the statement and the separation that is assumed with it and give the place.

## Depends on

- [Topological space](../../../topological-spaces/topological-space.md)
- [Perfect sets](../../../descriptive-set-theory/perfect-sets-and-the-perfect-set-theorem/perfect-sets.md)
- [Is Scattered](../../../../GroupTheory/profinite-and-topological-groups/kourovka9-problem47/is-scattered.md)

## Proof depends on

- [Closure of a subset](../../../topological-spaces/open-and-closed-sets/closure-of-subset.md)

## Related topics

- [The perfect kernel of a closed set is perfect](../../../descriptive-set-theory/cantor-bendixson-derivatives-and-perfect-kernels/the-perfect-kernel-of-a-closed-set-is-perfect.md)

## Sources

- K. Kuratowski, *Topology*, Volume I, Academic Press and PWN, 1966 (not read; unverified).
