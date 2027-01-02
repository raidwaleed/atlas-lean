# Helly, Radon and Carathéodory numbers of a convexity structure

Let $X$ be a nonempty set with a [convexity structure](convexity-structures-and-hull-operators.md), and let $\operatorname{co}(S)$ be the hull of a set $S \subseteq X$.

- The *Helly number* of $X$ is the least integer $h \ge 1$ with the following property: whenever $C_1, \dots, C_m$ are finitely many convex sets, $m \ge 1$, and for every nonempty set $J \subseteq \{1, \dots, m\}$ with at most $h$ elements the sets $C_j$ with $j \in J$ have a common point, then $C_1, \dots, C_m$ have a common point.
- The *Radon number* of $X$ is the least integer $r \ge 1$ with the following property: every finite set $F \subseteq X$ with at least $r$ elements is the union of two disjoint sets $F_1$ and $F_2$ such that $\operatorname{co}(F_1) \cap \operatorname{co}(F_2) \ne \emptyset$.
- The *Carathéodory number* of $X$ is the least integer $c \ge 1$ with the following property: for every $S \subseteq X$, the hull $\operatorname{co}(S)$ is the union of the hulls $\operatorname{co}(F)$ of the subsets $F$ of $S$ with at most $c$ elements. So, for an integer $k \ge 1$, the Carathéodory number is at most $k$ if and only if every hull $\operatorname{co}(S)$ is the union of the hulls of the subsets of $S$ with at most $k$ elements.

If there is no such integer, the number is $\infty$.

## Expansion

- Source-check: look in the article of Kay and Womble for the definitions of the three numbers, compare the conventions, in particular that for the Radon number and the empty set, with them and give the place.

## Depends on

- [Convexity structures and their hull operators](convexity-structures-and-hull-operators.md)

## Proof depends on

None.

## Related topics

- [A partition with intersecting convex hulls](../../../Analysis/convex-analysis-and-variations/convex-sets-hulls-and-combinations/radon-s-and-helly-s-theorems/a-partition-with-intersecting-convex-hulls.md)
- [Carathéodory's convexity theorem](../../../Analysis/convex-analysis-and-variations/convex-sets-hulls-and-combinations/caratheodory-convexity-theorem.md)

## Sources

- D. C. Kay and E. W. Womble, "Axiomatic convexity theory and relationships between the Carathéodory, Helly, and Radon numbers", *Pacific Journal of Mathematics* 38 (1971), 471–485 (not read; unverified).
- M. L. J. van de Vel, *Theory of Convex Structures*, North-Holland Mathematical Library 50, North-Holland, 1993 (not read; unverified).
