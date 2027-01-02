# Levi's inequality between the Helly number and the Radon number

Let $X$ be a nonempty set with a [convexity structure](convexity-structures-and-hull-operators.md), and let $h$ and $r$ be its [Helly number and Radon number](helly-radon-and-caratheodory-numbers.md), where $r$ is the least number such that every finite set with at least $r$ points is the union of two disjoint sets whose hulls have a common point. If $r$ is finite, then $h$ is finite, and

$$h \le r - 1.$$

## Expansion

The hull of the empty set is empty, so a set with one point has no partition as in the definition of the Radon number, and $r \ge 2$. Let $C_1, \dots, C_m$ be convex sets such that any at most $r - 1$ of them have a common point. By induction on $m$ they all have a common point: this is clear for $m \le r - 1$. Let $m \ge r$. By induction there is for each $i$ a point $p_i$ that lies in all sets $C_j$ with $j \ne i$. If $p_i = p_j$ for some $i \ne j$, this point lies in all the sets. Otherwise $p_1, \dots, p_m$ are $m \ge r$ different points, so $\{1, \dots, m\}$ is the union of two disjoint sets $I$ and $J$ such that the hulls of $\{p_i : i \in I\}$ and of $\{p_j : j \in J\}$ have a common point $p$. For $k \in I$ all points $p_j$ with $j \in J$ lie in $C_k$, so $p \in C_k$, and for $k \in J$ the same follows from the points $p_i$ with $i \in I$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the article of Levi for the theorem that derives the property of Helly from that of Radon, compare the axioms and the convention for the Radon number with the statement and give the place.

## Depends on

- [Convexity structures and their hull operators](convexity-structures-and-hull-operators.md)
- [Helly, Radon and Carathéodory numbers of a convexity structure](helly-radon-and-caratheodory-numbers.md)

## Proof depends on

None.

## Sources

- F. W. Levi, "On Helly's theorem and the axioms of convexity", *Journal of the Indian Mathematical Society* 15 (1951), 65–76 (not read; unverified).
- D. C. Kay and E. W. Womble, "Axiomatic convexity theory and relationships between the Carathéodory, Helly, and Radon numbers", *Pacific Journal of Mathematics* 38 (1971), 471–485 (not read; unverified).
