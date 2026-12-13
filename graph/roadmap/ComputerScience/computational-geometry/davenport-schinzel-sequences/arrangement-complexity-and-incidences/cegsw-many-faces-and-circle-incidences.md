# Clarkson–Edelsbrunner–Guibas–Sharir–Welzl bounds for many faces and point–circle incidences

Any m faces of an arrangement of n distinct lines have O(m^{2/3} n^{2/3} + n) edges in total, and m distinct points and n distinct circles in the plane have O(m^{3/5} n^{4/5} + m + n) incidences.

**Theorem (Clarkson, Edelsbrunner, Guibas, Sharir and Welzl, 1990).** There is an absolute constant $C$ such that the following two statements hold. (i) *Many faces.* Let $\mathcal{L}$ be a set of $n \ge 1$ distinct lines in the plane (parallel and concurrent lines are allowed), and let $F$ be a set of $m \ge 0$ distinct faces (connected components of $\mathbb{R}^2 \setminus \bigcup \mathcal{L}$) of the arrangement $\mathcal{A}(\mathcal{L})$. Write $K(F)$ for the total number of edges of the faces in $F$, where an edge of $\mathcal{A}(\mathcal{L})$ is counted once for each face of $F$ whose boundary contains it. Then

$$
K(F) \le C\,\bigl(m^{2/3} n^{2/3} + n\bigr).
$$

(ii) *Point–circle incidences.* Let $\mathcal{P}$ be a set of $m \ge 0$ distinct points and $\Gamma$ a set of $n \ge 0$ distinct circles of positive radius in $\mathbb{R}^2$, and let $I(\mathcal{P}, \Gamma)$ be the number of pairs $(p, \gamma) \in \mathcal{P} \times \Gamma$ with $p \in \gamma$. Then $I(\mathcal{P}, \Gamma) \le C\,(m^{3/5} n^{4/5} + m + n)$.

The two counts are independent statements. Distinctness matters in (ii): $n$ copies of one circle through $m$ points would give $mn$ incidences. The source also bounds many faces in arrangements of circles and incidences between points and spheres; those bounds, and the sharper bound for unit circles, are not part of this statement.

## Expansion

*Proof of (i) (Székely-style argument, as in the Pach–Sharir proposition on many cells).* Faces of a line arrangement are open convex polygons, and each line carries at most one edge of a given face, so $K(F)$ is the number of pairs (face of $F$, line containing one of its edges). For $m = 0$ there is nothing to prove; let $m \ge 1$. Put a vertex $v_f$ inside each $f \in F$, and choose for each such pair a point in the relative interior of the edge, two different points when an edge bounds two faces of $F$ (edges may be unbounded, so there need not be a midpoint). For each line $\ell$ and each side of $\ell$, order along $\ell$ the faces of $F$ having an edge on $\ell$ from that side and join consecutive ones $f, g$ by a curve: a segment inside $f$ from $v_f$ to a point near the chosen point of its edge on $\ell$, a segment parallel to $\ell$ at a tiny distance $\delta$ on that side, and a segment inside $g$ to $v_g$. This draws a multigraph on $m$ vertices with $E \ge K(F) - 2n$ edges. Two such curves can cross only where their parallel parts cross, so each pair of lines contributes at most $4$ crossings and there are at most $2n^2$ crossings. To bound the multiplicities, let $Q_f$ be the convex hull of the chosen points of $f$ and of a small triangle inside $f$. For two distinct faces $f, g$ the compact convex polygons $Q_f, Q_g$ are disjoint: the closures of $f$ and $g$ meet at most in a common vertex or edge, $Q_f$ contains no vertex of $f$, and it meets an edge of $f$ only in the chosen point. A line that carries an edge of $f$ and an edge of $g$ on the same side is an outer common tangent of $Q_f$ and $Q_g$, and there are at most two of these, so every multiplicity is at most two and in particular at most $M = 4$. By Székely's crossing lemma for multigraphs (if $E \ge 5mM$ then there are at least $E^3/(100\,m^2 M)$ crossings) either $E < 20m$ or $E \le (800)^{1/3} m^{2/3} n^{2/3}$. Finally $m \le \binom{n}{2} + n + 1 \le 2n^2$ gives $m \le 2^{1/3} m^{2/3} n^{2/3}$, so the term $m$ is absorbed.

*Proof of (ii).* For $m = 0$ or $n = 0$ there is nothing to prove; let $m, n \ge 1$. Under the lifting $(x, y) \mapsto (x, y, x^2 + y^2)$, a planar point $(x, y)$ lies on the circle with center $(a, b)$ and radius $r$ exactly when its lift lies on the non-vertical plane $z = 2ax + 2by + r^2 - a^2 - b^2$. Distinct circles give distinct planes, and points lift to points of the paraboloid. So the incidences are point–plane incidences in $\mathbb{R}^3$. Three points lie on at most one circle, so the incidence graph has no $K_{3,2}$ with three points and two circles, and the Kővári–Sós–Turán counting gives $I \le c(n m^{1/2} + m)$ and $I \le c(m n^{2/3} + n)$. Dualize the lifted configuration so that circles become $n$ points and the original points become $m$ planes, take a $(1/r)$-cutting of these $m$ planes into $O(r^3)$ simplices, each crossed by at most $m/r$ of them. Assign every dual point to one simplex that contains it, and split the points of each simplex into groups of at most $\lceil n/r^3 \rceil$; this makes $O(r^3)$ groups. If $n/r^3 \ge 1$, the first bound gives $O((n/r^3)(m/r)^{1/2} + m/r)$ incidences between a group and the planes crossing its simplex, for a total of $O(n m^{1/2} r^{-1/2} + m r^2)$. Choosing $r = n^{2/5} m^{-1/5}$ gives $O(m^{3/5} n^{4/5})$ when $1 \le r \le m$; then $n \le m^3$, so $n/r^3 = m^{3/5} n^{-1/5} \ge 1$. If $r < 1$ (that is, $n^2 < m$) the first bound is already $O(m)$, and if $r > m$ (that is, $n > m^3$) the second bound is already $O(n)$. Incidences of a dual point on the boundary of its simplex, along planes that contain it without crossing the simplex, are bounded with the same forbidden configuration and the crossing counts of the simplices around that point. Without cuttings, and so without these boundary cases, (ii) is the case $k = 3$, $s = 2$ of the [Pach–Sharir bound](pach-sharir-incidences-with-curves.md): circles have three degrees of freedom and multiplicity type $2$, and $k/(2k-1) = 3/5$, $(2k-2)/(2k-1) = 4/5$.

Key unstated prerequisites needed before this node is ready for formalization:

- The lifting identity $(x - a)^2 + (y - b)^2 = r^2 \iff x^2 + y^2 = 2ax + 2by + r^2 - a^2 - b^2$, and point–plane duality in $\mathbb{R}^3$
- The Kővári–Sós–Turán counting for $K_{3,2}$-free bipartite incidence graphs, in both directions
- Existence of $(1/r)$-cuttings of $m$ planes in $\mathbb{R}^3$ into $O(r^3)$ simplices, with the points of each cell split into small groups
- Székely's crossing lemma for multigraphs drawn with edge multiplicity at most $M$
- Convexity of the faces of a line arrangement, and the at most two outer common tangents of two disjoint compact convex polygons

## Depends on

- [Arrangement of lines](../../arrangements-and-duality/arrangement-of-lines.md)

## Proof depends on

- [Arrangement of lines](../../arrangements-and-duality/arrangement-of-lines.md)
- [Kővári–Sós–Turán bound](../../../../GraphTheory/extremal-graph-theory/turan-problems-for-bipartite-graphs/kovari-sos-turan.md)
- [Pach–Sharir incidence bound for curves with k degrees of freedom](pach-sharir-incidences-with-curves.md)
- [Crossing Number](../../../../Geometry/discrete-geometry/part-04/rich-lines-and-the-szemer-di-trotter-bound/crossing-number.md)
- [Crossing Number bound of normalization](../../../../Geometry/discrete-geometry/part-04/rich-lines-and-the-szemer-di-trotter-bound/crossing-number-bound-of-normalization.md)

## Sources

- K. L. Clarkson, H. Edelsbrunner, L. J. Guibas, M. Sharir and E. Welzl, "Combinatorial complexity bounds for arrangements of curves and spheres", *Discrete & Computational Geometry* 5 (1990), 99–160, [https://doi.org/10.1007/bf02187783](https://doi.org/10.1007/bf02187783) (main theorems on many faces in arrangements of lines and on point–circle incidences).
- J. Pach and M. Sharir, "On the number of incidences between points and curves", *Combinatorics, Probability and Computing* 7(1) (1998), 121–127, [https://doi.org/10.1017/s0963548397003192](https://doi.org/10.1017/s0963548397003192) (Theorem in Section 1, proved in Section 2; Proposition in Section 3 on many cells).
