# Subdivision of a parabolic arc by a tangent

Let $p_1, p_0, p_2 \in \mathbb{R}^2$, let

$$B(s) = (1-s)^2 p_1 + 2s(1-s)\, p_0 + s^2 p_2, \qquad 0 \le s \le 1,$$

and let $A$ be the area of the triangle $p_1 p_0 p_2$, which is $0$ when the three points are collinear. For a fixed $u \in [0, 1]$ put

$$m = B(u), \qquad q = (1-u)\, p_1 + u\, p_0, \qquad q' = (1-u)\, p_0 + u\, p_2.$$

The de Casteljau subdivision of $B$ at $u$ consists of the two quadratic Bézier curves with control points $p_1, q, m$ and $m, q', p_2$. Then:

1. $m = (1-u)\, q + u\, q'$ and $B'(u) = 2(q' - q)$, where the derivative is one-sided at $u = 0$ and $u = 1$;
2. the de Casteljau recurrence at $u$ gives $q$ from the points $p_1, p_0$, gives $q'$ from $p_0, p_2$, and gives $m$ from $p_1, p_0, p_2$;
3. the triangles $p_1 q m$ and $m q' p_2$ have the areas $u^3 A$ and $(1-u)^3 A$;
4. the numbers $2\,(u^3 A)^{1/3}$ and $2\,((1-u)^3 A)^{1/3}$ add up to $2 A^{1/3}$;
5. the equi-affine arc lengths of the two curves add up to that of $B$.

See [Affine arc length of a parabolic arc](affine-arc-length-of-a-parabolic-arc-and-its-maximality.md) for the value of the equi-affine arc length, [Affine anti-triangle inequality](affine-anti-triangle-inequality.md) for the inequality that corresponds to item 4, and [De Casteljau](../../../../../ComputerScience/computational-geometry/geometric-modeling-and-rendering/de-casteljau.md) for the de Casteljau recurrence.

## Sources

- T. Flash and A. A. Handzel, *Affine differential geometry analysis of human arm movements*, Biological Cybernetics 96(6) (2007), 577-601. DOI: <https://doi.org/10.1007/s00422-007-0145-5>. PMCID: PMC2799626. Theorems 2 and 3 and the Lemma of Sect. 5.1, after Blaschke.
- W. Blaschke, *Vorlesungen über Differentialgeometrie II: Affine Differentialgeometrie*, Springer, Berlin (1923).
