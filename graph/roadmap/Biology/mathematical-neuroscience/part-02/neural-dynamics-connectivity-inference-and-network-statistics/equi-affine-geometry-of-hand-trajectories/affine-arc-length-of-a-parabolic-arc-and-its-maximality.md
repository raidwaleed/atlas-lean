# Affine arc length of a parabolic arc

Let $p_1, p_0, p_2 \in \mathbb{R}^2$ and let

$$B(u) = (1-u)^2 p_1 + 2u(1-u)\, p_0 + u^2 p_2, \qquad 0 \le u \le 1.$$

If the three points are not collinear, $B$ traces the parabolic arc from $p_1$ to $p_2$ whose tangent lines at $p_1$ and $p_2$ meet at $p_0$, and the triangle with vertices $p_1, p_0, p_2$ is its **support triangle**. Let $A$ be the area of the triangle $p_1 p_0 p_2$, which is $0$ when the points are collinear.

**Theorem.** The equi-affine arc length of $B$ is

$$\int_0^1 \bigl|\det(B'(u), B''(u))\bigr|^{1/3}\, du = 2 A^{1/3}.$$

Both sides are $0$ when the three points are collinear. If they are not, $2 A^{1/3}$ is the affine distance of the line elements $(p_1, p_1p_0)$ and $(p_2, p_0p_2)$.

See [Equi Affine Length](equi-affine-length.md) for the equi-affine arc length, [Subdivision of a parabolic arc by a tangent](subdivision-of-a-parabolic-arc-by-a-tangent.md) for the two parts of the arc, [Convex arcs with a given support triangle](convex-arcs-with-a-given-support-triangle.md) for the affine distance, and [Affine arc length of convex arcs between two line elements](affine-arc-length-of-convex-arcs-between-two-line-elements.md) for the comparison with other arcs.

## Remarks

The source's claims beyond the statement above. Among the plane curves with nowhere vanishing curvature, those of zero affine curvature are the arcs of parabolas, and these are the equi-affine geodesics (Theorem 1 of the source, after Griffiths 1983). See [Plane curves of zero equi-affine curvature](plane-curves-of-zero-equi-affine-curvature.md) for this theorem. For the points $p_1 = (0, 1/2)$, $p_0 = (0, 0)$ and $p_2 = (1/2, 0)$ the parabolic arc has equi-affine arc length $1$, while the quarter circle of radius $1/2$ from $p_1$ to $p_2$ with the same tangent lines at its end points has equi-affine arc length $2^{1/3} \pi / 4 \approx 0.99$. In the motor-control interpretation, a stroke from $p_1$ to $p_2$ whose tangent lines at the end points meet at $p_0$, with the three points not collinear, is modeled by the parabolic arc above, executed at [constant equi-affine speed](one-third-power-law-as-constant-equi-affine-speed.md).

## Proof sketch

With $a = p_0 - p_1$ and $b = p_2 - p_0$ one finds $B'(u) = 2[(1-u) a + u b]$ and $B''(u) = 2(b - a)$, so $\det(B'(u), B''(u)) = 4 \det(a, b) = \pm 8A$ for every $u$, and the integral is $(8A)^{1/3}$.

## Sources

- T. Flash and A. A. Handzel, *Affine differential geometry analysis of human arm movements*, Biological Cybernetics 96(6) (2007), 577-601. DOI: <https://doi.org/10.1007/s00422-007-0145-5>. PMCID: PMC2799626. Theorems 2 and 3 and the Lemma of Sect. 5.1, after Blaschke.
- W. Blaschke, *Vorlesungen über Differentialgeometrie II: Affine Differentialgeometrie*, Springer, Berlin (1923).
