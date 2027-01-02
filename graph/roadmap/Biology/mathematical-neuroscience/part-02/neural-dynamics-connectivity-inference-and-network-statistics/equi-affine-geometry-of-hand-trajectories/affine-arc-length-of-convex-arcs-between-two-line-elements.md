# Affine arc length of convex arcs between two line elements

Let $p_1, p_0, p_2 \in \mathbb{R}^2$ be points that are not collinear, and let $A$ be the area of the triangle $p_1 p_0 p_2$. Let $x : [0, 1] \to \mathbb{R}^2$ be a short convex arc with support triangle $p_1 p_0 p_2$. Its equi-affine arc length is

$$\sigma(x) = \int \kappa^{1/3}\, ds,$$

where $s$ is the Euclidean arc length and the curvature $\kappa \ge 0$ is the absolute value of the derivative of the unit tangent by $s$. This derivative exists for almost every $s$, since the tangent turns in one direction only. For an arc of class $C^2$,

$$\sigma(x) = \int_0^1 \bigl|\det(\dot x(t), \ddot x(t))\bigr|^{1/3}\, dt,$$

since $\dot x \ne 0$, $ds = |\dot x|\, dt$ and $|\det(\dot x, \ddot x)| = \kappa |\dot x|^3$.

**Theorem.** One has $\sigma(x) \le 2 A^{1/3}$, that is, $\sigma(x)$ is at most the affine distance of the line elements $(p_1, p_1p_0)$ and $(p_2, p_0p_2)$. The parabolic arc $B(u) = (1-u)^2 p_1 + 2u(1-u)\, p_0 + u^2 p_2$, $0 \le u \le 1$, is a short convex arc with the same support triangle, and equality holds for it. So the parabolic arc maximizes the equi-affine arc length among all short convex arcs with this support triangle.

## Depends on

- [Convex arcs with a given support triangle](convex-arcs-with-a-given-support-triangle.md), for short convex arcs, the support triangle and the affine distance
- [Equi Affine Length](equi-affine-length.md), for the equi-affine arc length of a curve of class $C^2$

## Proof depends on

- [Affine anti-triangle inequality](affine-anti-triangle-inequality.md), for the refinement of a partition
- [Affine arc length of a parabolic arc](affine-arc-length-of-a-parabolic-arc-and-its-maximality.md), for the value $2 A^{1/3}$ on the parabolic arc

## Proof sketch

Take a partition of the arc and add up the affine distances of the consecutive line elements. For a straight subarc, whose two tangent lines coincide, the affine distance is taken to be $0$. By the [affine anti-triangle inequality](affine-anti-triangle-inequality.md) the sum does not increase when the partition is refined, and it converges to the equi-affine arc length as the partition gets finer. For the partition with the end points alone the sum is $2 A^{1/3}$. The convergence is shown at the end.

A direct proof, derived here, uses Hölder's inequality. Write $\dot x = \alpha a + \beta b$ with $a = p_0 - p_1$ and $b = p_2 - p_0$, and put $m = \alpha + \beta$ and $r = \beta/m$. Then $r$ is continuous and does not decrease, $r(0) = 0$ and $r(1) = 1$. So $r$ has a derivative $\dot r \ge 0$ almost everywhere, and $\int_0^1 \dot r\, dt \le 1$. With $e = (1 - r) a + r b$ one has $\dot x = m e$, hence $ds = m |e|\, dt$, and the unit tangent $e/|e|$ turns at the rate $2A\, \dot r/|e|^2$, since $|\det(e, b - a)| = |\det(a, b)| = 2A$. So $\kappa\, m |e|^3 = 2A\, \dot r$, and $\kappa^{1/3}\, ds = (2A\, m^2\, \dot r)^{1/3}\, dt$ almost everywhere. Moreover $\int_0^1 m\, dt = 2$ since $x(1) - x(0) = a + b$. Hence

$$\sigma(x) = (2A)^{1/3} \int_0^1 m^{2/3}\, \dot r^{1/3}\, dt \le (2A)^{1/3} \Bigl(\int_0^1 m\, dt\Bigr)^{2/3} \Bigl(\int_0^1 \dot r\, dt\Bigr)^{1/3} \le 2 A^{1/3}.$$

For the convergence, derived here, let $M_I = \int_I m\, dt$ and let $R_I$ be the increment of $r$ on a piece $I$ of a partition. If $R_I = 0$, the piece is straight, and its equi-affine arc length and its affine distance are $0$. If $R_I \gt 0$, the piece is a short convex arc, so its affine distance $d_I$ is at least its equi-affine arc length by the inequality just proved. Its support triangle has the area $A\, c\, c' R_I$ with $c, c' \ge 0$ and $c + c' = M_I$, so $d_I^3 \le 2A\, M_I^2\, R_I$. Hence the sum of the $d_I$ is at least $\sigma(x)$ and at most the integral of the function that is equal to $(2A\, M_I^2\, R_I)^{1/3}/|I|$ on each piece $I$. When the partition gets finer, this function tends to $(2A\, m^2\, \dot r)^{1/3}$ wherever $r$ is differentiable, that is, almost everywhere. The integral of its third power is at most $2A \max m^2$, since the $R_I$ add up to $1$. So its integral tends to $\sigma(x)$, and so does the sum of the $d_I$.

## Expansion

- Compare the statement above with Theorems 2 and 3 of the source.

## Sources

- T. Flash and A. A. Handzel, *Affine differential geometry analysis of human arm movements*, Biological Cybernetics 96(6) (2007), 577-601. DOI: <https://doi.org/10.1007/s00422-007-0145-5>. PMCID: PMC2799626. Theorems 2 and 3 and the Lemma of Sect. 5.1, after Blaschke.
- W. Blaschke, *Vorlesungen über Differentialgeometrie II: Affine Differentialgeometrie*, Springer, Berlin (1923).

The form of the theorem for the arcs above, the proof by Hölder's inequality and the proof of the convergence are derived here.
