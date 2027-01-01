# Affine anti-triangle inequality

Write $T(a, b, c)$ for the area of the triangle with vertices $a, b, c \in \mathbb{R}^2$. Let $p_1, p_0, p_2 \in \mathbb{R}^2$, let $q$ be a point of the segment from $p_1$ to $p_0$, let $q'$ be a point of the segment from $p_0$ to $p_2$, and let $p$ be a point of the segment from $q$ to $q'$.

**Theorem.**

1. $2\, T(p_1, q, p)^{1/3} + 2\, T(p, q', p_2)^{1/3} \le 2\, T(p_1, p_0, p_2)^{1/3}$.
2. Let $\Gamma$ be a short convex arc with support triangle $p_1 p_0 p_2$, and let $p$ be an interior point of $\Gamma$ whose tangent line is neither the line $p_1 p_0$ nor the line $p_0 p_2$. Then this tangent line meets the segments from $p_1$ to $p_0$ and from $p_0$ to $p_2$ in points $q$ and $q'$, the point $p$ lies between them, and the triangles $p_1 q p$ and $p q' p_2$ are the support triangles of the parts $(p_1, p)$ and $(p, p_2)$ of $\Gamma$. So the affine distances satisfy

    $$d(p_1, p) + d(p, p_2) \le d(p_1, p_2),$$

    with equality when $\Gamma$ is the parabolic arc.

See [Subdivision of a parabolic arc by a tangent](subdivision-of-a-parabolic-arc-by-a-tangent.md) for the equality.

If the tangent line at $p$ is the line $p_1 p_0$, then the part $(p_1, p)$ is a segment of the side from $p_1$ to $p_0$, $p \ne p_0$, and the part $(p, p_2)$ is a short convex arc with support triangle $p\, p_0\, p_2$. Then $d(p, p_2) \le d(p_1, p_2)$, which is the inequality with the value $0$ for the straight part. The same holds with the two ends exchanged when the tangent line is $p_0 p_2$.

## Depends on

- [Convex arcs with a given support triangle](convex-arcs-with-a-given-support-triangle.md), for short convex arcs and the affine distance

## Proof depends on

- [Subdivision of a parabolic arc by a tangent](subdivision-of-a-parabolic-arc-by-a-tangent.md), for the equality

## Proof sketch

Derived here. Let $q = p_1 + \lambda (p_0 - p_1)$, $q' = p_0 + \mu (p_2 - p_0)$ and $p = q + \nu (q' - q)$ with $\lambda, \mu, \nu \in [0, 1]$. Then $T(p_1, q, p) = \lambda \mu \nu\, T(p_1, p_0, p_2)$ and $T(p, q', p_2) = (1 - \lambda)(1 - \mu)(1 - \nu)\, T(p_1, p_0, p_2)$. By the inequality of arithmetic and geometric means,

$$(\lambda \mu \nu)^{1/3} + \bigl((1 - \lambda)(1 - \mu)(1 - \nu)\bigr)^{1/3} \le \frac{\lambda + \mu + \nu}{3} + \frac{3 - \lambda - \mu - \nu}{3} = 1.$$

This gives item 1. For item 2 let $x$ be the arc, $a = p_0 - p_1$, $b = p_2 - p_0$ and $\dot x(s) = \alpha(s) a + \beta(s) b$, and let $p = x(t) = p_1 + \xi a + \theta b$. The quotient $\beta/(\alpha + \beta)$ is continuous and does not decrease along the arc; it is $0$ at the start and $1$ at the end. If $\beta(t)$ were $0$, then $\beta$ would be $0$ up to $t$ and the tangent line would be $p_1 p_0$; so $\beta(t) \gt 0$, and in the same way $\alpha(t) \gt 0$, hence $\theta \gt 0$ and $\xi \lt 1$. Moreover $\xi\, \beta(t) - \theta\, \alpha(t) = \int_0^t (\alpha(s) \beta(t) - \beta(s) \alpha(t))\, ds \ge 0$. The tangent line at $p$ meets the line $p_1 p_0$ at $q = p_1 + (\xi - \theta\, \alpha(t)/\beta(t))\, a$, which therefore lies on the segment from $p_1$ to $p_0$. The point $q'$ is found in the same way from the other end, and $p$ lies between $q$ and $q'$. Since $\beta(0) = 0 \lt \beta(t)$, the integral above is positive, so $q \ne p_1$, and $q \ne p$ since $\theta \gt 0$. The velocities before $p$ are non-negative combinations of $q - p_1$ and $p - q$, and their quotient does not decrease either, since it is an increasing function of $\beta/(\alpha + \beta)$. The other part is treated in the same way, and item 1 gives the inequality. For the parabolic arc the equality is item 4 of the page on its subdivision.

## Expansion

- Compare the statement for arcs above with the Lemma of Sect. 5.1 of the source.

## Sources

- T. Flash and A. A. Handzel, *Affine differential geometry analysis of human arm movements*, Biological Cybernetics 96(6) (2007), 577-601. DOI: <https://doi.org/10.1007/s00422-007-0145-5>. PMCID: PMC2799626. Theorems 2 and 3 and the Lemma of Sect. 5.1, after Blaschke.
- W. Blaschke, *Vorlesungen über Differentialgeometrie II: Affine Differentialgeometrie*, Springer, Berlin (1923).

Item 1 and the proof are derived here.
