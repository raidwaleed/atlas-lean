# The least number of Weierstrass points on a compact Riemann surface

Let $X$ be a compact connected Riemann surface of genus $g \ge 2$. An integer $n \ge 1$ is a [gap](weierstrass-gap-theorem.md) at a point $P$ of $X$ if no meromorphic function on $X$ has a pole of order exactly $n$ at $P$ and is holomorphic elsewhere; there are exactly $g$ gaps at each point. The point $P$ is a Weierstrass point if the gaps at $P$ are not the numbers $1, 2, \dots, g$.

Then $X$ has at least $2g + 2$ distinct Weierstrass points. It has exactly $2g + 2$ if and only if there is a holomorphic map $X \to \mathbb P^1(\mathbb C)$ of degree two, that is, if and only if $X$ is hyperelliptic.

## Expansion

Let $n_1 < \dots < n_g$ be the gaps at $P$ and let $w(P) = \sum_i (n_i - i)$ be the weight of $P$. The sum of the weights over all points is $g^3 - g$, the degree of the Weierstrass divisor. The numbers in $\{1, \dots, 2g\}$ that are not gaps are $\alpha_1 < \dots < \alpha_g = 2g$, and sums of numbers that are not gaps are not gaps. This gives $\alpha_j + \alpha_{g - j} \ge 2g$ for $0 < j < g$: otherwise the sums of $\alpha_{g - j}$ with $\alpha_1, \dots, \alpha_j$ would be too many. So the sum of the gaps is at most $g^2$ and $w(P) \le g(g - 1)/2$. Equality gives $\alpha_1 + \alpha_{g-1} = 2g$. Then the $g - 1$ numbers $\alpha_1 + \alpha_i$ with $i < g$ are $\alpha_2, \dots, \alpha_g$, so $2g = \alpha_g = g \alpha_1$ and $\alpha_1 = 2$, which gives a function whose only pole is a double pole at $P$, a map of degree two. Since $(g^3 - g) / (g(g - 1)/2) = 2g + 2$, the lower bound follows, and equality in it makes $X$ hyperelliptic. Conversely, a hyperelliptic surface has exactly $2g + 2$ Weierstrass points. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the book of Farkas and Kra for the bounds for the number of Weierstrass points, compare the statement with them and give the place.

## Depends on

- [Weierstrass gaps at a point of a compact Riemann surface](weierstrass-gap-theorem.md)
- [Genus of a compact Riemann surface](../../jacobians-and-compactified-jacobians/jacobians-of-compact-riemann-surfaces/genus.md)
- [Degree of a holomorphic map](../../jacobians-and-compactified-jacobians/jacobians-of-compact-riemann-surfaces/degree.md)

## Proof depends on

- [Wronskian divisor of a compact Riemann surface](../../arakelov-invariants-of-curves/wronskian-divisor-of-a-riemann-surface.md), for the sum of the weights
- [The Weierstrass divisor of a curve in characteristic zero](../../javanpeykar-s-bound-for-belyi-curves/weierstrass-points-and-wronskians/weierstrass-divisor-of-a-curve.md), for the multiplicity of a point in this divisor
- [Riemann–Roch theorem over a perfect field](../../divisors-line-bundles-and-cohomology-of-curves/divisors-on-curves/lpolynomial/the-riemann-roch-theorem-for-the-function-field/riemann-roch.md), for the relation between gaps and orders of vanishing of differentials
- [Weierstrass points of a hyperelliptic Riemann surface](weierstrass-points-of-a-hyperelliptic-surface.md)

## Sources

- H. M. Farkas and I. Kra, *Riemann Surfaces*, 2nd edition, Graduate Texts in Mathematics 71, Springer, 1992 (not read; unverified).
