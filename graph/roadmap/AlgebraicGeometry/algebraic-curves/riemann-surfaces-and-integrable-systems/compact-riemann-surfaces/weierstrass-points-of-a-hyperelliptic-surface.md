# Weierstrass points of a hyperelliptic Riemann surface

Let $X$ be a compact connected Riemann surface of genus $g \ge 2$ that is hyperelliptic, that is, there is a holomorphic map $f \colon X \to \mathbb P^1(\mathbb C)$ of degree two. Fix such a map $f$. A point $P$ of $X$ is a ramification point of $f$ if $P$ is the only point of $X$ in the fibre $f^{-1}(f(P))$.

An integer $n \ge 1$ is a [gap](weierstrass-gap-theorem.md) at $P$ if no meromorphic function on $X$ has a pole of order exactly $n$ at $P$ and is holomorphic elsewhere; there are exactly $g$ gaps at each point. The point $P$ is a Weierstrass point if the gaps at $P$ are not the numbers $1, 2, \dots, g$.

Then $f$ has exactly $2g + 2$ ramification points, and these are exactly the Weierstrass points of $X$. At each of them the gaps are the odd numbers $1, 3, \dots, 2g - 1$.

## Expansion

Regard $f$ as a meromorphic function; its differential has a divisor of degree $2g - 2$. A count of the zeros and poles of this differential gives $2g - 2 = -4 + r$, where $r$ is the number of ramification points. Let $P$ be a point; after a Möbius transformation $f$ has a pole at $P$. If $P$ is a ramification point, then $f$ has a double pole at $P$ and no other pole, so the powers of $f$ show that no even number is a gap, and the $g$ gaps, which are at most $2g - 1$, are the odd numbers up to $2g - 1$. If $P$ is not a ramification point, let $D = P + P'$ be the divisor of the poles of $f$. By the Riemann–Roch theorem $(g - 1)D$ is a canonical divisor, and the functions with poles bounded by it are the polynomials in $f$ of degree at most $g - 1$. For $1 \le n \le g$ those that vanish as elements of the space for $(g - 1)D$ to order at least $n$ at $P$ are the polynomials of degree at most $g - 1 - n$, and for $n = g$ only $0$ is left. So the Riemann–Roch theorem gives only constant functions for the divisor $gP$, and $1, \dots, g$ are the gaps. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the book of Farkas and Kra for the Weierstrass points of a hyperelliptic surface, compare the statement with it and give the place.

## Depends on

- [Weierstrass gaps at a point of a compact Riemann surface](weierstrass-gap-theorem.md)
- [Genus of a compact Riemann surface](../../jacobians-and-compactified-jacobians/jacobians-of-compact-riemann-surfaces/genus.md)
- [Degree of a holomorphic map](../../jacobians-and-compactified-jacobians/jacobians-of-compact-riemann-surfaces/degree.md)

## Proof depends on

- [Riemann–Roch theorem over a perfect field](../../divisors-line-bundles-and-cohomology-of-curves/divisors-on-curves/lpolynomial/the-riemann-roch-theorem-for-the-function-field/riemann-roch.md), for the field of meromorphic functions on $X$, seen as the function field of a smooth projective curve over $\mathbb C$ with the same points, orders and genus
- [Canonical differentials on a smooth projective curve](../../javanpeykar-s-bound-for-belyi-curves/arakelov-invariants/canonical-differentials-on-a-curve.md), for the degree of the divisor of a differential
- [Constancy of the fibre degree](../../jacobians-and-compactified-jacobians/jacobians-of-compact-riemann-surfaces/fiber-degree-eq-of-ne.md)

## Sources

- H. M. Farkas and I. Kra, *Riemann Surfaces*, 2nd edition, Graduate Texts in Mathematics 71, Springer, 1992 (not read; unverified).
