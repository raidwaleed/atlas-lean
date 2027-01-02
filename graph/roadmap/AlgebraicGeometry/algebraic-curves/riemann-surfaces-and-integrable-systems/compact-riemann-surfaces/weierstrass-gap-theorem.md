# Weierstrass gaps at a point of a compact Riemann surface

Let $X$ be a compact connected Riemann surface of genus $g \ge 0$ and let $P$ be a point of $X$. An integer $n \ge 1$ is called a *gap* at $P$ if there is no meromorphic function on $X$ that has a pole of order exactly $n$ at $P$ and is holomorphic on $X \setminus \{P\}$.

Then there are exactly $g$ gaps at $P$, and each of them is at most $2g - 1$. In particular, for $g = 0$ there is no gap.

## Expansion

For $n \ge 0$ let $\ell(nP)$ be the dimension of the space of the meromorphic functions on $X$ that are holomorphic outside $P$ and have at $P$ at most a pole of order $n$. For $n \ge 1$ the difference $\ell(nP) - \ell((n - 1)P)$ is $0$ if $n$ is a gap and $1$ if it is not. One has $\ell(0) = 1$, because holomorphic functions on $X$ are constant, and the Riemann–Roch theorem gives $\ell(nP) = n + 1 - g$ for $n \ge 2g - 1$, if also $n \ge 0$. So every $n \ge 2g$ with $n \ge 1$ is not a gap, and for $g \ge 1$ exactly $g - 1$ of the numbers $1, \dots, 2g - 1$ are not gaps. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the book of Farkas and Kra for the gap theorem of Weierstrass, compare the statement with it and give the place.

## Depends on

- [Genus of a compact Riemann surface](../../jacobians-and-compactified-jacobians/jacobians-of-compact-riemann-surfaces/genus.md)

## Proof depends on

- [Riemann–Roch theorem over a perfect field](../../divisors-line-bundles-and-cohomology-of-curves/divisors-on-curves/lpolynomial/the-riemann-roch-theorem-for-the-function-field/riemann-roch.md), for the field of meromorphic functions on $X$, seen as the function field of a smooth projective curve over $\mathbb C$ with the same points, orders and genus

## Sources

- H. M. Farkas and I. Kra, *Riemann Surfaces*, 2nd edition, Graduate Texts in Mathematics 71, Springer, 1992 (not read; unverified).
