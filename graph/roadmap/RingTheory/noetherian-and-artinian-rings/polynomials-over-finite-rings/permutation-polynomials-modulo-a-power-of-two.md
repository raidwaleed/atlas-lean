# Rivest's criterion for permutation polynomials modulo a power of two

Let $w \ge 2$ and $d \ge 1$ be integers, and let $f(X) = a_0 + a_1 X + \dots + a_d X^d$ be a polynomial with integer coefficients. The map $x \mapsto f(x)$ from $\mathbb{Z}/2^w\mathbb{Z}$ to itself is bijective if and only if the following three conditions hold:

1. $a_1$ is odd;
2. $a_2 + a_4 + a_6 + \cdots$ is even;
3. $a_3 + a_5 + a_7 + \cdots$ is even.

Here the sums run over the indices of the given parity that are at most $d$, and an empty sum is $0$.

## Expansion

The ring $\mathbb{Z}/2^w\mathbb{Z}$ is local with residue field $\mathbb{F}_2$, and it is not a field since $w \ge 2$. So the map is bijective exactly if the reduction $\bar f$ of $f$ modulo $2$ is bijective on $\mathbb{F}_2$ and its derivative has no zero in $\mathbb{F}_2$. The first condition says that $\bar f(1) - \bar f(0)$, the class of $a_1 + a_2 + \dots + a_d$, is $1$. The value of the derivative at $0$ is the class of $a_1$, and its value at $1$ is the class of the sum of the $a_i$ with odd $i$. All three are $1$ exactly if $a_1$ is odd, the sum of the $a_i$ with odd $i \ge 3$ is even, and the sum of the $a_i$ with even $i \ge 2$ is even. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Rivest's article for the criterion, compare the statement and the range of the exponent with it and give the place.

## Depends on

- [Polynomials in one variable over a semiring](../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)

## Proof depends on

- [Permutation polynomials over a finite local ring](permutation-polynomials-over-a-finite-local-ring.md)
- [Formal differentiation of a polynomial](../../../Algebra/polynomials/univariate-polynomial-arithmetic/formal-differentiation.md)

## Sources

- R. L. Rivest, "Permutation polynomials modulo $2^w$", *Finite Fields and Their Applications* 7 (2001), 287–292 (not read; unverified).
