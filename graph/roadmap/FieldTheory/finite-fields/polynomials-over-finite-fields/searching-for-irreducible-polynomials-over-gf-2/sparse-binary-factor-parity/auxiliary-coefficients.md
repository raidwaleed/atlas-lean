# The coefficients that survive modulo eight

Let $n$ be a positive odd integer, let $S$ be an allowed set of exponents, and let $F=X^n+\sum_{i\in S}X^i+1\in\mathbb Z[X]$ be its zero–one lift. Let $G=n(nF-XF')$. Define integer polynomials

$$G_2=\sum_{\substack{i\in S\\n-i\equiv2\ (\mathrm{mod}\ 4)}}\frac{n(n-i)}{2}X^i,\qquad G_4=\sum_{\substack{i\in S\\n-i\equiv4\ (\mathrm{mod}\ 8)}}\frac{n(n-i)}{4}X^i.$$

Then $G\equiv 1+2G_2+4G_4\pmod8$, coefficientwise. Every exponent occurring in $G_2$ is strictly below $n/3$, and every exponent in $G_4$ is strictly below $n$. These support bounds also allow either sum to be empty.

## Proof sketch

Compute each intermediate coefficient as $n(n-i)$ and the constant coefficient as $n^2$.

## Informally uses

- [Coefficients of the formal derivative](../../../../../Algebra/polynomials/univariate-polynomial-arithmetic/hasse-derivatives-and-taylor-expansion/coefficients-of-the-formal-derivative/statement.md), for $F'$.

## Sources

- A. W. Bluher, [*A Swan-like Theorem*](https://arxiv.org/pdf/math/0406538v2), Finite Fields and Their Applications 12 (2006), 128–138; arXiv:math/0406538v2, §3, p. 4, the first display, the definitions of the two auxiliary polynomials and the bounds following them.
