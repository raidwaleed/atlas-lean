# Complete multiplicativity and the Dirichlet inverse

Let $f$ be a complex-valued function on the positive integers that is multiplicative: $f(1) = 1$, and $f(mn) = f(m) f(n)$ for all coprime positive integers $m$ and $n$. The Dirichlet convolution of two complex-valued functions $g$ and $h$ on the positive integers is the function

$$
(g * h)(n) = \sum_{d \mid n} g(d)\, h(n/d),
$$

where $d$ runs over the positive divisors of $n$. Its identity element is the function $\delta$ with $\delta(1) = 1$ and $\delta(n) = 0$ for $n > 1$. Since $f(1) \neq 0$, there is exactly one function $f^{-1}$ on the positive integers with $f * f^{-1} = \delta$, the Dirichlet inverse of $f$. Let $\mu$ be the Möbius function. The following are equivalent:

1. $f$ is completely multiplicative, that is, $f(mn) = f(m) f(n)$ for all positive integers $m$ and $n$;
2. $f^{-1}(n) = \mu(n) f(n)$ for every positive integer $n$.

## Expansion

If $f$ is completely multiplicative, then the convolution of $f$ with $\mu f$ at $n$ is $f(n) \sum_{d \mid n} \mu(d)$, which is $1$ for $n = 1$ and $0$ for $n > 1$. Conversely, let $\mu f$ be the inverse of $f$. For a prime $p$ and an integer $k \ge 1$, only the divisors $1$ and $p$ of $p^k$ have a nonzero value of $\mu$, so the convolution of $\mu f$ with $f$ at $p^k$ is $f(p^k) - f(p) f(p^{k-1})$, and it is $0$. Hence $f(p^k) = f(p)^k$ for all primes $p$ and all $k \ge 0$. Since $f$ is multiplicative, $f(n)$ is then the product of the values of $f$ at the prime factors of $n$, counted with multiplicity, and this product is completely multiplicative. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Apostol's book for the Dirichlet inverse of a completely multiplicative function, compare the statement with it and give the place.

## Depends on

- [Arithmetic function on the positive integers](../arithmetic-function.md)
- [Completely multiplicative arithmetic function](is-completely-multiplicative.md), where the functions also have the value $0$ at $0$
- [Möbius function](../mobius-and-von-mangoldt-functions/m-bius-inversion-for-arithmetic-functions/mobius-function.md)

## Proof depends on

None.

## Related topics

- [Normalized completely multiplicative functions are multiplicative](is-multiplicative.md)

## Sources

- Tom M. Apostol, *Introduction to Analytic Number Theory*, Undergraduate Texts in Mathematics, Springer-Verlag, 1976 (not read; unverified).
