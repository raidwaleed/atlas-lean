# Ramanujan's expansion of the sum of divisors

For positive integers $q$ and $n$ let

$$
c_q(n) = \sum_{\substack{1 \le a \le q \\ \gcd(a, q) = 1}} e^{2 \pi i a n / q}
$$

be the Ramanujan sum of modulus $q$ at $n$, and let $\sigma(n)$ be the sum of the positive divisors of $n$. Then for every positive integer $n$ the series $\sum_{q \ge 1} c_q(n)/q^2$ converges absolutely, and

$$
\frac{\sigma(n)}{n} = \frac{\pi^2}{6} \sum_{q=1}^{\infty} \frac{c_q(n)}{q^2}.
$$

## Expansion

The sum of $c_d(n)$ over the positive divisors $d$ of $q$ is the sum of $e^{2 \pi i a n / q}$ over all $a$ with $1 \le a \le q$, which is $q$ if $q$ divides $n$ and $0$ otherwise. By Möbius inversion $c_q(n)$ is the sum of $d\, \mu(q/d)$ over the common positive divisors $d$ of $q$ and $n$. So the absolute value of $c_q(n)$ is at most $\sigma(n)$, and the series converges absolutely. Writing $q = dm$ and summing over $m$ first, one gets the sum over the divisors $d$ of $n$ of $1/d$, multiplied by $\sum_{m \ge 1} \mu(m)/m^2$. The first factor is $\sigma(n)/n$. The second is $6/\pi^2$, because its product with $\sum_{m \ge 1} 1/m^2 = \pi^2/6$ is $1$, again by the values of the sums of $\mu$ over divisors. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Ramanujan's article for the series for the sum of divisors, compare the statement with it and give the place.

## Depends on

- [Ramanujan sum](ramanujan-sum.md)
- [Divisor sum at exponent one](../../the-sum-of-divisors-function/divisor-power-sums/divisor-sum-at-exponent-one.md), for the function $\sigma$

## Proof depends on

- [Möbius function](../../../multiplicative-functions/mobius-and-von-mangoldt-functions/m-bius-inversion-for-arithmetic-functions/mobius-function.md)
- [Möbius inversion formula for divisor sums](../../../multiplicative-functions/mobius-and-von-mangoldt-functions/m-bius-inversion-for-arithmetic-functions/mobius-inversion.md)
- [Even zeta values and Bernoulli numbers](../../../../zeta-l-functions/riemann-zeta/zeta-even-integers-bernoulli.md), for the sum of the inverse squares

## Related topics

- [Norm ramanujan Sum le gcd](identities-for-ramanujan-sums/norm-ramanujan-sum-le-gcd.md)

## Sources

- S. Ramanujan, "On certain trigonometrical sums and their applications in the theory of numbers", *Transactions of the Cambridge Philosophical Society* 22 (1918), 259–276 (not read; unverified).
