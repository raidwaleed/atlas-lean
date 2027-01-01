# Asymptotic number of Farey fractions

For an integer $n \ge 1$ let $F_n$ be the [Farey set](farey-sequences/farey-finset.md) of order $n$, the set of all rational numbers $x$ with $0 \le x \le 1$ whose denominator in lowest terms is at most $n$. Both $0 = 0/1$ and $1 = 1/1$ belong to $F_n$. Then there is a constant $C$ such that, for all $n \ge 2$,

$$\Bigl| \, |F_n| - \frac{3 n^2}{\pi^2} \Bigr| \le C \, n \log n.$$

In particular $|F_n| / n^2$ tends to $3 / \pi^2$ as $n \to \infty$.

## Expansion

The set $F_n$ has $1 + \sum_{d=1}^n \varphi(d)$ elements, where $\varphi$ is Euler's totient function. The number of pairs $(a, b)$ of coprime integers with $1 \le a, b \le n$ is $2 \sum_{d=1}^n \varphi(d) - 1$, and with the Möbius function $\mu$ it is also $\sum_{k=1}^n \mu(k) \lfloor n/k \rfloor^2$. Here $\lfloor n/k \rfloor^2$ differs from $n^2/k^2$ by at most $2n/k$, so the last sum differs from $n^2 \sum_{k=1}^n \mu(k)/k^2$ by at most $2n(1 + \log n)$. The series $\sum_{k \ge 1} \mu(k)/k^2$ has the sum $1/\zeta(2) = 6/\pi^2$, and the sum of its terms with $k > n$ has absolute value at most $1/n$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the book of Hardy and Wright for the average order of Euler's function and the number of terms of the Farey series, compare the statement with it, in particular whether the two ends $0/1$ and $1/1$ are counted, and give the place.

## Depends on

- [Farey set](farey-sequences/farey-finset.md)

## Proof depends on

- [Inclusive Farey length](lengths-of-farey-sequences/length-farey-seq.md)
- [Euler's totient function](../../arithmetic-functions/divisor-totient-functions/euler-s-totient-function/euler-totient.md)
- [Möbius function](../../arithmetic-functions/multiplicative-functions/mobius-and-von-mangoldt-functions/m-bius-inversion-for-arithmetic-functions/mobius-function.md)
- [Even zeta values and Bernoulli numbers](../../zeta-l-functions/riemann-zeta/zeta-even-integers-bernoulli.md)

## Sources

- G. H. Hardy and E. M. Wright, *An Introduction to the Theory of Numbers*, Oxford University Press, 1938 (not read; unverified).
