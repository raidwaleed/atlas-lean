# The finite expansion of even functions modulo $r$ in Ramanujan sums

Let $r$ be a positive integer. A function $f \colon \mathbb{Z} \to \mathbb{C}$ is called even modulo $r$ if $f(n) = f(\gcd(n, r))$ for every integer $n$, where $\gcd(0, r) = r$. For a positive integer $d$ and an integer $n$ let

$$
c_d(n) = \sum_{\substack{1 \le a \le d \\ \gcd(a, d) = 1}} e^{2 \pi i a n / d}
$$

be the Ramanujan sum of modulus $d$ at $n$. A function $f \colon \mathbb{Z} \to \mathbb{C}$ is even modulo $r$ if and only if there are complex numbers $\alpha(d)$, one for each positive divisor $d$ of $r$, such that

$$
f(n) = \sum_{d \mid r} \alpha(d)\, c_d(n) \qquad \text{for every } n \in \mathbb{Z}.
$$

In this case the numbers $\alpha(d)$ are determined by $f$, and

$$
\alpha(d) = \frac{1}{r} \sum_{e \mid r} f(r/e)\, c_e(r/d) \qquad \text{for every positive divisor } d \text{ of } r,
$$

where $e$ runs over the positive divisors of $r$.

## Expansion

The value $c_d(n)$ depends only on $\gcd(n, d)$, and for a divisor $d$ of $r$ this is determined by $\gcd(n, r)$; so every such sum is even modulo $r$. Conversely, a function $f$ that is even modulo $r$ has period $r$, so it is a combination of the functions $n \mapsto e^{2 \pi i k n / r}$ with $0 \le k < r$, with coefficients given by the finite Fourier transform of $f$. Since $f(un) = f(n)$ for every $u$ prime to $r$, the coefficients of $k$ and of $uk$ are equal. Two integers $k$ and $k'$ with the same greatest common divisor $g$ with $r$ satisfy $k' \equiv uk$ modulo $r$ for some $u$ prime to $r$, because a unit modulo $r/g$ lifts to a unit modulo $r$. So the coefficient of $k$ depends only on $\gcd(k, r)$, where $k$ is read modulo $r$ and $\gcd(0, r) = r$. The $k$ with $\gcd(k, r) = r/d$ are the products of $r/d$ with the residues prime to $d$, so their exponentials add up to $c_d$. This gives the expansion. If one groups the terms of the Fourier coefficient of $k = r/d$ in the same way, by $\gcd(n, r) = r/e$, one gets the formula for $\alpha(d)$. The coefficients are determined by $f$, because the $r$ exponentials are linearly independent and each of them occurs in exactly one $c_d$ with $d \mid r$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Cohen's article for the expansion of even functions modulo $r$, compare the statement and the formula for the coefficients with it and give the place.

## Depends on

- [Ramanujan sum](ramanujan-sum.md)

## Proof depends on

- [Ramanujan Sum mul unit](identities-for-ramanujan-sums/ramanujan-sum-mul-unit.md), for the dependence of $c_d(n)$ on $\gcd(n, d)$ alone

## Related topics

- [Periodicity of Ramanujan sums](ramanujan-sum-add-mul-modulus.md)

## Sources

- E. Cohen, "A class of arithmetical functions", *Proceedings of the National Academy of Sciences of the United States of America* 41 (1955), 939–944 (not read; unverified).
