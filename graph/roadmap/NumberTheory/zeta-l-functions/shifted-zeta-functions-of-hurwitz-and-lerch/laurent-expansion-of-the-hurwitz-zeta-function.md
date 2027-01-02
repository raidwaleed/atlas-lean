# Laurent expansion of the Hurwitz zeta function at one

Let $a > 0$ be a real number, and let $\zeta(s, a)$ be the Hurwitz zeta function: it is $\sum_{k \ge 0} (k + a)^{-s}$ for $\operatorname{Re} s > 1$, and it is continued meromorphically to $\mathbb{C}$, where its only pole is at $s = 1$. For every integer $n \ge 0$ the limit

$$
\gamma_n(a) = \lim_{N \to \infty} \Biggl( \sum_{k=0}^{N} \frac{(\log(k + a))^n}{k + a} - \frac{(\log(N + a))^{n+1}}{n + 1} \Biggr)
$$

exists, where a power with exponent $0$ is $1$, also for the base $0$. For every complex number $s \ne 1$

$$
\zeta(s, a) = \frac{1}{s - 1} + \sum_{n=0}^{\infty} \frac{(-1)^n}{n!}\, \gamma_n(a)\, (s - 1)^n ,
$$

and the series converges absolutely. The numbers $\gamma_n(a)$ are called the generalised Stieltjes constants.

## Expansion

For $k \ge 0$ let $h_k(s)$ be $(k + a)^{-s}$ minus the integral of $(x + a)^{-s}$ over $k \le x \le k + 1$. The absolute value of $h_k(s)$ is at most $|s| (k + a)^{-\operatorname{Re} s - 1}$ for $\operatorname{Re} s > 0$. So $\sum_k h_k(s)$ converges locally uniformly to a holomorphic function for $\operatorname{Re} s > 0$, and there $\zeta(s, a) - \frac{1}{s-1}$ is the sum of this function and $(a^{1-s} - 1)/(s - 1)$. The $n$-th derivative at $s = 1$ can be taken term by term. The $n$-th derivative at $1$ of the sum of $(a^{1-s} - 1)/(s - 1)$, with its removable singularity filled in, and of $h_0(s) + \dots + h_N(s)$ is $(-1)^n$ times the expression in the definition of $\gamma_n(a)$ with $\log(N + 1 + a)$ in place of $\log(N + a)$, and this change of the expression tends to $0$ as $N \to \infty$. As $\zeta(s, a) - \frac{1}{s-1}$ is entire, its Taylor series at $1$ converges in the whole plane. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Berndt's article for the Laurent expansion of the Hurwitz zeta function at $s = 1$, compare the statement and the sign and the factorial in the coefficients with it and give the place.

## Depends on

- [Lerch's formula for the Hurwitz zeta function at $s = 0$](../dirichlet-l-functions/lerch-formula-hurwitz-zeta.md), for the Hurwitz zeta function and its continuation

## Proof depends on

- [A dominated series of holomorphic functions is holomorphic](../../../Analysis/complex-analysis/cauchy-theory/holomorphic-sum-of-dominated-series.md)

## Related topics

- [Laurent expansion of $\zeta$ at $s = 1$](../riemann-zeta/stieltjes-constants/ramanujan-part1-ch7-entry13-bernoullirec.md)

## Sources

- B. C. Berndt, "On the Hurwitz zeta-function", *Rocky Mountain Journal of Mathematics* 2 (1972), 151–157 (not read; unverified).
