# Generalized gamma convolutions are infinitely divisible

Let $a \ge 0$ be a real number, and let $U$ be a Borel measure on $(0, \infty)$ with

$$
\int_{(0,\infty)} \log\Bigl( 1 + \frac{1}{t} \Bigr)\, U(dt) < \infty .
$$

Then $\int_{(0,\infty)} \log(1 + u/t)\, U(dt)$ is finite for every real $u \ge 0$, and there is exactly one Borel probability measure $\mu$ on $[0, \infty)$ such that

$$
\int_{[0,\infty)} e^{-ux}\, \mu(dx) = \exp\Bigl( -a u - \int_{(0,\infty)} \log\Bigl( 1 + \frac{u}{t} \Bigr)\, U(dt) \Bigr) \qquad \text{for every real } u \ge 0 .
$$

The measures $\mu$ that arise in this way, for some such $a$ and $U$, are called generalized gamma convolutions. Each of them is [infinitely divisible](../infinitely-divisible-distributions/is-infinitely-divisible.md) as a measure on $[0, \infty)$, and hence also when it is regarded as a measure on $\mathbb{R}$.

## Remarks

If $U$ is a finite sum of point masses $w_j > 0$ at points $t_j > 0$, then $\mu$ is the law of $a$ plus a sum of independent random variables, one for each $j$, that have the gamma law with shape $w_j$ and rate $t_j$. This is not part of the statement.

See [Thorin's theorem on infinite divisibility of the lognormal law](thorin-lognormal-is-infinitely-divisible.md) for the lognormal laws as generalized gamma convolutions.

## Expansion

*Finite integrals and uniqueness.* For $u \ge 0$ and $t > 0$ Bernoulli's inequality gives $\log(1 + u/t) \le \max(1, u) \log(1 + 1/t)$. A finite measure on $[0, \infty)$ is determined by its [Laplace transform](../../../Analysis/harmonic-analysis/integral-transforms/laplace-transform/laplace-transforms-at-the-nonnegative-integers/laplace-values-at-integers-determine-finite-measures.md).

*Existence.* The gamma law with shape $w > 0$ and rate $r > 0$ has the Laplace transform $u \mapsto (1 + u/r)^{-w}$ for $u \ge 0$ and the characteristic function $s \mapsto \exp(-w \operatorname{Log}(1 - is/r))$ for real $s$, with the principal logarithm. So the case where $U$ is a finite sum of point masses is that of the remark.

In general, let $k \ge 1$ be an integer. The measure $U$ is finite on $(1/k, k]$. For $t > 0$ let $r_k(t)$ be the least number of the form $(1 + 1/k)^j$, $j$ an integer, with $r_k(t) \ge t$; then $t \le r_k(t) < (1 + 1/k) t$. The image under $r_k$ of the restriction of $U$ to $(1/k, k]$ is a finite sum of point masses. Let $\mu_k$ be the probability measure for it and $a$. For real $s$ there is a constant $C_s$, which does not decrease when $|s|$ increases, with $|\operatorname{Log}(1 - is/r)| \le C_s \log(1 + 1/r)$ for all $r > 0$, and $\log(1 + 1/r_k(t)) \le \log(1 + 1/t)$. By dominated convergence the characteristic function of $\mu_k$ at $s$ converges, as $k \to \infty$, to

$$
\exp\Bigl( i a s - \int_{(0,\infty)} \operatorname{Log}\Bigl( 1 - \frac{is}{t} \Bigr)\, U(dt) \Bigr),
$$

and this is continuous at $s = 0$, again by dominated convergence. By [Lévy's continuity theorem](../../characteristic-functions/levy-continuity-theorem/levy-continuity-of-char-fun.md) the measures $\mu_k$ converge weakly to a probability measure $\mu$ on $\mathbb{R}$. As $[0, \infty)$ is closed, $\mu([0, \infty)) = 1$. For $u \ge 0$ the function $x \mapsto e^{-u \max(x, 0)}$ is bounded and continuous, so the Laplace transform of $\mu$ at $u$ is the limit of those of $\mu_k$, which is the right-hand side above by dominated convergence.

*Infinite divisibility.* For an integer $n \ge 1$ the measure for $a/n$ and $U/n$ has an $n$-fold convolution power with the Laplace transform of $\mu$, so this power is $\mu$.

This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Bondesson's book for the definition of generalized gamma convolutions and for their infinite divisibility, compare the statement with it and give the place.

## Depends on

- [Infinitely divisible measures](../infinitely-divisible-distributions/is-infinitely-divisible.md)

## Proof depends on

- [Laplace transforms at the nonnegative integers determine a finite measure on the half-line](../../../Analysis/harmonic-analysis/integral-transforms/laplace-transform/laplace-transforms-at-the-nonnegative-integers/laplace-values-at-integers-determine-finite-measures.md)
- [Laplace transform of the gamma density](../../distributions/continuous/gamma-and-chi-square-laws/gamma-distribution/gamma-mgf/lintegral-gamma-pdf-mul-exp.md)
- [Lévy's continuity theorem](../../characteristic-functions/levy-continuity-theorem/levy-continuity-of-char-fun.md)

## Sources

- L. Bondesson, Generalized Gamma Convolutions and Related Classes of Distributions and Densities, Lecture Notes in Statistics 76, Springer (1992) (not read; unverified).
