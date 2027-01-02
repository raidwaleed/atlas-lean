# Order and type of the Mittag-Leffler function $E_{\alpha,\beta}$

Let $\alpha, \beta \in \mathbb C$ with $a = \operatorname{Re} \alpha > 0$, and put

$$
E_{\alpha,\beta}(z) = \sum_{k=0}^{\infty} \frac{z^k}{\Gamma(\alpha k + \beta)} ,
$$

where $1/\Gamma$ is the entire function that is $0$ at $0, -1, -2, \dots$ Let $\theta \in (-\pi/2, \pi/2)$ be the principal argument of $\alpha$, and for $r > 0$ let $M(r)$ be the maximum of $|E_{\alpha,\beta}(z)|$ over $|z| \le r$.

Then the series converges for every $z \in \mathbb C$, the function $E_{\alpha,\beta}$ is entire and not identically zero, and

$$
\lim_{r \to \infty} \frac{\log M(r)}{r^{1/a}} = \sigma , \qquad \sigma = e^{\theta \tan \theta} \cos \theta > 0 .
$$

So $E_{\alpha,\beta}$ has order $1/\operatorname{Re} \alpha$ and type $\sigma$, where the order is $\rho = \limsup_{r \to \infty} \log \log M(r) / \log r$ and the type is $\limsup_{r \to \infty} r^{-\rho} \log M(r)$. For real $\alpha > 0$ the order is $1/\alpha$ and the type is $1$.

## Expansion

Write $c_k = 1/\Gamma(\alpha k + \beta)$ and let $\operatorname{Log}$ be the principal logarithm.

*Step 1: the coefficients.* Put $s_k = \alpha k + \beta - 1$. As $k \to \infty$, $|s_k| \to \infty$ and $\operatorname{Re} s_k \to \infty$, so for all large $k$ the argument of $s_k$ is in $(-\pi/2, \pi/2)$, and $\operatorname{Log} s_k = \log k + \operatorname{Log} \alpha + O(1/k)$. Stirling's formula for $\Gamma(s_k + 1)$ in this sector gives

$$
\log |\Gamma(\alpha k + \beta)| = \operatorname{Re} \bigl( (s_k + \tfrac12) \operatorname{Log} s_k - s_k \bigr) + O(1) = a k \log k + k \operatorname{Re}(\alpha \operatorname{Log} \alpha) - a k + O(\log k) .
$$

Here $\operatorname{Re}(\alpha \operatorname{Log} \alpha) = a \log |\alpha| - \theta |\alpha| \sin \theta = a (\log |\alpha| - \theta \tan \theta)$, since $a = |\alpha| \cos \theta$, and $\sigma = (a/|\alpha|) e^{\theta \tan \theta}$. Hence

$$
\log |c_k| = a k \log \frac{e \sigma}{a k} + O(\log k) \qquad (k \to \infty) .
$$

Let $0 < s < \sigma < t$. Since $\log k = o(k)$, there is an integer $k_0 \ge 1$ such that

$$
\Bigl( \frac{e s}{a k} \Bigr)^{a k} \le |c_k| \le \Bigl( \frac{e t}{a k} \Bigr)^{a k} \qquad (k \ge k_0) .
$$

So $|c_k|^{1/k} \to 0$, the series converges for every $z$, and $E_{\alpha,\beta}$ is entire. It is not identically zero, since $c_k \ne 0$ for $k \ge k_0$.

*Step 2: the upper bound.* Let $x = t r^{1/a}$. For $k \ge k_0$ we have $|c_k| r^k \le (e x / (a k))^{a k}$. For fixed $x > 0$ the function $y \mapsto (e x / y)^y$ on $(0, \infty)$ has its maximum $e^x$ at $y = x$. So $|c_k| r^k \le e^x$ for the integers $k \ge k_0$ with $a k < 2 e x$, and there are at most $2 e x / a$ of them. For $a k \ge 2 e x$ and $k \ge k_0$ we have $|c_k| r^k \le 2^{-a k}$. Hence

$$
M(r) \le \sum_{k < k_0} |c_k| r^k + \frac{2 e x}{a} e^x + \frac{1}{1 - 2^{-a}} ,
$$

and $\limsup_{r \to \infty} r^{-1/a} \log M(r) \le t$.

*Step 3: the lower bound.* Cauchy's estimate gives $|c_k| r^k \le M(r)$ for all $k \ge 0$ and $r > 0$. Let $x = s r^{1/a}$ and let $k$ be the largest integer with $a k \le x$. For all large $r$ we have $k \ge k_0$, and then $y = a k$ satisfies $x - a < y \le x$, so

$$
M(r) \ge |c_k| r^k \ge \Bigl( \frac{e x}{y} \Bigr)^{y} \ge e^{y} \ge e^{x - a} .
$$

Hence $\liminf_{r \to \infty} r^{-1/a} \log M(r) \ge s$. Now let $s$ and $t$ tend to $\sigma$. Since $\sigma > 0$, the limit also gives $\log \log M(r) / \log r \to 1/a$.

This is the proof, and it is not part of the statement.

- Source-check: look in the book of Gorenflo, Kilbas, Mainardi and Rogosin for the order and the type of the Mittag-Leffler functions, compare the statement with it for real and for nonreal $\alpha$, and give the place.

## Depends on

- [The reciprocal Gamma function is entire](../../gamma-function/reciprocal-gamma-entire.md)

## Proof depends on

- [Stirling expansion in a complex sector](../../../../Combinatorics/elementary-enumeration/analytic-combinatorics/singularity-analysis/transfer-theorems/sectorial-stirling-expansion.md), here with $J = 0$
- [The sum of a power series is analytic on its ball of convergence](../../../sequences-and-series/power-series/sum-analytic-on-ball-of-convergence.md)
- [Cauchy's estimate for derivatives](../../../complex-analysis/cauchy-theory/cauchy-integral-theorem-and-formula/cauchy-estimate-for-derivatives.md), at the centre $0$

## Sources

- R. Gorenflo, A. A. Kilbas, F. Mainardi and S. V. Rogosin, *Mittag-Leffler Functions, Related Topics and Applications*, Springer, 2014 (not read; unverified).
