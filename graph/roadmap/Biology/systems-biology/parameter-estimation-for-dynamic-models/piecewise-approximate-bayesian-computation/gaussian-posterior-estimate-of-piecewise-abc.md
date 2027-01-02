# Gaussian posterior estimate of piecewise approximate Bayesian computation

For $\mu, \theta \in \mathbb{R}^d$ and a symmetric positive definite real $d \times d$ matrix $S$ let

$$\mathcal N(\theta; \mu, S) = (2\pi)^{-d/2} (\det S)^{-1/2} \exp\Bigl(-\tfrac12 (\theta - \mu)^{\mathsf T} S^{-1} (\theta - \mu)\Bigr)$$

be the density of the Gaussian law with mean $\mu$ and covariance matrix $S$. Let $n \ge 0$ be an integer, let $\mu_{pri} \in \mathbb{R}^d$ and let $\Sigma_{pri}$ be a symmetric positive definite real $d \times d$ matrix. For $2 \le i \le n$ let $\hat\mu_i \in \mathbb{R}^d$ and let $Q_i$ be a symmetric positive definite real $d \times d$ matrix. Put

$$B = \Bigl(\sum_{i=2}^n Q_i^{-1}\Bigr)^{-1}, \qquad a = B \sum_{i=2}^n Q_i^{-1} \hat\mu_i, \qquad P = B^{-1} - (n-2)\,\Sigma_{pri}^{-1},$$

where the inverse of a singular matrix is read as $0$, so that $B = 0$ and $B^{-1} = 0$ for $n \le 1$.

**Theorem.** Suppose that $P$ is positive definite, and put

$$g(\theta) = \mathcal N(\theta; \mu_{pri}, \Sigma_{pri})^{2-n} \prod_{i=2}^n \mathcal N(\theta; \hat\mu_i, Q_i), \qquad \mu = P^{-1}\bigl(B^{-1} a - (n-2)\,\Sigma_{pri}^{-1} \mu_{pri}\bigr).$$

Then for every $\theta \in \mathbb{R}^d$

$$\frac{g(\theta)}{\int_{\mathbb{R}^d} g(\vartheta)\, d\vartheta} = \mathcal N(\theta; \mu, P^{-1}).$$

See [Piecewise ABC factorisation of the posterior of a discretely observed Markov model](piecewise-abc-factorisation-of-the-posterior-of-a-markov-model.md) for the power $2 - n$ of the prior density, and [Product of multivariate Gaussian densities](../../../../Probability/distributions/continuous/gaussian-and-log-normal-laws/multivariate-normal-distribution/gaussian-density/product-of-multivariate-gaussian-densities.md) for the product of the Gaussian factors.

## Remarks

The source's claims beyond the statement above. In piecewise approximate Bayesian computation let $\hat\mu_i$ and $Q_i$ be the mean and the covariance matrix of the accepted draws for the transition from $x_{i-1}$ to $x_i$. If each factor is estimated by the Gaussian density $\mathcal N(\cdot\,; \hat\mu_i, Q_i)$ and the prior is Gaussian, then the estimate of the posterior is Gaussian with precision matrix $P$ and mean $\mu$, provided that the $Q_i$ and $P$ are positive definite.

## Proof sketch

For $n \ge 2$ the exponents of the factors add up to $-\tfrac12$ times

$$\theta^{\mathsf T} B^{-1} \theta - 2\,\theta^{\mathsf T} B^{-1} a - (n-2)\bigl(\theta^{\mathsf T} \Sigma_{pri}^{-1} \theta - 2\,\theta^{\mathsf T} \Sigma_{pri}^{-1} \mu_{pri}\bigr) + \text{const} = \theta^{\mathsf T} P \theta - 2\,\theta^{\mathsf T} P \mu + \text{const}.$$

For $n \le 1$ there are no factors with index $i \ge 2$, and the same formula holds with $B^{-1} = 0$. Since $P$ is positive definite, completing the square gives $(\theta - \mu)^{\mathsf T} P (\theta - \mu) + \text{const}$. So $g$ is a positive constant times $\mathcal N(\cdot\,; \mu, P^{-1})$, whose integral is $1$.

## Sources

- S. R. White, T. Kypraios, S. P. Preston, "Piecewise Approximate Bayesian Computation: fast inference for discretely observed Markov models using a factorised posterior distribution", Statistics and Computing (2015), Section 2, Eqs. (6)–(11) and (19)–(21), <https://doi.org/10.1007/s11222-013-9432-2>, PMCID PMC4470364.
