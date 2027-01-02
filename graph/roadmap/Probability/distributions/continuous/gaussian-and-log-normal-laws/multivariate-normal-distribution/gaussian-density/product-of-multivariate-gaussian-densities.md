# Product of multivariate Gaussian densities

For $\mu, \theta \in \mathbb{R}^d$ and a symmetric positive definite real $d \times d$ matrix $S$ let

$$\mathcal N(\theta; \mu, S) = (2\pi)^{-d/2} (\det S)^{-1/2} \exp\Bigl(-\tfrac12 (\theta - \mu)^{\mathsf T} S^{-1} (\theta - \mu)\Bigr)$$

be the density of the Gaussian law with mean $\mu$ and covariance matrix $S$.

**Theorem.** Let $s$ be a nonempty finite set, and for $i \in s$ let $\mu_i \in \mathbb{R}^d$ and let $Q_i$ be a symmetric positive definite real $d \times d$ matrix. Put

$$B = \Bigl(\sum_{i \in s} Q_i^{-1}\Bigr)^{-1}, \qquad a = B \sum_{i \in s} Q_i^{-1} \mu_i.$$

Then there is a constant $K > 0$ such that for every $\theta \in \mathbb{R}^d$

$$\prod_{i \in s} \mathcal N(\theta; \mu_i, Q_i) = K\, \mathcal N(\theta; a, B).$$

See [Gaussian posterior estimate of piecewise approximate Bayesian computation](../../../../../../Biology/systems-biology/parameter-estimation-for-dynamic-models/piecewise-approximate-bayesian-computation/gaussian-posterior-estimate-of-piecewise-abc.md) for a use of this rule.

## Remarks

The source's claims beyond the statement above. In piecewise approximate Bayesian computation each factor can be estimated by the Gaussian density with the mean $\mu_i$ and the covariance matrix $Q_i$ of its accepted draws. If these matrices are positive definite, the product of the estimates is proportional to $\mathcal N(\cdot\,; a, B)$.

Let $\varphi$ be a probability density on $\mathbb{R}^d$ with finite second moments. Among the Gaussian densities $N$, the one with the mean and the covariance matrix of $\varphi$ has the least Kullback–Leibler divergence $\int \varphi \log(\varphi/N)$. The normalised product of these best approximations of several densities need not be the best Gaussian approximation of the normalised product of the densities. This motivates kernel estimates of the factors.

For an empty family the product is the constant $1$. In dimension $d = 0$ this is the Gaussian density on $\mathbb{R}^0$; for $d \ge 1$ it is not a multiple of a Gaussian density. This case is derived here.

## Proof sketch

A sum of symmetric positive definite matrices is symmetric positive definite, and so is the inverse of such a matrix; hence $B$ is well defined and positive definite. In $\theta$,

$$\sum_{i \in s} (\theta - \mu_i)^{\mathsf T} Q_i^{-1} (\theta - \mu_i) = \theta^{\mathsf T} B^{-1} \theta - 2\,\theta^{\mathsf T} B^{-1} a + \text{const} = (\theta - a)^{\mathsf T} B^{-1} (\theta - a) + \text{const}.$$

Multiplying by $-\tfrac12$ and taking the exponential gives the theorem.

## Sources

- S. R. White, T. Kypraios, S. P. Preston, "Piecewise Approximate Bayesian Computation: fast inference for discretely observed Markov models using a factorised posterior distribution", Statistics and Computing (2015), Section 2, Eqs. (6)–(9), <https://doi.org/10.1007/s11222-013-9432-2>, PMCID PMC4470364.
