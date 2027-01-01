# Kernel density estimates of the factors in piecewise approximate Bayesian computation

**Setting.** As on the page [Implied likelihood of piecewise approximate Bayesian computation](implied-likelihood-of-piecewise-abc.md), let $\varphi_2^\varepsilon, \dots, \varphi_n^\varepsilon$ with $n \ge 1$ be the factors that piecewise approximate Bayesian computation samples, here probability densities on $\mathbb{R}^d$. For $2 \le i \le n$ let $\theta_{i,1}, \dots, \theta_{i,m}$ be independent draws from $\varphi_i^\varepsilon$, and let the draws for different $i$ be independent. Let $Q_i$ be the sample covariance matrix of the draws for $i$, let $q > 0$ be fixed, and, when every $Q_i$ is defined and positive definite, put

$$H_i = q\, m^{-2/(d+4)}\, Q_i, \qquad \hat\varphi_i(\theta) = \frac1m \sum_{j=1}^m \mathcal N(\theta; \theta_{i,j}, H_i),$$

where $\mathcal N(\cdot\,; \mu, H)$ is the Gaussian density with mean $\mu$ and covariance matrix $H$. This is the Gaussian kernel density estimate of $\varphi_i^\varepsilon$ with the bandwidth matrix $H_i$.

**Statement.** White, Kypraios and Preston state that, under regularity conditions on each $\varphi_i^\varepsilon$, the bias, the variance and the mean integrated squared error of $\prod_{i=2}^n \hat\varphi_i$ as an estimator of $\prod_{i=2}^n \varphi_i^\varepsilon$ are $o(1)$ as $m \to \infty$ with $n$ fixed. For $n = 1$ there is no factor, both products are $1$, and the three errors are $0$.

## Depends on

- [Implied likelihood of piecewise approximate Bayesian computation](implied-likelihood-of-piecewise-abc.md), for the factors $\varphi_i^\varepsilon$

## Proof depends on

None.

## Expansion

- Source check: compare the estimate, its bandwidth and the claim with Section 2, Eqs. (12)–(16), of the article cited below.

The claim is made under the regularity conditions of Wand and Jones (1995), which are not listed here. A precise statement has to name

- the smoothness and the integrability of $\varphi_i^\varepsilon$ and of its derivatives;
- the sense of the bias and the variance: at a fixed $\theta$, or uniformly in $\theta$;
- the treatment of draws for which some $Q_i$ is singular or not defined, as for $m = 1$ and $d \ge 1$, and the dependence of $H_i$ on the draws;
- conditions under which the mean integrated squared error of the product is finite and tends to $0$.

## Sources

- S. R. White, T. Kypraios, S. P. Preston, "Piecewise Approximate Bayesian Computation: fast inference for discretely observed Markov models using a factorised posterior distribution", Statistics and Computing (2015), Section 2, Eqs. (12)–(16), <https://doi.org/10.1007/s11222-013-9432-2>, PMCID PMC4470364 (not read; unverified).
