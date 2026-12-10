# Eigen-rotation of the linear mixed model and its likelihood

Let $y \in \mathbb{R}^n$ be phenotypes, $W \in \mathbb{R}^{n \times c}$ covariates (including an intercept), $x \in \mathbb{R}^n$ the genotypes of the SNP under test, and $K$ a known symmetric positive semidefinite $n \times n$ relatedness matrix. The linear mixed model is

$$y = W\alpha + x\beta + u + \varepsilon, \qquad u \sim \mathcal{N}_n(0, \lambda\tau^{-1} K), \qquad \varepsilon \sim \mathcal{N}_n(0, \tau^{-1} I_n),$$

with $u$ and $\varepsilon$ independent, residual precision $\tau > 0$ and variance ratio $\lambda \ge 0$. Write the eigendecomposition $K = U D U^{\top}$ with $U$ orthogonal and $D = \operatorname{diag}(d_1, \dots, d_n)$, and put $\tilde y = U^{\top} y$, $\tilde W = U^{\top} W$, $\tilde x = U^{\top} x$.

**Proposition (rotation; Zhou and Stephens 2012).** The rotated data satisfy $\tilde y = \tilde W\alpha + \tilde x \beta + \tilde e$ with $\tilde e \sim \mathcal{N}_n\big(0, \tau^{-1}(\lambda D + I_n)\big)$, a diagonal covariance. Hence the log-likelihood is

$$\ell(\lambda, \alpha, \beta, \tau) = \frac n2 \log\frac{\tau}{2\pi} - \frac12 \sum_{i=1}^{n} \log(\lambda d_i + 1) - \frac\tau2 \sum_{i=1}^{n} \frac{(\tilde y_i - \tilde W_{i\cdot}\alpha - \tilde x_i\beta)^2}{\lambda d_i + 1}.$$

Assume $[W\ x]$ has full column rank and $y \notin \operatorname{col}[W\ x]$. For fixed $\lambda$, the maximizers $(\hat\alpha, \hat\beta)$ are the weighted least-squares estimates with weights $(\lambda d_i + 1)^{-1}$, and $\hat\tau^{-1} = \mathrm{RSS}_w(\lambda)/n$ is the weighted mean squared residual. The nondegeneracy condition is needed: since all weights are positive, $\mathrm{RSS}_w(\lambda) = 0$ for some (equivalently every) $\lambda$ exactly when $y \in \operatorname{col}[W\ x]$, and then $\ell \to \infty$ as $\tau \to \infty$, so no maximizer $\hat\tau$ exists.

## Depends on

- [Orthonormal error contrasts rotate to diagonalize a symmetric matrix](../../greml-and-haseman-elston-estimation-of-snp-herit/exists-is-spectral-contrast.md)
- [Generalized least-squares estimator](../bolt-lmm-mixed-model-association/gls.md)
- [Variance components of the linear mixed model](../bolt-lmm-mixed-model-association/model.md)

## Expansion

The marginal covariance of $y$ is $\tau^{-1}(\lambda K + I_n) = \tau^{-1} U(\lambda D + I_n)U^{\top}$, and an orthogonal change of coordinates preserves Gaussianity and the determinant of the covariance, which in the rotated coordinates is $\tau^{-n}\prod_i (\lambda d_i + 1)$. This gives the displayed likelihood. Because the rotation $U$ depends only on $K$, not on the tested SNP or on $\lambda$, it is computed once; the per-SNP work reduces to rotating the new column $x$ and solving a diagonal-weighted least-squares problem for each trial $\lambda$. This is what makes exact per-SNP variance-component re-estimation, rather than fixing $\lambda$ at its null value as in approximate methods, affordable genome-wide.

## Remarks

The source's claims beyond the statement above. Zhou and Stephens (2012), Results: their method needs a single eigendecomposition of the relatedness matrix, done at the start, at a computational cost of $O(n^3)$. Where EMMA needs a further, expensive eigendecomposition for each SNP tested, the method in effect needs only one product of a matrix and a vector, at a cost of $O(n^2)$. In the optimization that follows, as in EMMA, each iteration takes only cheap operations, of complexity $O(n)$, to evaluate both the first and the second derivatives of the target functions.

Zhou and Stephens (2012), Table 1 gives the time complexity of GEMMA as $O(mn^2 + cn^2 + pn^2 + pt_2c^2n)$, for $n$ individuals, $m$ strains, $p$ markers, $c$ covariates and $t_2$ Newton iterations. According to its footnote a, the complexities presuppose the usual genome-wide relatedness matrix, whose rank is $n$. The footnote adds that the first terms are in fact $n^3$ in the current implementation of the various methods, EMMA excepted, and that it would be simple in principle to turn them into $mn^2$.

Zhou and Stephens (2012), Introduction: the authors put forward a new method for exact calculations that is more efficient and whose results agree numerically with those of EMMA, that is, exact statistics of the Wald test or the likelihood ratio test. The comparison is with the methods known when the paper was submitted. Of these, the authors call the algorithm implemented in the software Efficient Mixed Model Association (EMMA) the most efficient one for computing association test statistics that are exact in effect, of either the Wald test or the likelihood ratio test.

For fixed $\lambda$, the profile log-likelihood and the REML criterion, each with its first and second derivatives, cost $O(nc^2)$ per evaluation, which is linear in $n$ for fixed $c$. Exact means here that $\lambda$ is estimated again for each tested SNP instead of being fixed at its estimate under the null model. It does not certify that the search finds the global maximum over $\lambda$, because the profile (or REML) criterion in $\lambda$ need not be concave. The GEMMA implementation searches $\lambda \in [10^{-5}, 10^{5}]$ on 10 equally spaced log-scale regions and runs a local optimizer (Brent's method, then Newton–Raphson) in each region where the first derivative changes sign (GEMMA user manual, Section 4.6.2). The statistics are exact given the maximizing $\lambda$; the remaining error is only that of this one-dimensional search.

For each SNP the Wald and likelihood-ratio tests test $H_0 : \beta = 0$, with $\lambda$ re-estimated for that SNP. With $t$ iterations per SNP the stated costs total $O(n^3 + pn^2 + ptc^2n)$, since $c \le n$.

## Sources

- X. Zhou and M. Stephens, "Genome-wide efficient mixed-model analysis for association studies", Nature Genetics 44 (2012), 821–824, <https://doi.org/10.1038/ng.2310>. The Introduction, the Results and Table 1 are cited from the author manuscript, PMC3386377.
- GEMMA user manual (genetics-statistics/GEMMA, `doc/manual.pdf`), Section 4.6.2 "Detailed Information" (evaluation interval and region search for $\lambda$), <https://github.com/genetics-statistics/GEMMA>.
