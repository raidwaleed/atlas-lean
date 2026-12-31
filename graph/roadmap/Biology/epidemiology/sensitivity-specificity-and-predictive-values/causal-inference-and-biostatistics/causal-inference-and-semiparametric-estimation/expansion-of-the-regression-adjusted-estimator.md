# Expansion of the regression-adjusted estimator

In a completely randomized experiment with many covariates, this page asks how far the regression-adjusted estimator of the average treatment effect is from the difference in means of the potential residuals, and how large the remainder is in terms of the number of covariates and the maximum leverage.

**Setting (finite-population randomization model).** Units $i = 1,\dots,n$ have fixed potential outcomes $Y_i(1), Y_i(0)$ and covariates $x_i \in \mathbb R^p$; the covariate matrix $X = (x_1,\dots,x_n)^\top$ is centered ($\mathbf 1^\top X = 0$) with rank $p$. A completely random set $T_1$ of $n_1$ units is treated ([complete randomization](../../../../../Probability/nonparametric-survival/potential-outcomes-and-causal-identification/rand-exp.md)), the other $n_0 = n - n_1$ units ($T_0$) are controls, with $0 < n_1 < n$, and the only randomness is the treatment assignment; asymptotic statements are along a sequence of such experiments with $n \to \infty$. The target is the [average treatment effect](../../../../../Probability/nonparametric-survival/potential-outcomes-and-causal-identification/ate.md) $\tau = n^{-1}\sum_i\{Y_i(1) - Y_i(0)\} = \mu_1 - \mu_0$.

Let $(\mu_t, \beta_t) = \big(n^{-1}\sum_i Y_i(t),\ (X^\top X)^{-1}X^\top Y(t)\big)$ be the population least-squares coefficients of $Y(t)$ on $(\mathbf 1, X)$, $e(t) = Y(t) - \mu_t\mathbf 1 - X\beta_t$ the potential residuals with entries $e_i(t)$, $H = X(X^\top X)^{-1}X^\top$ with diagonal entries $H_{ii}$ (the leverages) and $\kappa = \max_i H_{ii} \in [p/n, 1]$ the maximum leverage. Let $E_2 = n^{-1}\max\{\|e(0)\|_2^2, \|e(1)\|_2^2\}$.

**Estimator.** For $t \in \{0,1\}$ regress the observed outcomes of arm $t$ on $(1, X_t)$, where $X_t$ is the submatrix of the rows of $X$ with indices in $T_t$, with intercept $\hat\mu_t$ from any least-squares fit; set $\hat\tau_{\mathrm{adj}} = \hat\mu_1 - \hat\mu_0$ (equivalent to the treatment coefficient in the fully interacted regression of Lin). The asymptotic variance is

$$\sigma_n^2 = n_1^{-1}\sum_{i=1}^n e_i^2(1) + n_0^{-1}\sum_{i=1}^n e_i^2(0) - n^{-1}\sum_{i=1}^n\{e_i(1) - e_i(0)\}^2 .$$

**Assumptions.** (A1) $n/n_1 = O(1)$, $n/n_0 = O(1)$; (A2) $\kappa\log p = o(1)$. The number of covariates satisfies $p \ge 2$ eventually, as the source's derivation of $\kappa = o(1)$ in display (17) uses.

**Theorem.** Under (A1)–(A2), with $\hat\tau_e = n_1^{-1}\sum_{i\in T_1}e_i(1) - n_0^{-1}\sum_{i\in T_0}e_i(0)$ (mean $0$; with $\sigma_n^2$ as defined above its exact variance is $\sigma_n^2/(n-1)$, by Neyman's formula with population variances of divisor $n - 1$, and $\sigma_n^2/n$ asymptotically) and $\Delta = \max_t |n^{-1}\sum_i e_i(t)H_{ii}|$,

$$\hat\tau_{\mathrm{adj}} - \tau = \hat\tau_e + O_P\Big(\Delta + \big[E_2(\kappa^2 p\log p + \kappa)/n\big]^{1/2}\Big).$$


## Depends on

- [Expectation of a statistic under complete randomization](../../../../../Probability/nonparametric-survival/potential-outcomes-and-causal-identification/rand-exp.md)
- [Finite-population average treatment effect](../../../../../Probability/nonparametric-survival/potential-outcomes-and-causal-identification/ate.md)

## Proof depends on

- [Variance of the difference in means under complete randomization](../../../../../Probability/nonparametric-survival/potential-outcomes-and-causal-identification/rand-exp-sq-diff-in-means-sub-ate.md)

## Sources

- Lihua Lei and Peng Ding, "Regression adjustment in completely randomized experiments with a diverging number of covariates", Biometrika (2020), <https://doi.org/10.1093/biomet/asaa103>. arXiv:1806.07585; numbering as in arXiv:1806.07585v3: Section 2 (Eqs. (1)–(11)); Assumptions 1–2 and display (17) (Section 3.1); Theorem 3.1 and Corollary 3.1 (Eq. (21)).
