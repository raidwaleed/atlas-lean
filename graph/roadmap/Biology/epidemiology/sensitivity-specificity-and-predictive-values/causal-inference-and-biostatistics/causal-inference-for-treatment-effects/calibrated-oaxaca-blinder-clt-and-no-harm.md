# Calibrated Oaxaca-Blinder CLT and no-harm

This page asks how the linearly calibrated generalized Oaxaca-Blinder estimator behaves in large completely randomized experiments: what its limiting distribution is, and how its precision compares with the plain treated-minus-control difference in means.

Work in the completely randomized experiment and notation of the [generalized Oaxaca-Blinder estimator](generalized-oaxaca-blinder-estimator.md). There are $N$ units. Unit $i$ has covariates $x_i$ and potential outcomes $y_i(0), y_i(1)$, and $Z_i \in \{0,1\}$ is its treatment indicator. Exactly $n_1$ units are treated and $n_0 = N - n_1$ are controls. The assignment $Z = (Z_1, \dots, Z_N)$ is uniform over all such assignments, and only $y_i(Z_i)$ is observed. The sample average treatment effect is $\tau_{\mathrm{SATE}} = N^{-1}\sum_i\{y_i(1) - y_i(0)\}$, and the difference in means is $\hat\tau_{\mathrm{unadj}} = n_1^{-1}\sum_i Z_iy_i(Z_i) - n_0^{-1}\sum_i(1-Z_i)y_i(Z_i)$. The generalized Oaxaca-Blinder estimator built from predictors $f_0, f_1$ imputes $\hat y_i(z) = y_i(z)$ if $Z_i = z$ and $\hat y_i(z) = f_z(x_i)$ otherwise. It equals $N^{-1}\sum_i\{\hat y_i(1) - \hat y_i(0)\}$. Let $\hat\mu_0, \hat\mu_1$ be arbitrary (possibly misspecified, nonlinear) predictors fitted on the data.

**Linear calibration.** Form the pseudo-features $\tilde x_i = (\hat\mu_0(x_i), \hat\mu_1(x_i))^{\top}$. For each arm $z \in \{0,1\}$, regress observed outcomes on $\tilde x_i$ with an intercept, using only units with $Z_i = z$:

$$(\hat\alpha_z, \hat\beta_{z,0}, \hat\beta_{z,1}) \in \arg\min\sum_{i:Z_i = z}\{y_i(z) - \alpha_z - \beta_{z,0}\hat\mu_0(x_i) - \beta_{z,1}\hat\mu_1(x_i)\}^2.$$

Set $\hat\mu_{\mathrm{OLS},z}(x_i) = \hat\alpha_z + \hat\beta_{z,0}\hat\mu_0(x_i) + \hat\beta_{z,1}\hat\mu_1(x_i)$, and let $\hat\tau_{\mathrm{cal}}$ be the generalized Oaxaca-Blinder estimator built from $\hat\mu_{\mathrm{OLS},0}, \hat\mu_{\mathrm{OLS},1}$. Equivalently, $\hat\tau_{\mathrm{cal}}$ is Lin's interacted regression-adjusted estimator with covariates $\tilde x_i$.

**Conditions.** Assume nonvanishing allocation fractions $n_z/N \to p_z \in (0, 1)$. Assume also that there are fixed functions $\dot\mu_0, \dot\mu_1$ (they need not describe any true relation between outcomes and covariates) such that, for $z = 0, 1$:

- *stability* (Assumption 1): $\|\hat\mu_z - \dot\mu_z\|_N \to 0$ in probability, where $\|g\|_N^2 = N^{-1}\sum_i g(x_i)^2$;
- *vanishing error process* (Assumption 2): $n_z^{-1}\sum_{i:Z_i = z}(\hat\mu_z - \dot\mu_z)(x_i) - N^{-1}\sum_i(\hat\mu_z - \dot\mu_z)(x_i) = o_p(N^{-1/2})$;
- *limiting means and variances* (Assumption 4): the finite-population means, variances and covariances of $y_i(0), y_i(1), \dot\mu_0(x_i), \dot\mu_1(x_i)$ converge to finite limits;
- *bounded fourth moments* (Assumption 5): the averages over $i$ of the fourth powers of these four quantities stay bounded;
- *design nondegeneracy*: the limiting covariance matrix of the pseudo-features $(\dot\mu_0(x_i), \dot\mu_1(x_i))$ is nonsingular, so the arm-wise regression coefficients converge.

**Theorem.** Under these conditions, $N^{1/2}(\hat\tau_{\mathrm{cal}} - \tau_{\mathrm{SATE}})$ converges in distribution to a mean-zero Gaussian (degenerate if its limiting variance is zero), and its asymptotic variance is no larger than that of $N^{1/2}(\hat\tau_{\mathrm{unadj}} - \tau_{\mathrm{SATE}})$.

## Expansion

The intercepts force prediction unbiasedness, so $\hat\tau_{\mathrm{cal}}$ is a standardization estimator. Lin's (2013) theorem shows that interacted OLS adjustment is asymptotically no worse than the difference in means. The proof extends Lin's argument to the data-dependent covariates $\tilde x_i$. It uses stability and the vanishing error process to replace $\hat\mu_z$ by the fixed limits $\dot\mu_z$.

## Depends on

- [Generalized Oaxaca-Blinder imputation estimator](generalized-oaxaca-blinder-estimator.md)

## Proof depends on

- [Generalized Oaxaca-Blinder imputation estimator](generalized-oaxaca-blinder-estimator.md)

## Sources

- P. L. Cohen and C. B. Fogarty, *No-harm calibration for generalized Oaxaca-Blinder estimators*, Biometrika (2024). <https://doi.org/10.1093/biomet/asad036> Theorem 1, Section 3.
- W. Lin, *Agnostic notes on regression adjustments to experimental data: reexamining Freedman's critique*, Ann. Appl. Stat. 7 (2013), 295-318. <https://doi.org/10.1214/12-AOAS583> Theorem 1 and Corollary 1.1.
