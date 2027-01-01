# Generalized Estimating Equations

Generalized estimating equations for independent clusters with unequal cluster sizes,
known inverse link `h` and variance function `v`, and only specified marginal means and
variances. The wanted data are the estimating function and its set of solutions, allowing
an empty solution set. Working correlation and scale estimates are functions of the complete
array of Pearson residuals. The estimating function is `GEE.geeEstFun` of the clusters' mean maps
and plug-in working covariances, with Jacobians `GEE.meanJacobian`.
Working independence yields the ordinary GLM independence quasi-score, and singleton clusters
yield the scalar quasi-likelihood equation regardless of the working correlation parameter.

The equations are specified on the admissible parameter domain: marginal means are
differentiable, variance factors and estimated scale are positive, and working correlations
are positive definite. Admissibility records the regularity and nonsingularity needed
to interpret the displayed derivative and inverse covariance. Square-integrability makes
the two marginal moments finite; no joint response distribution is specified.

## Remarks

Observe $K$ independent clusters (subjects); cluster $i$ has an outcome vector $Y_i = (y_{i1}, \dots, y_{in_i})^\top$ and covariate vectors $x_{it} \in \mathbb{R}^p$. Only the first two marginal moments are modelled:

$$\mathbb{E}[y_{it}] = \mu_{it} = h(x_{it}^\top \beta), \qquad \operatorname{Var}(y_{it}) = \phi\, v(\mu_{it}),$$

with a known inverse link $h$, a known variance function $v$, a regression parameter $\beta \in \mathbb{R}^p$ and a scale $\phi > 0$, as in a generalized linear model. The dependence within a cluster is described by a working correlation matrix $R_i(\alpha)$ ($n_i \times n_i$, depending on a finite-dimensional parameter $\alpha$), giving the working covariance

$$V_i = \phi\, A_i^{1/2} R_i(\alpha) A_i^{1/2}, \qquad A_i = \operatorname{diag}\bigl(v(\mu_{i1}), \dots, v(\mu_{in_i})\bigr).$$

With $\mu_i(\beta) = (\mu_{i1}, \dots, \mu_{in_i})^\top$ and $D_i = \partial \mu_i / \partial \beta^\top$ ($n_i \times p$), the generalized estimating equation (GEE) estimator $\hat\beta$ solves

$$U(\beta) = \sum_{i=1}^K D_i^\top V_i^{-1} \bigl(Y_i - \mu_i(\beta)\bigr) = 0,$$

where $\alpha$ and $\phi$ are replaced by estimates $\hat\alpha(\beta), \hat\phi(\beta)$ computed from Pearson residuals $(y_{it} - \mu_{it}) / v(\mu_{it})^{1/2}$.

Write $\mu_i$ for the mean vector, $D_i=\partial\mu_i/\partial\beta^\top$ and $V_i$ for the working covariance. With $U(\beta)=\sum_iD_i^\top V_i^{-1}(Y_i-\mu_i)$, a Fisher scoring step is $\beta\leftarrow\beta+(\sum_iD_i^\top V_i^{-1}D_i)^{-1}U(\beta)$ when the inverse exists. Alternate these steps with moment updates of the working correlation and scale from the Pearson residuals. Common correlation structures include independence, exchangeable, first-order autoregressive and unstructured. At the true mean the score has expectation zero for fixed working weights, not necessarily for weights estimated from the same responses.

## Sources

- K.-Y. Liang and S. L. Zeger, "Longitudinal data analysis using generalized linear models", Biometrika 73 (1986), 13–22, https://doi.org/10.1093/biomet/73.1.13.
