# Barnett–Barrett–Seth equivalence of Gaussian transfer entropy and Granger causality

Let $(X_t, Y_t)_{t \in \mathbb{Z}}$ be a jointly stationary $\mathbb{R}^{m} \times \mathbb{R}^{n}$-valued Gaussian process ($m, n \ge 1$), and fix integer lags $k, \ell \ge 0$ and a time $t \in \mathbb{Z}$. Write $X_{t-1}^{(k)} = (X_{t-1}, \dots, X_{t-k})$ and $Y_{t-1}^{(\ell)} = (Y_{t-1}, \dots, Y_{t-\ell})$: the observations at times $t-1, \dots, t-k$ and $t-1, \dots, t-\ell$, newest first; either history may be empty. Assume that, almost surely, the conditional covariance of $X_t$ given $X_{t-1}^{(k)}$ and the conditional covariance of $X_t$ given $(X_{t-1}^{(k)}, Y_{t-1}^{(\ell)})$ are positive definite. Write the conditional covariance matrices of $X_t$ at the observed past values

$$
\Sigma_{\mathrm{red}} = \operatorname{Cov}\bigl(X_t \mid X_{t-1}^{(k)}\bigr), \qquad \Sigma_{\mathrm{full}} = \operatorname{Cov}\bigl(X_t \mid X_{t-1}^{(k)},\, Y_{t-1}^{(\ell)}\bigr).
$$

Define the differential transfer entropy (in nats) from $Y$ to $X$ as the expectation, over the joint law of both pasts, of the Kullback–Leibler divergence $D_{\mathrm{KL}}(P_{\mathrm{full}} \,\|\, P_{\mathrm{red}}) = \int \ln(dP_{\mathrm{full}}/dP_{\mathrm{red}})\, dP_{\mathrm{full}}$, where $P_{\mathrm{full}}$ is the conditional law of $X_t$ given both pasts and $P_{\mathrm{red}}$ its conditional law given the target past alone. Let $D_{\mathrm{red}}$ be the infimum, over real matrices $A$, of $\det\operatorname{Cov}(X_t - A X_{t-1}^{(k)})$, and $D_{\mathrm{full}}$ the infimum over $A$ of $\det\operatorname{Cov}(X_t - A(X_{t-1}^{(k)}, Y_{t-1}^{(\ell)}))$. Define **Geweke's linear Granger causality** from $Y$ to $X$ (in nats) by $\mathcal{F}_{Y \to X}^{(k, \ell)} = \ln(D_{\mathrm{red}}/D_{\mathrm{full}})$.

Then

$$
\mathrm{TE}_{Y \to X}^{(k, \ell)} = \frac{1}{2}\, \mathcal{F}_{Y \to X}^{(k, \ell)},
$$

almost surely $0 < \det \Sigma_{\mathrm{full}} \le \det \Sigma_{\mathrm{red}}$, and $\mathcal{F}_{Y \to X}^{(k, \ell)} \ge 0$.

## Remarks

Under the assumptions above both infima are attained, $\Sigma_{\mathrm{red}}$ and $\Sigma_{\mathrm{full}}$ are almost surely constant, and almost surely $D_{\mathrm{red}} = \det \Sigma_{\mathrm{red}}$ and $D_{\mathrm{full}} = \det \Sigma_{\mathrm{full}}$: the conditional law of $X_t$ given the past is Gaussian, its mean is affine in the past, and its covariance matrix is that of the error of the best linear predictor. Write $h$ for conditional differential entropy in nats. Then $h\bigl(X_t \mid X_{t-1}^{(k)}\bigr) = \frac{1}{2} \ln\bigl((2\pi e)^m \det \Sigma_{\mathrm{red}}\bigr)$, the same holds for both pasts with $\Sigma_{\mathrm{full}}$, and

$$
\mathrm{TE}_{Y \to X}^{(k, \ell)} = h\bigl(X_t \mid X_{t-1}^{(k)}\bigr) - h\bigl(X_t \mid X_{t-1}^{(k)},\, Y_{t-1}^{(\ell)}\bigr) = \frac{1}{2} \ln \frac{\det \Sigma_{\mathrm{red}}}{\det \Sigma_{\mathrm{full}}}.
$$

In particular, $\mathrm{TE}_{Y \to X}^{(k, \ell)} = 0$ if and only if $\mathcal{F}_{Y \to X}^{(k, \ell)} = 0$. If moreover $k, \ell \ge 1$ and the joint covariance matrix of $(X_t, X_{t-1}^{(k)}, Y_{t-1}^{(\ell)})$ is positive definite, then this holds exactly when the coefficients of $Y_{t-1}^{(\ell)}$ in the linear regression of $X_t$ on $(X_{t-1}^{(k)}, Y_{t-1}^{(\ell)})$ all vanish. The criterion on the coefficients needs this stronger assumption: when predictors are repeated or linearly dependent, the regression coefficients are not unique.

If the joint covariance matrix of $(X_t, X_{t-1}^{(k)}, Y_{t-1}^{(\ell)})$ is positive definite, both entropy formulas above are cases of a general one: for jointly Gaussian vectors $U$ and $V$ with a positive definite joint covariance matrix, $h(U \mid V) = \frac{1}{2} \ln\bigl((2\pi e)^{\dim U} \det S\bigr)$, where $S = \Sigma_{UU} - \Sigma_{UV} \Sigma_{VV}^{-1} \Sigma_{VU}$ is the covariance matrix of $U$ given $V$, which does not depend on the value of $V$ (Barnett, Barrett and Seth, Equation (11) and footnote 6 in the numbering of arXiv:0910.4514).

Compare the discrete finite-alphabet counterpart [lagged transfer entropy and entropy upper bounds](lagged-transfer-entropy-and-entropy-bounds.md).

## Sources

- L. Barnett, A. B. Barrett, and A. K. Seth, ["Granger causality and transfer entropy are equivalent for Gaussian variables"](https://doi.org/10.1103/PhysRevLett.103.238701), *Physical Review Letters* 103 (2009), no. 23, 238701, Equations (8)–(13) (central equivalence $\mathcal{F} = 2\,\mathcal{T}$ in Equation (13)).
- J. Geweke, ["Measurement of linear dependence and feedback between multiple time series"](https://doi.org/10.1080/01621459.1982.10477803), *Journal of the American Statistical Association* 77 (1982), no. 378, 304–313, Section 2.
