# Non-central chi-square cannot match skewness and kurtosis of a centered Gaussian quadratic form

Let $Q = X^\top A X$ with $X\sim\mathcal{N}(0,\Sigma)$ and $A$ positive semidefinite, and let $\lambda_1,\dots,\lambda_n\ge0$ be the eigenvalues of $\Sigma^{1/2}A\Sigma^{1/2}$, with $S_k = \sum_i\lambda_i^k$. The covariance $\Sigma$ may be singular: for standard normal $Z$, $X$ has the law of $\Sigma^{1/2}Z$, so $Q$ has the law of $Z^\top(\Sigma^{1/2}A\Sigma^{1/2})Z$. By [A standard Gaussian quadratic form has a weighted chi-square law](../std-gaussian-map-inner-eq-weighted-chi-s.md), applied to the matrix $\Sigma^{1/2}A\Sigma^{1/2}$, this is the law of $\sum_i\lambda_iZ_i^2$ with independent standard normal $Z_i$. Its $k$th cumulant is $2^{k-1}(k-1)!\,S_k$; this is the formula of [Moment-ratio gamma approximation to Gaussian quadratic form tails](moment-ratio-gamma-approximation-to-gaussian-quadratic-form-tails.md) for identity covariance, the matrix $\Sigma^{1/2}A\Sigma^{1/2}$ and $\mu = 0$. Assume $Q$ is non-degenerate, $\Sigma^{1/2}A\Sigma^{1/2} \ne 0$, so that some $\lambda_i > 0$. If all weights vanish then $Q = 0$ almost surely; otherwise $\operatorname{Var}(Q) = 2S_2 > 0$ and standardized moments exist.

**Littlewood's inequality.** For $\lambda_i\ge0$ and $0<a<b<c$,

$$S_b^{\,c-a} \le S_a^{\,c-b}\,S_c^{\,b-a},$$

with equality if and only if all nonzero $\lambda_i$ are equal.

**Consequence.** For real $u,v>0$, there are real $d,\delta$ with $d+2\delta>0$ and $\delta>0$ such that

$$\frac{d+3\delta}{(d+2\delta)^{3/2}} = u, \qquad \frac{d+4\delta}{(d+2\delta)^{2}} = v$$

if and only if $v<u^2$. These are the equations of the Liu–Tang–Zhang approximation of $Q$ by a shifted and scaled non-central $\chi^2_d(\delta)$, which matches the skewness $\sqrt8\,u$ and the excess kurtosis $12v$ of a quadratic form with those of $\chi^2_d(\delta)$. In the four-moment fit the positive scale matches the variance and the shift matches the mean. For $d>0$ and $\delta\ge0$ the $k$th cumulant of $\chi^2_d(\delta)$ is $2^{k-1}(k-1)!\,(d+k\delta)$: its cumulant generating function is $-\tfrac d2\log(1-2t)+\tfrac{\delta t}{1-2t}$ for $t<\tfrac12$. The equivalence above is about the equations over real $d$ only; for $d<0$ a solution belongs to no such law, and $d=0$ is left out here only by convention.

For a centered quadratic form take $u = S_3/S_2^{3/2}$ and $v = S_4/S_2^2$ (the skewness and kurtosis ratios of that method, which for a centered form involve only $S_2,S_3,S_4$). Then $v<u^2$ would say $S_3^2 > S_2S_4$, which Littlewood's inequality with $(a,b,c) = (2,3,4)$ forbids: $S_3^2\le S_2S_4$ always, with equality when all nonzero weights coincide (the central $\chi^2$ case, e.g. $\Sigma = I$, $A$ a projection). So for any non-degenerate centered Gaussian quadratic form, no real $d,\delta$ with $d+2\delta>0$ and $\delta>0$ solve these two equations. This motivates the [moment-ratio gamma approximation](moment-ratio-gamma-approximation-to-gaussian-quadratic-form-tails.md), which keeps information from both moments and always has a solution.

## Proof depends on

- [Hölder's inequality, geometric-mean form](../../../../../InformationTheory/channel-coding/random-coding-bound-and-gallager-s-exponent/sum-rpow-mul-rpow-le.md)

## Depends on

- [A standard Gaussian quadratic form has a weighted chi-square law](../std-gaussian-map-inner-eq-weighted-chi-s.md)

## Informally uses

- [Moment-ratio gamma approximation to Gaussian quadratic form tails](moment-ratio-gamma-approximation-to-gaussian-quadratic-form-tails.md)

## Expansion

Write $b = ka + (1-k)c$ with $0<k<1$; then the inequality is $\sum_i\lambda_i^{ka}\lambda_i^{(1-k)c}\le(\sum_i\lambda_i^a)^k(\sum_i\lambda_i^c)^{1-k}$, which is the geometric-mean form of Hölder's inequality applied to $X_i = \lambda_i^a$, $Y_i = \lambda_i^c$ and $\mu = k$, that is Hölder's inequality with exponents $p = 1/k$, $q = 1/(1-k)$ applied to $x_i = \lambda_i^{ka}$, $y_i = \lambda_i^{(1-k)c}$; equality in Hölder means that the vectors with the entries $x_i^p = \lambda_i^a$ and $y_i^q = \lambda_i^c$ are proportional, that is, all nonzero $\lambda_i$ are equal. Applying this with $(a,b,c) = (2,3,4)$ gives $S_3^2\le S_2S_4$, so the existence condition fails for every non-degenerate centered form.

## Remarks

The source's claims beyond the statement above. The source credits the authors of the Liu–Tang–Zhang method with a condition that is both necessary and sufficient for a solution $\boldsymbol\theta=(d,\delta)$ to exist, namely $c_3^2>c_4c_2$ (Section 2.3, p. 7), where $c_k$ is $S_k$ here for a centered form (eq. (4), p. 4, writes $c_k$ for the cumulant $2^{k-1}(k-1)!\,S_k$). In terms of the actual cumulants $\kappa_k$, put $t_k = \kappa_k/(2^{k-1}(k-1)!)$, which is $S_k$ for a centered form; the condition is $t_3^2 > t_2t_4$, that is, $3\kappa_3^2 > 2\kappa_2\kappa_4$. If there is no solution, this method falls back on matching the skewness alone, and it is then precisely the Hall–Buckley–Eagleson method (Section 2.3, p. 7). The source is an unrefereed preprint in the version read; the published version was not read.

## Sources

- Hong Zhang, Judong Shen and Zheyang Wu, "A Fast and Accurate Approximation to the Distributions of Quadratic Forms of Gaussian Variables", *Journal of Computational and Graphical Statistics* 31 (2022), 304–311, <https://doi.org/10.1080/10618600.2021.2000423>. Numbering as in the preprint arXiv:2005.00905v2, <https://arxiv.org/abs/2005.00905v2>: Section 2, subsection "Strategies for matching higher moments", Lemma 2.2. The cumulants of the non-central chi-square law are computed here.
