# The phenotypic variance converges exponentially fast

Let $\gamma, \beta > 0$ be a maximal proliferation rate and a rate of spontaneous phenotypic variation, and let $v : \mathbb{R} \to \mathbb{R}$ satisfy $v(0) > 0$ and $v'(t) = 2(\gamma - \beta v(t)^2)$ for every $t \ge 0$, the equation of the inverse variance $v = 1/\sigma^2$ of a Gaussian phenotype distribution. Then $v(t) > 0$ for every $t \ge 0$, and there is a constant $C$ with

$$\Big|\frac{1}{v(t)} - \sqrt{\beta/\gamma}\Big| \le C e^{-2\sqrt{\gamma\beta}\,t} \qquad (t \ge 0),$$

so the variance $\sigma^2(t)$ tends to $\sqrt{\beta/\gamma}$ exponentially fast.

## Sources

- A. Ardaševa, R. A. Gatenby, A. R. A. Anderson, H. M. Byrne, P. K. Maini, T. Lorenzi, "Evolutionary dynamics of competing phenotype-structured populations in periodically fluctuating environments", Journal of Mathematical Biology 80 (2020) 775–807, <https://doi.org/10.1007/s00285-019-01441-5>, proof of Theorem 3, Step 1, (29) and (30) (not read; unverified).
