# Gaussian profiles solve the phenotype-structured model

**Model.** Populations $i$ with densities $n_i(x, t)$ over a phenotype $x \in \mathbb{R}$ compete through their total mass:

$$\partial_t n_i = \beta_i\, \partial_{xx} n_i + \Big(\gamma\big(g(t) - (x - \varphi(t))^2\big) - d\Big(\int n_1(y, t)\,dy + \int n_2(y, t)\,dy\Big)\Big) n_i ,$$

where $\beta_i$ is the rate of spontaneous phenotypic variation, $d$ the competition rate, $\gamma$ the maximal proliferation rate and $S(t)$ a nutrient level. Here $\varphi(t) = \frac{1}{1+S(t)}$ and $g(t) = \frac{S(t)}{1+S(t)} + \frac{1}{(1+S(t))^2}$, with the convention $a/0 = 0$, so that $\varphi(t) = g(t) = 0$ when $S(t) = -1$. In the model with positive rates and $S(t) \ge 0$, $\varphi(t)$ is the fittest phenotype and $\gamma g(t)$ the maximal fitness at the nutrient level $S(t)$ ([the quadratic fitness landscape](quadratic-fitness-landscape-of-the-nutrient-model.md)); for other values of $\gamma$ and $S$ they need not be: for $\gamma = -1$ and $S = 0$ the net proliferation rate is $(x - 1)^2 - 1$, which is smallest at $x = \varphi = 1$.

The identity below holds without these restrictions. Let $\gamma, d, \beta_1$ be arbitrary reals and $S : \mathbb{R} \to \mathbb{R}$ an arbitrary function. For reals $\rho, \mu$ and $v > 0$ let $G_{\rho,\mu,v}(x) = \rho\sqrt{v/(2\pi)}\,e^{-v(x-\mu)^2/2}$, the scalar multiple by $\rho$ of the normal density with mean $\mu$ and variance $1/v$; its integral over $\mathbb{R}$ is $\rho$, and for $\rho > 0$ it is a density of mass $\rho$, mean $\mu$ and inverse variance $v$. Let $\rho_1, \mu_1, v_1, \rho_2, \mu_2, v_2$ be real functions and $t$ a time with $v_1(t), v_2(t) > 0$ at which $\rho_1, \mu_1, v_1$ are differentiable, with

$$v_1' = 2(\gamma - \beta_1 v_1^2), \qquad \mu_1' = \frac{2\gamma}{v_1}(\varphi - \mu_1), \qquad \rho_1' = \Big(\gamma g - \frac{\gamma}{v_1} - \gamma(\mu_1 - \varphi)^2 - d(\rho_1 + \rho_2)\Big)\rho_1$$

at $t$, and write $n_i(x, s) = G_{\rho_i(s), \mu_i(s), v_i(s)}(x)$. Then $\int_{\mathbb{R}} n_1(x, t)\,dx = \rho_1(t)$, and for every $x \in \mathbb{R}$ the function $n_1$ satisfies the equation of population $1$ above at $(x, t)$.

## Related topics

- [Solutions with Gaussian initial data stay Gaussian](gaussian-initial-data-stay-gaussian.md), the converse direction.

## Sources

- A. Ardaševa, R. A. Gatenby, A. R. A. Anderson, H. M. Byrne, P. K. Maini, T. Lorenzi, "Evolutionary dynamics of competing phenotype-structured populations in periodically fluctuating environments", Journal of Mathematical Biology 80 (2020) 775–807, <https://doi.org/10.1007/s00285-019-01441-5>, Section 2, Proposition 1, (13)–(17) (not read; unverified).
