# Measure-change identity for the multiscale second moment

Fix $T > 0$, integers $d \ge 1$ and $m \ge 1$, $\varepsilon > 0$, $\delta > 0$, a period $\lambda > 0$, $t \in [0, T]$ and $x \in \mathbb{R}^d$. Consider the locally periodic multiscale small-noise diffusion with coefficients $b$, $c$, $\sigma$ that are periodic with period $\lambda$ in each coordinate of the fast variable $y\in\mathbb{T}^d=\mathbb{R}^d/(\lambda\mathbb{Z}^d)$ and satisfy the conditions for a unique strong solution, driven by an $\mathbb{R}^m$-valued [Brownian motion](../../../stochastic-calculus/construction-of-brownian-motion/construction-and-sample-paths-of-brownian-motion/multidimensional-brownian-motion.md) $W$, with $\sigma(x, y)$ a $d \times m$ matrix. Let $h : \mathbb{R}^d \to \mathbb{R}$ be bounded and continuous, and let $\bar{u} : [t, T] \times \mathbb{R}^d \times \mathbb{T}^d \to \mathbb{R}^m$ be uniformly bounded and measurable. Let $X^\varepsilon$ be the original process started from $x$ at time $t$, and let $\bar{X}^\varepsilon$ solve $\bar{X}^\varepsilon(t) = x$ and

$$
d\bar{X}^\varepsilon(s) = \left[\frac{\varepsilon}{\delta}b + c\right]\bigl(\bar{X}^\varepsilon(s), \bar{X}^\varepsilon(s)/\delta\bigr) ds + \sigma(\bar{X}^\varepsilon(s), \bar{X}^\varepsilon(s)/\delta)\left[\sqrt{\varepsilon} dW(s) - \bar{u}(s, \bar{X}^\varepsilon(s), \bar{X}^\varepsilon(s)/\delta) ds\right]
$$

for $s \in [t, T]$. Let $\mathrm{P}$ be the original measure on the probability space that carries $W$, with expectation $\mathbb{E}$. Put $u(s) = \bar{u}(s, X^\varepsilon(s), X^\varepsilon(s)/\delta)$ and

$$
Z^\varepsilon := \exp\left(\frac{1}{\sqrt{\varepsilon}}\int_t^T \langle u(s), dW(s) \rangle - \frac{1}{2\varepsilon}\int_t^T \Vert u(s) \Vert^2 ds\right).
$$

The importance sampling measure $\bar{\mathrm{P}}^\varepsilon$ induced by $\bar{u}$ is the probability measure on the same space with density $d\bar{\mathrm{P}}^\varepsilon/d\mathrm{P} = Z^\varepsilon$, and $\bar{\mathbb{E}}^\varepsilon$ is its expectation. Define

$$
Q^\varepsilon(t, x; \bar{u}) := \bar{\mathbb{E}}^\varepsilon\left[\exp(-2h(X^\varepsilon(T))/\varepsilon)\, (Z^\varepsilon)^{-2}\right].
$$

Here $(Z^\varepsilon)^{-1} = d\mathrm{P}/d\bar{\mathrm{P}}^\varepsilon$ is a random variable on the space that carries $W$, not the density between the two laws of the path $X^\varepsilon$: a part of the control that $\sigma$ sends to zero changes $Z^\varepsilon$, but not the law of $X^\varepsilon$.

Then

$$
Q^\varepsilon(t, x; \bar{u}) = \mathbb{E}\left[\exp(-2h(\bar{X}^\varepsilon(T))/\varepsilon + \frac{1}{\varepsilon}\int_t^T \Vert \bar{u}(s, \bar{X}^\varepsilon(s), \bar{X}^\varepsilon(s)/\delta) \Vert^2 ds)\right].
$$

[Asymptotically optimal importance sampling for multiscale diffusions](asymptotically-optimal-importance-sampling-for-multiscale-diffusions.md) uses this identity, with the same period $\lambda$, under its own assumptions (Regime 1 with centred $b$), with $m = d$, $\sigma\sigma^\top$ uniformly positive definite and the bounded feedback $\bar{u} = -\sigma^\top(I + \partial\chi/\partial y)^\top\nabla_x\bar{U}$, where $\chi$ is the cell corrector and $\bar{U}$ the subsolution of that page.

## Depends on

- [Multidimensional Brownian motion](../../../stochastic-calculus/construction-of-brownian-motion/construction-and-sample-paths-of-brownian-motion/multidimensional-brownian-motion.md)

## Proof depends on

- [Girsanov's theorem for bounded progressive drift](../../../stochastic-calculus/it-s-formula/girsanov-theorem-for-bounded-progressive-drift.md)

## Expansion

- Define, for $\varepsilon,\delta,\lambda>0$, functions $b,c:\mathbb R^d\times\mathbb R^d\to\mathbb R^d$ and a matrix-valued $\sigma$ on $\mathbb R^d\times\mathbb R^d$, all $\lambda$-periodic in each coordinate of the second variable, and a standard Brownian motion $W$, the locally periodic multiscale small-noise diffusion $X^\varepsilon$ on $[t,T]$ by $X^\varepsilon(t)=x$ and $dX^\varepsilon(s)=\bigl[\frac{\varepsilon}{\delta}b\bigl(X^\varepsilon(s),X^\varepsilon(s)/\delta\bigr)+c\bigl(X^\varepsilon(s),X^\varepsilon(s)/\delta\bigr)\bigr]ds+\sqrt\varepsilon\,\sigma\bigl(X^\varepsilon(s),X^\varepsilon(s)/\delta\bigr)dW(s)$ (Dupuis, Spiliopoulos and Wang, 2011, arXiv:1107.5448v1, Section 3.1).
- Define, for the control $u(s)=\bar u\bigl(s,X^\varepsilon(s),X^\varepsilon(s)/\delta\bigr)$, the importance sampling measure $\bar{\mathrm P}^\varepsilon$ by $\frac{d\bar{\mathrm P}^\varepsilon}{d\mathrm P}=\exp\bigl\{-\frac{1}{2\varepsilon}\int_t^T\lVert u(s)\rVert^2ds+\frac{1}{\sqrt\varepsilon}\int_t^T\langle u(s),dW(s)\rangle\bigr\}$ (Dupuis, Spiliopoulos and Wang, 2011, arXiv:1107.5448v1, Section 4).

## Sources

- P. Dupuis, K. Spiliopoulos, and H. Wang, *Importance sampling for multiscale diffusions*, Multiscale Model. Simul. 10 (2012), 1–27, Section 4, Lemma 4.3, [SIAM](https://doi.org/10.1137/110842545), [arXiv:1107.5448v1](https://arxiv.org/abs/1107.5448v1).
- Dupuis, Spiliopoulos and Wang, arXiv:1107.5448v1 (2011), read; published as the work cited above.
