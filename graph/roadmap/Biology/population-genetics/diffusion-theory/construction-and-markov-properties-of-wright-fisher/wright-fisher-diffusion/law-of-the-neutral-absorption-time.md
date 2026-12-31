# Law and moments of the absorption time of the neutral Wright–Fisher diffusion

Let $x\in[0,1]$, let $X$ be a solution of the [neutral Wright–Fisher martingale problem](../../fixation-and-absorption-in-the-wright-fisher-dif/is-wright-fisher-solution.md) under a probability measure $\mathbb P$, with $X_0=x$ almost surely, and let $\tau$ be its [absorption time](../../fixation-and-absorption-in-the-wright-fisher-dif/absorption-time.md). Let $S_t(x)$ be the [spatial integral of the neutral spectral series](distribution-of-absorption-time-from-the-spectra.md), and write $\varphi_i(x)=x(1-x)\,C^{(3/2)}_{i-1}(1-2x)$ and $\lambda_i=i(i+1)/2$.

1. For every $t>0$

$$
\mathbb P(\tau>t)=S_t(x)=\sum_{\substack{i\ge1\\i\text{ odd}}}\frac{4(2i+1)}{i(i+1)}\,\varphi_i(x)\,e^{-\lambda_it}.
$$

2. For every integer $n\ge1$

$$
\mathbb E[\tau^n]=n!\sum_{\substack{i\ge1\\i\text{ odd}}}\frac{4(2i+1)}{i(i+1)}\,\frac{\varphi_i(x)}{\lambda_i^n},
$$

and the series converges absolutely.
3. If $0<x<1$, then $\mathbb E[e^{\theta\tau}]$ is finite if and only if $\theta<1$.

## Depends on

- [Martingale problem for the Wright–Fisher diffusion](../../fixation-and-absorption-in-the-wright-fisher-dif/is-wright-fisher-solution.md)
- [Absorption time of a frequency path](../../fixation-and-absorption-in-the-wright-fisher-dif/absorption-time.md)
- [Spatial and time integrals of the neutral spectral series](distribution-of-absorption-time-from-the-spectra.md)

## Proof depends on

- [Absorbed neutral Wright–Fisher paths stay absorbed](absorbed-neutral-wright-fisher-paths-stay-absorbed.md): $\mathbb P(\tau>t)=\mathbb P(X_t\in(0,1))$ for every $t$.
- [Absorption in finite time](../../fixation-and-absorption-in-the-wright-fisher-dif/ae-exists-absorbed.md): used through the page on absorbed paths.
- [Hitting times of closed sets by continuous adapted processes are stopping times](../../../../../Probability/markov-chains/finite-continuous-time-markov-chains/hitting-times-of-finite-continuous-time-markov-c/hitting-times-of-closed-sets-by-continuous-adapt.md): used through the page on absorbed paths, where the genuine hitting time $\rho$ of $\{0,1\}$ is the stopping time; $\tau$ is obtained from $\rho$ by replacing the value $\infty$ with $0$, a measurable operation, so $\tau$ is measurable.
- [Optional stopping theorem in continuous time](../../../../../Probability/martingales/optional-stopping-theorem/stopped-value-ae-eq-cond-exp-of-le-of-co.md): used through the page on absorbed paths.
- [Uniqueness in law for the neutral Wright–Fisher martingale problem](../neutral-wright-fisher-martingale-problem/uniqueness-in-law-for-the-neutral-martingale-pro.md): the law of $X$ is that of the continuous realization of the neutral diffusion started at $x$.
- [The one-time law of the realization is the neutral kernel](../neutral-wright-fisher-martingale-problem/map-modified-state.md): so $X_t$ has law $K_t(x,\cdot)$, the neutral kernel.
- [Interior density and endpoint atoms of the neutral Wright–Fisher kernel](interior-density-and-endpoint-atoms-of-the-neutral-wright-fisher-kernel.md): on $(0,1)$ the kernel $K_t(x,\cdot)$ has density $p_t(x,\cdot)$, so $\mathbb P(X_t\in(0,1))=\int_0^1p_t(x,y)\,dy=S_t(x)$; the series formula for $S_t(x)$, $t>0$, is on the page on the [spatial and time integrals of the neutral spectral series](distribution-of-absorption-time-from-the-spectra.md), which also gives $S_t(x)=g(x)(6e^{-t}+O(e^{-6t}))$ uniformly in $x$.
- [Layer-cake formula for powers](../../../../../MeasureTheory/integration/layer-cake-formula/lintegral-rpow-eq-lintegral-meas-le-mul.md): in extended nonnegative values, $\int\tau^n\,d\mathbb P=n\int_0^\infty t^{n-1}\,\mathbb P(\tau>t)\,dt$ (Mathlib, `MeasureTheory.lintegral_rpow_eq_lintegral_meas_lt_mul`); once the right side is finite, $\tau^n$ is integrable (Mathlib, `MeasureTheory.lintegral_ofReal_ne_top_iff_integrable`) and $\mathbb E[\tau^n]$ is this real number (Mathlib, `MeasureTheory.ofReal_integral_eq_lintegral_ofReal`). For the exponential moments, with $G(t)=e^{\theta t}$ for $\theta>0$: $G'(t)=\theta e^{\theta t}$ is nonnegative and interval integrable, with $\int_0^u\theta e^{\theta t}\,dt=e^{\theta u}-1$ (Mathlib, `intervalIntegrable_exp`, `integral_exp`, `intervalIntegral.integral_comp_mul_left`), so the general layer-cake formula gives $\int e^{\theta\tau}\,d\mathbb P=1+\int_0^\infty\theta e^{\theta t}\,\mathbb P(\tau>t)\,dt$ in extended nonnegative values (Mathlib, `MeasureTheory.lintegral_comp_eq_lintegral_meas_lt_mul`).
- [Gegenbauer series of the function −2(x log x + (1 − x) log(1 − x))](../../../../../Analysis/special-functions/elementary-transcendental-functions/shifted-jacobi-and-gegenbauer-polynomials/gegenbauer-series-of-the-binary-entropy.md): $|\varphi_i(x)|\le(i+1)/8$ for odd $i$, so $n!\,\frac{4(2i+1)}{i(i+1)}\frac{|\varphi_i(x)|}{\lambda_i^n}\le n!\,\frac{2i+1}{2i}\bigl(\frac2{i(i+1)}\bigr)^n\le\frac{3\,n!}{i^2}$ for $n\ge1$, and $\sum_i i^{-2}$ converges ([reciprocal real powers on the natural numbers](../../../../../Analysis/sequences-and-series/convergence/convergence-tests/the-threshold-for-convergence-of-a-p-series/reciprocal-real-powers-on-the-natural-numbers.md); Mathlib, `Real.summable_nat_pow_inv`).
- Interchanging the sum over $i$ with the time integral: each weighted exponential $t\mapsto t^{n-1}e^{-\lambda_it}$ is integrable on $(0,\infty)$, with $\int_0^\infty t^{n-1}e^{-\lambda t}\,dt=(n-1)!/\lambda^n$ for $\lambda>0$, by the change of variables $u=\lambda t$ with $\lambda>0$ in the Gamma integral, which transports integrability (Mathlib, `MeasureTheory.integrableOn_Ioi_comp_mul_left_iff`) and then the value (Mathlib, `MeasureTheory.integral_comp_mul_left_Ioi`) (Mathlib, `Real.GammaIntegral_convergent`, `Real.integral_rpow_mul_exp_neg_mul_Ioi`, `Real.Gamma_nat_eq_factorial`), and the integrals of the absolute values of the terms are summable by the bound above (Mathlib, `MeasureTheory.integral_tsum_of_summable_integral_norm`).
- The threshold at $\theta=1$: for $a<0$, $e^{at}$ is integrable on $(c,\infty)$ with integral $-e^{ac}/a$ (Mathlib, `integrableOn_exp_mul_Ioi`, `integral_exp_mul_Ioi`). For $\theta<1$, split the time integral at the $t_0$ from which $3g(x)e^{-t}\le S_t(x)\le9g(x)e^{-t}$: on $[0,t_0]$ the integrand is at most $\theta e^{\theta t_0}$, as $S_t\le1$, and on $(t_0,\infty)$ at most $9\theta g(x)e^{(\theta-1)t}$. For $\theta\ge1$, on $(t_0,\infty)$ the integrand is at least $3\theta g(x)e^{(\theta-1)t}\ge3\theta g(x)>0$, and a positive constant has infinite integral over $(t_0,\infty)$ (Mathlib, `MeasureTheory.setLIntegral_mono`, `MeasureTheory.setLIntegral_const`, `Real.volume_Ioi`).

## Expansion

- Formalize the statement, derived here.

## Sources

- T. E. Huillet, *A branching diffusion model of selection: from the neutral Wright–Fisher case to the one including mutations*, arXiv:1107.2504v1 (2011), <https://arxiv.org/abs/1107.2504v1>, Section 4.1 (not read; unverified), to compare with for the identity of the tail of the absorption time with the integral of the transition density over $(0,1)$; as an unrefereed preprint it does not settle assertion 1, which rests on the proof given with this page.
- The form given here, assertions 2 and 3, and the proof are derived here.
