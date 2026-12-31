# IBD block lengths determine the ancestry times, but not in a stable way

Use the true and the observed block densities $n_\mu$ and $m_\mu$ of [Observed IBD block lengths with missed blocks and length errors](observed-ibd-block-lengths-with-missed-blocks-and-length-errors.md), for fixed $\gamma$, $c$, $r$ and $b$, and
let $T > 0$.

1. If $\mu$ and $\mu'$ are probability measures on $(0, T]$ with $n_\mu = n_{\mu'}$ on some nonempty open interval of lengths, then $\mu = \mu'$.
2. For $k \ge 1$ let $\mu_k$ be the probability measure on $(0, T]$ with the density $\frac1T \bigl(1 + \cos(2 \pi k t / T)\bigr)$, and let $\mu_0$ be the uniform one. The densities of $\mu_k$ and $\mu_0$ have the
   $L^1$ distance $2 / \pi$ for every $k$, but

    $$
    \int_0^\infty |m_{\mu_k}(y) - m_{\mu_0}(y)|\, dy \le \int_0^\infty |n_{\mu_k}(\ell) - n_{\mu_0}(\ell)|\, d\ell \le \frac{2 \gamma T}{k} .
    $$

So even without detection errors, with block densities known up to an arbitrarily small error in $L^1$, the law of the ancestry times is not determined up to a small error in $L^1$ without further
assumptions.

## Depends on

- [Observed IBD block lengths with missed blocks and length errors](observed-ibd-block-lengths-with-missed-blocks-and-length-errors.md)

## Proof depends on

- [Identity theorem for analytic functions](../../../../../Analysis/complex-analysis/cauchy-theory/identity-theorem-for-analytic-functions.md), on the connected half-plane $\operatorname{Re}\ell>0$, for extending $n_\mu=n_{\mu'}$ from an open interval to all $\ell>0$.
- [Hausdorff moment determinacy on [0, 1]](../../../../../Analysis/harmonic-analysis/integral-transforms/moment-problem-for-compactly-supported-measures/measure-eq-of-forall-integral-pow-eq.md), for the finite measures $\nu$ and $\nu'$ on $[0,1]$, the images of $4t^2e^{-2t}\mu(dt)$ and $4t^2e^{-2t}\mu'(dt)$ under $x=e^{-2t}$.
- [Product rule in integral form](../../../../../Analysis/ordinary-differential-equations/linear-systems-and-fundamental-matrices/add-integral-mul-add-integral.md), for the integration by parts in $t$ on $[0,T]$ against $\cos(2\pi kt/T)$.
- [Tonelli's theorem for iterated integrals](../../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/lintegral-lintegral-swap.md), for exchanging the integrals in $t$ and $\ell$, and in $\ell$ and $y$.
- For $\mu$ on $(0,T]$, $\ell\mapsto\gamma\int(2t)^2e^{-2t\ell}\mu(dt)$ extends to a complex-differentiable function on $\operatorname{Re}\ell>0$, by differentiation under the integral sign with the dominating function $8t^3e^{-t\operatorname{Re}\ell_0}\le8T^3$ near each $\ell_0$, hence is analytic there (plain text; Mathlib, `hasDerivAt_integral_of_dominated_loc_of_deriv_le`, `DifferentiableOn.analyticOnNhd`); and the moments of the image measure are $\int x^j\nu(dx)=\int4t^2e^{-2t(j+1)}\mu(dt)=n_\mu(j+1)/\gamma$ (plain text; Mathlib, `MeasureTheory.integral_map`).
- The map $t\mapsto e^{-2t}$ sends $(0,T]$ bijectively onto $[e^{-2T},1)$, with the continuous, hence Borel, inverse $x\mapsto-\tfrac12\log x$ there (Mathlib, `Real.continuousOn_log`, `Real.log_exp`), so it is a measurable embedding and a measure on $(0,T]$ is recovered from its image measure; and from $w\mu=w\mu'$ with $w(t)=4t^2e^{-2t}>0$, $\mu(E)=\int1_E/w\,d(w\mu)=\mu'(E)$ for every Borel set $E$, the weight being positive though not bounded away from zero (plain text; Mathlib, `MeasurableEmbedding.lintegral_map`, `MeasureTheory.lintegral_withDensity_eq_lintegral_mul`).
- The integral of an absolute value bounds the absolute value of the integral; $|\cos|$ has period $\pi$, as $\cos(u+\pi)=-\cos u$ and $|-a|=|a|$ (Mathlib, `Real.cos_add_pi`, `abs_neg`), so after the change of variables $u=2\pi kt/T$ the $2k$ half-periods each give $\int_0^\pi|\cos u|\,du=2$, splitting at $\pi/2$ where $\cos$ changes sign; with $s=t\ell$, $\int_0^\infty e^{-2s}|1-s|\,ds=\bigl(\tfrac14+\tfrac14e^{-2}\bigr)+\tfrac14e^{-2}$, splitting at $s=1$ (plain text; Mathlib, `MeasureTheory.abs_integral_le_integral_abs`, `intervalIntegral.integral_comp_mul_left`, `Function.Periodic.intervalIntegral_add_eq`).
- Each observation integral $\int n_\mu(\ell)c(\ell)r(\ell,y)\,d\ell$ is nonnegative, and by Tonelli's theorem applied to these nonnegative lower integrals its total mass over $y$ is the detected mass $\int n_\mu(\ell)c(\ell)\,d\ell\le\int n_\mu(\ell)\,d\ell<\infty$ (Mathlib, `MeasureTheory.lintegral_lintegral_swap`), so $m_{\mu_k}$ and $m_{\mu_0}$ are finite for almost every $y$ and their difference cancels $b$ there; integrals of integrable functions can then be subtracted (plain text; Mathlib, `MeasureTheory.integral_sub`).

## Expansion

A good expansion adds the rate at which the singular values of the map $\mu \mapsto n_\mu$ decrease on a space of square-integrable densities.

## Sources

- The result is derived here.
