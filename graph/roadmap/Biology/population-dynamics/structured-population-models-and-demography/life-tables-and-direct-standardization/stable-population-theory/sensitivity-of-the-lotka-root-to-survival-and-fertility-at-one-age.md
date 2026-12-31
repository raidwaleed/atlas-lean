# Sensitivity of the Lotka root to survival and fertility at one age

Let $\mu \ge 0$ be locally integrable on $[0, \infty)$, $l(a) = \exp(-\int_0^a \mu)$, and let $m \ge 0$ be measurable, such that $\varphi = l m$ is not almost everywhere zero and
$f(s) = \int_0^\infty e^{-sa} \varphi(a)\, da$ is finite for every real $s$. Let $r$ be the real root of $f(r) = 1$ given by [Lotka's characteristic equation](lotka-characteristic-equation-unique-real-root-r-0-iff-r0-1-dominance.md), and
$\bar A = \int_0^\infty a e^{-ra} \varphi(a)\, da$. Fix an age $x \ge 0$.

1. **Mortality impulse.** For $\varepsilon \ge 0$ let $r_\varepsilon$ be the real root of $\int_0^\infty e^{-sa} \varphi(a) e^{-\varepsilon \mathbf{1}[a \ge x]}\, da = 1$: the survivorship is multiplied by
   $e^{-\varepsilon}$ at all ages from $x$ on, as after an added mortality of total size $\varepsilon$ concentrated at age $x$. If $\int_x^\infty \varphi > 0$, it exists, $r_\varepsilon \to r$ for $\varepsilon \to 0$, and
   $\lim_{\varepsilon \downarrow 0} (r_\varepsilon - r)/\varepsilon = -\frac{1}{\bar A} \int_x^\infty e^{-ra} \varphi(a)\, da$;
   if $\int_x^\infty \varphi = 0$, then $r_\varepsilon = r$ for all $\varepsilon$.
2. **Fertility impulse.** For $\varepsilon \ge 0$ let $r'_\varepsilon$ be the real root of $f(s) + \varepsilon e^{-sx} l(x) = 1$: the net maternity is increased by $\varepsilon\, l(x)$ births concentrated at age $x$. For $\varepsilon < 1$ it exists, and
   $\lim_{\varepsilon \downarrow 0} (r'_\varepsilon - r)/\varepsilon = e^{-rx} l(x)/\bar A$.

Here $0 < \bar A < \infty$.

## Depends on

- [Lotka's characteristic equation](lotka-characteristic-equation-unique-real-root-r-0-iff-r0-1-dominance.md)

## Proof depends on

- [Lotka's characteristic equation](lotka-characteristic-equation-unique-real-root-r-0-iff-r0-1-dominance.md): for the mortality impulse, the perturbed equation is again the Lotka equation for the density $\varphi e^{-\varepsilon\mathbf 1[a\ge x]}$, so it has exactly one real root.
- Existence for the fertility impulse, where the linked theorem does not apply to the added point mass: $g_\varepsilon(s)=f(s)+\varepsilon e^{-sx}l(x)$ is continuous and strictly decreasing, tends to $\infty$ as $s\to-\infty$, and tends to $0$ as $s\to\infty$ if $x>0$ and to $\varepsilon<1$ if $x=0$ (then $l(0)=1$); so by the [intermediate value theorem](../../../../../Topology/ordered-topological-spaces/intermediate-value-theorem/intermediate-values-on-a-preconnected-domain.md) and strict decrease it takes the value $1$ exactly once.
- [Parameter derivative of an integral under a dominated derivative](../../../../../MeasureTheory/integration/differentiation-under-the-integral-sign/parameter-derivative-of-an-integral-under-a-dominated-derivative.md): for $|s-r|\le1$, $|\partial_s(e^{-sa}\varphi(a))|=ae^{-sa}\varphi(a)\le e^{-(r-2)a}\varphi(a)$, integrable as $f(r-2)<\infty$, so $f$ is differentiable near $r$ with $f'(s)=-\int_0^\infty ae^{-sa}\varphi(a)\,da$, continuous at $r$; in particular $0<\bar A=-f'(r)<\infty$, finite by this bound and positive as $\varphi$ is not almost everywhere zero and $a>0$ almost everywhere.
- Common dominator at the perturbed roots: once a perturbed root $s$ lies in $[r-1,r+1]$, $e^{-sa}\varphi(a)\le e^{-(r-1)a}\varphi(a)$, integrable, so dominated convergence applies along the perturbed roots (plain text).
- [Mean value theorem for real functions](../../../../../Analysis/real-functions/differential-calculus/mean-value-and-taylor-theorems/mean-value-theorem.md): the difference quotient of $f$ between $r$ and $r_\varepsilon$, with $f'(\xi)\to-\bar A$ as $\xi\to r$.
- [Dominated convergence theorem along a countably generated filter](../../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md): the limits of the perturbed transforms and of the derivative of $f$.

## Related results

- [Sensitivity of the Lotka root to bounded perturbations of mortality and fertility](sensitivity-of-the-lotka-root-to-bounded-perturbations.md): the derivatives for perturbations of $\mu$ and $m$ by bounded functions with compact support.
- [Hamilton's fecundity sensitivity](../../life-tables/has-deriv-at-root-fecundity.md) and [Hamilton's survival sensitivity](../../life-tables/has-deriv-at-root-log-survival.md): the discrete-age versions for life tables.

## Expansion

- Formalize the two limits.

## Sources

- The result is derived here. The two formulas are eqs. (3.22) and (3.25) of H. Caswell, *Sensitivity Analysis: Matrix Methods in Demography and Ecology*, Springer, 2019, Sec. 3.2,
  <https://doi.org/10.1007/978-3-030-10534-1> (not read; unverified).
