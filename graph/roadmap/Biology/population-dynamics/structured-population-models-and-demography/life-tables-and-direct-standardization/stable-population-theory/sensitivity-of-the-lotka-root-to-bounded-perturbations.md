# Sensitivity of the Lotka root to bounded perturbations of mortality and fertility

Let $\mu$, $l$, $m$, $\varphi=lm$, $f$, $r$ and $\bar A$ be as on the page on [sensitivity at one age](sensitivity-of-the-lotka-root-to-survival-and-fertility-at-one-age.md), with $f(s)<\infty$ for every real $s$ and $0<\bar A<\infty$. Let $h$ and $k$ be bounded measurable functions on $[0,\infty)$ vanishing outside $[0,A]$ for some $A\ge0$, and put $H(a)=\int_0^ah$.

1. **Mortality.** For real $\varepsilon$ with $\mu+\varepsilon h\ge0$, let $r_\varepsilon$ be the real root of $\int_0^\infty e^{-sa}\varphi(a)e^{-\varepsilon H(a)}\,da=1$, the [Lotka equation](lotka-characteristic-equation-unique-real-root-r-0-iff-r0-1-dominance.md) with mortality $\mu+\varepsilon h$. It exists for every admissible $\varepsilon$, and, along admissible nonzero $\varepsilon$, assuming $0$ is an accumulation point of them, $r_\varepsilon\to r$ and $\lim_{\varepsilon\to0}(r_\varepsilon-r)/\varepsilon=-\frac1{\bar A}\int_0^\infty e^{-ra}\varphi(a)H(a)\,da$.
2. **Fertility.** For real $\varepsilon$ with $m+\varepsilon k\ge0$ and $\varphi+\varepsilon lk$ not almost everywhere zero, let $r'_\varepsilon$ be the real root of $f(s)+\varepsilon\int_0^\infty e^{-sa}l(a)k(a)\,da=1$. Then, for $|\varepsilon|$ small, the root exists, and along admissible nonzero $\varepsilon$, assuming $0$ is an accumulation point of them, $r'_\varepsilon\to r$ and $\lim_{\varepsilon\to0}(r'_\varepsilon-r)/\varepsilon=\frac1{\bar A}\int_0^\infty e^{-ra}l(a)k(a)\,da$.

## Depends on

- [Lotka's characteristic equation](lotka-characteristic-equation-unique-real-root-r-0-iff-r0-1-dominance.md)
- [Sensitivity of the Lotka root to survival and fertility at one age](sensitivity-of-the-lotka-root-to-survival-and-fertility-at-one-age.md), for the setting

## Proof depends on

- [Lotka's characteristic equation](lotka-characteristic-equation-unique-real-root-r-0-iff-r0-1-dominance.md): each perturbed equation has exactly one real root, as its left side is again a Laplace transform of a nonnegative, not almost everywhere zero function, finite for every real $s$.
- $|H(a)|\le A\|h\|_\infty$ for all $a$, so $e^{-\varepsilon H}$ lies between $e^{-|\varepsilon|A\|h\|_\infty}$ and $e^{|\varepsilon|A\|h\|_\infty}$; and $|lk|\le\|k\|_\infty$ vanishes outside $[0,A]$ (plain text).
- Location of the root: fix $0<\delta\le1$; then $f(r-\delta)>1>f(r+\delta)$. For mortality, the perturbed transform lies between $e^{\mp|\varepsilon|A\|h\|_\infty}f$, so for $|\varepsilon|$ small it is $>1$ at $r-\delta$ and $<1$ at $r+\delta$. For fertility, the added term $\varepsilon\int_0^Ae^{-sa}l(a)k(a)\,da$ is at most $|\varepsilon|\,\|k\|_\infty\int_0^Ae^{-(r-1)a}da$ in absolute value for $s\in[r-\delta,r+\delta]$, so again the perturbed left side is $>1$ at $r-\delta$ and $<1$ at $r+\delta$ for $|\varepsilon|$ small; being continuous and strictly decreasing, it has its root in $(r-\delta,r+\delta)$, by the [intermediate value theorem](../../../../../Topology/ordered-topological-spaces/intermediate-value-theorem/intermediate-values-on-a-preconnected-domain.md) (plain text otherwise).
- [Mean value theorem for real functions](../../../../../Analysis/real-functions/differential-calculus/mean-value-and-taylor-theorems/mean-value-theorem.md): $f(r_\varepsilon)-f(r)=f'(\xi_\varepsilon)(r_\varepsilon-r)$ with $\xi_\varepsilon$ between $r$ and $r_\varepsilon$, and $f'(\xi)\to-\bar A$ as $\xi\to r$.
- [Dominated convergence theorem along a countably generated filter](../../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md): $(e^{-\varepsilon H}-1)/\varepsilon\to-H$ pointwise, dominated by $A\|h\|_\infty e^{A\|h\|_\infty}$ for $|\varepsilon|\le1$, against the common dominator $e^{-(r-1)a}\varphi(a)$ at the perturbed roots in $[r-1,r+1]$; and $e^{-sa}l(a)k(a)\to e^{-ra}l(a)k(a)$, dominated by $\|k\|_\infty e^{-(r-1)a}\mathbf 1_{[0,A]}(a)$ for such $s$, an integrable function.
- [Parameter derivative of an integral under a dominated derivative](../../../../../MeasureTheory/integration/differentiation-under-the-integral-sign/parameter-derivative-of-an-integral-under-a-dominated-derivative.md): for $|s-r|\le1$, $|\partial_s(e^{-sa}\varphi(a))|=ae^{-sa}\varphi(a)\le e^{-(r-2)a}\varphi(a)$, integrable as $f(r-2)<\infty$, so $f$ is differentiable near $r$ with $f'(s)=-\int_0^\infty ae^{-sa}\varphi(a)\,da$, continuous at $r$; in particular $0<\bar A=-f'(r)<\infty$, finite by this bound and positive as $\varphi$ is not almost everywhere zero and $a>0$ almost everywhere.
- Common dominator at the perturbed roots: once a perturbed root $s$ lies in $[r-1,r+1]$, $e^{-sa}\varphi(a)\le e^{-(r-1)a}\varphi(a)$, integrable, so dominated convergence applies along the perturbed roots (plain text).

## Expansion

- Formalize the two limits.

## Sources

- The result is derived here.
