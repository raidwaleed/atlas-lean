# Well-posedness of radiative transfer in a scattering gray slab

This node covers the plane-parallel radiative transfer equation with isotropic scattering. Let $\tau_0 > 0$, $\omega \in [0, 1)$, let
$I_b$ be bounded and measurable on $[0, \tau_0]$, and let the incoming intensities $I^-(\mu)$ for $\mu > 0$ at $\tau = 0$ and $I^+(\mu)$ for
$\mu < 0$ at $\tau = \tau_0$ be bounded and measurable. Then there is exactly one $I \in L^\infty([0, \tau_0] \times [-1, 1])$, up to
equality almost everywhere, such that for almost every $\mu \ne 0$ the function $\tau \mapsto I(\tau, \mu)$ is absolutely continuous and
satisfies, for almost every $\tau$,

$$\mu\,\frac{\partial I}{\partial\tau} + I = (1 - \omega)I_b(\tau) + \frac{\omega}{2}\int_{-1}^{1} I(\tau, \mu')\,d\mu',$$

with $I(0, \mu) = I^-(\mu)$ for almost every $\mu > 0$ and $I(\tau_0, \mu) = I^+(\mu)$ for almost every $\mu < 0$. The source iteration that solves the transport equation with the previous iterate in the scattering integral
converges to it in $L^\infty$, with error decreasing at least by the factor $\omega$ per step.

The theorem does not cover nongray media, anisotropic scattering or coupling to the energy equation.

## Depends on

- [Measurable function](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md), for the source and inflow data.
- [The space $L^p$ of a measure](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md), for the intensity and its essential supremum norm at $p=\infty$.
- [Absolutely continuous function on an interval](../../../MeasureTheory/real-functions/absolutely-continuous-functions/absolute-continuity-on-an-interval/absolutely-continuous-on-interval.md), for the depth profiles at fixed direction.
- [Bochner integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md), for the angular integral over $[-1,1]$.

## Proof depends on

- [Strong measurability of a parameter-dependent Bochner integral](../../../MeasureTheory/integration/product-measures-and-iterated-integrals/strong-measurability-of-a-parameter-dependent-bochner-integral.md), for measurability of the ray integrals and angular averages.
- [Almost-everywhere properties pass to almost every section](../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/almost-everywhere-properties-pass-to-almost-every-section.md), for bounds and equality almost everywhere on angular sections.
- [Product measure by horizontal sections](../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/product-measure-horizontal.md), for equality on the slab from equality on almost every ray.
- [Absolute continuity of a Lipschitz map on an interval](../../../MeasureTheory/real-functions/absolutely-continuous-functions/absolute-continuity-of-a-lipschitz-map-on-an-interval.md), for absolute continuity of the characteristic profiles.
- [Almost-everywhere derivative of a Banach-valued interval integral](../../real-functions/integration/ae-derivative-of-a-banach-valued-interval-integral.md), for the depth derivative with a bounded measurable source.
- [Fundamental theorem of calculus for absolutely continuous functions](../../../MeasureTheory/real-functions/absolutely-continuous-functions/fundamental-theorem-of-calculus/fundamental-theorem-of-calculus-for-absolutely-continuous-functions.md), for the characteristic formula with prescribed inflow.
- [Bounding an interval integral by an integrable function](../../harmonic-analysis/fourier-series/convergence-of-fourier-series/insulated-interval/interval-integral-bound-by-an-integrable-function.md), for the response to a source difference along a ray.
- [Norm of an integral under a constant bound](../../harmonic-analysis/real-variable-methods/fractional-maximal-averages-of-sobolev-gradients/integral-norm-under-a-constant-bound.md), for the sup norm bound on differences of angular averages.
- [$L^p$ is complete for $1 \le p \le \infty$](../../../MeasureTheory/lp-spaces/completeness-of-lp-spaces/inst-complete-space.md), for completeness of the intensity space.
- [Contracting map](../../fixed-point-theory/banach-contraction-principle/contracting-with.md), for the one-step error bound with factor $\omega$.
- [Fixed points of maps contracting on a complete invariant set](../../fixed-point-theory/banach-contraction-principle/exists-fixed-point-in-complete-invariant-set.md), for existence, convergence and the geometric error bound on the whole space.
- [Banach's fixed-point theorem: uniqueness](../../fixed-point-theory/banach-contraction-principle/fixed-point-unique.md), for uniqueness of the intensity class.

## Sources

- M. F. Modest, *Radiative Heat Transfer*, 3rd edition, Academic Press, 2013, for the radiative transfer equation in participating media.
