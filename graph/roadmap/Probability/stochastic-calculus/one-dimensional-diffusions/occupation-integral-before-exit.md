# Occupation integral before exit from an interval

Let $X$ be a regular one-dimensional diffusion without interior killing on
$(a,b)$, started at $p\in(a,b)$. Assume continuous drift and continuous
strictly positive infinitesimal variance in the interior, finite scale limits
$S(a),S(b)$ and two accessible endpoints. Write $T^*=\inf\{t\ge0:X_t\notin(a,b)\}$.
Use the [interval Green density](interval-green-density.md) $G_{a,b}$,
with the speed density already included.

For nonnegative measurable $f$, the formula below is the
[Green-function occupation identity](../../../Biology/population-genetics/diffusion-theory/selection-duality-and-general-one-dimensional-di/green-function-occupation-times-and-mean-exit-ti.md)
in $[0,\infty]$, with $m(dy)=m(\xi)\,d\xi$ in the variable $\xi$.

For signed continuous $f:(a,b)\to\mathbb R$ with
$\int_a^b G_{a,b}(p,\xi)|f(\xi)|\,d\xi<\infty$, the identity extends to

$$\mathbb E_p\!\int_0^{T^*}f(X_t)\,dt
=\int_a^b K_{a,b}(p,\xi)f(\xi)m(\xi)\,d\xi
=\int_a^b G_{a,b}(p,\xi)f(\xi)\,d\xi,$$

with all terms finite. The integrability condition holds for every bounded
continuous $f$.

## Depends on

- [Green density on a stopping interval](interval-green-density.md)
- [Scale and first exit from an interval](../../../Biology/population-genetics/diffusion-theory/selection-duality-and-general-one-dimensional-di/scale-function-and-exit-probabilities-for-one-di.md)
- [Backward generator of a one-dimensional diffusion](../../../Biology/population-genetics/diffusion-theory/selection-duality-and-general-one-dimensional-di/diffusion-generator.md)
- [Martingale problems](../../markov-chains/martingale-problems/martingale-problems-generic-definition.md)
- [Probability measure](../../foundations/probability-measures/is-probability-measure.md)
- [Filtrations and stopping times](../../martingales/stopping-times-and-martingale-problems/filtrations-and-stopping-times.md)
- [Absolute continuity of a measure with a density](../../../MeasureTheory/absolute-continuity-densities/measures-with-a-density/with-density-absolutely-continuous.md)
- [Speed density of a one-dimensional diffusion](../../../Biology/population-genetics/diffusion-theory/scale-and-speed-of-one-dimensional-diffusions/speed-density.md)
- [Continuous map between topological spaces](../../../Topology/topological-spaces/continuous-map.md)
- [Measurable function](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)
- [Borel σ-algebra](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md)
- [Lebesgue measure on the real line](../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/lebesgue-measure.md)
- [Lebesgue integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lebesgue-integral.md)
- [Bochner integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)
- [An integrable function](../../../MeasureTheory/integration/bochner-integration-and-integrability/bochner-integrability/an-integrable-function.md)
- [Using the restricted measure](../../../MeasureTheory/integration/bochner-integration-and-integrability/integrability-on-a-set/using-the-restricted-measure.md)
- [Expected value of a random variable](../../foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)

## Proof depends on

- [Green function, occupation times and mean exit times of a one-dimensional diffusion](../../../Biology/population-genetics/diffusion-theory/selection-duality-and-general-one-dimensional-di/green-function-occupation-times-and-mean-exit-ti.md): use the nonnegative identity for the absolute value and both parts. The mean exit time is the integral of the Green kernel against the speed measure.
- [Accessible endpoints give almost sure exit with finite mean exit time](../../../Biology/population-genetics/diffusion-theory/selection-duality-and-general-one-dimensional-di/finite-accessibility-integrals-at-both-endpoints.md): part 1 gives the weighted integrability hypothesis for the mean exit formula; the final conclusion gives almost sure exit.
- [Continuous maps are Borel measurable](../../../MeasureTheory/measurable-spaces/borel-algebras-and-continuous-maps/continuous-maps-are-borel-measurable/borel-measurable.md): apply to the test and to the paths before exit.
- [Hitting times of closed sets by continuous adapted processes are stopping times](../../markov-chains/finite-continuous-time-markov-chains/hitting-times-of-finite-continuous-time-markov-c/hitting-times-of-closed-sets-by-continuous-adapt.md): the exit is the first hit of the boundary for the continuous process stopped there.
- [Almost-everywhere equality in the lower integral](../../../Analysis/harmonic-analysis/real-variable-methods/fractional-integration-and-riesz-potentials/almost-everywhere-equality-in-the-lower-integral.md)
- [Bochner integral under almost everywhere equality](../../../Analysis/harmonic-analysis/real-variable-methods/fractional-maximal-averages-of-sobolev-gradients/integral-unchanged-by-null-modification.md)
- [Lebesgue measure of a closed interval](../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/closed-interval.md): the exit instant alone has Lebesgue measure zero.
- [Integrating against a measure with a density](../../../MeasureTheory/absolute-continuity-densities/measures-with-a-density/lintegral-with-density-eq-lintegral-mul.md): pass from speed measure to Lebesgue measure once, giving $G_{a,b}=K_{a,b}m$.
- [Signed tests for an occupation density](signed-tests-for-an-occupation-density.md): take $w(\xi)=G_{a,b}(p,\xi)$ and $\tau=T^*$.
- [Monotonicity of the integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral-mono.md): for $|f|\le C$ bound the absolute integrand by $C G_{a,b}(p,\cdot)$.
- [Lower integral of a finite constant multiple](../../../Analysis/harmonic-analysis/real-variable-methods/fractional-integration-and-riesz-potentials/lower-integral-of-a-finite-constant-multiple.md)

## Expansion

Work on $[0,T^*)$ so that the test needs no value at an endpoint. First
identify the expected absolute occupation with the weighted integral of
$|f|$. For bounded tests use the finite mass of the Green density at the
starting point, not finiteness of the speed measure.

## Sources

Only the extension to absolutely integrable signed tests is derived here.

- S. Karlin and H. M. Taylor, *A Second Course in Stochastic Processes*, Academic Press, New York, 1981, Chapter 15 (functionals of the diffusion stopped on leaving an interval, and the Green's function in terms of the scale function and speed density).
- R. Durrett, *Probability Models for DNA Sequence Evolution*, 2nd ed., Springer, New York (2008), Chapter 7, Sections 7.3–7.7 (the diffusion facts cited above from Karlin and Taylor, Chapter 15). <https://doi.org/10.1007/978-0-387-78168-6>
