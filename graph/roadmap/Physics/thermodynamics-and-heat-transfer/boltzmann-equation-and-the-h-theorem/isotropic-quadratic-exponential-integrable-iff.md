# Integrability criterion for an isotropic quadratic exponential

Let $a,c\in\mathbb R$ and $b\in\mathbb R^3$. The function

$$
g(v)=\exp(a+b\cdot v+c|v|^2)
$$

is integrable with respect to Lebesgue measure on $\mathbb R^3$ if and only if
$c<0$. In particular, $c=0$ is excluded even when $b=0$.

For $c<0$, the Gaussian form identifies $g$ as a positive Maxwellian with finite
mass. For $c\ge 0$, the exponent stays bounded below on a family of disjoint unit
balls, so translation invariance and positivity of Lebesgue measure on open balls
force the integral to be infinite (including the constant case $c=0$, $b=0$ and the
linear case $c=0$, $b\ne 0$).

## Depends on

- [Integrable function](../../../MeasureTheory/integration/bochner-integration-and-integrability/bochner-integrability/an-integrable-function.md)
- [Maxwellian in velocity coordinates](../../../StatisticalMechanics/kinetic-theory-and-hydrodynamic-limits/boltzmann-theory-and-chapman-enskog/spatially-inhomogeneous-boltzmann-equation.md)

## Proof depends on

- [Gaussian form of an isotropic quadratic exponential](isotropic-quadratic-exponential-gaussian-form.md)
- [Hydrodynamic moments of a Maxwellian](hydrodynamic-moments-of-a-maxwellian.md),
  for finite mass when $c<0$.
- [Haar measure](../../../MeasureTheory/haar-measure/is-haar-measure.md),
  for translation invariance and positivity on open balls when $c\ge 0$.

## Sources

See the [equality-case references](README.md#sources) for the quadratic and
Gaussian forms. The integrability criterion is derived here.
