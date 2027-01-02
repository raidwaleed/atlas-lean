# High-frequency cooling data as a two-atom moment problem

A homogeneous rod of known length $L>0$ and unit volumetric heat capacity has diffusivity $\kappa>0$ and finite end conductances $a,b\ge0$ to surroundings at temperature zero. Its temperature satisfies

$$
u_t=\kappa u_{xx},\qquad \kappa u_x(0,t)=a u(0,t),\qquad -\kappa u_x(L,t)=b u(L,t).
$$

Take the heat semigroup for these separated boundary conditions with initial temperature one in $L^2(0,L)$. Thus a mode of $-\kappa\,d^2/dx^2$ with eigenvalue $\lambda$ evolves by the factor $e^{-\lambda t}$. No compatibility at the initial corners is required. In known time units observe only the total heat, and take its one-sided Laplace transform:

$$
H(t)=\int_0^L u(x,t)\,dx\quad(t>0),\qquad
\widehat H(s)=\int_0^\infty e^{-st}H(t)\,dt\quad(s>0).
$$

Write $h_1=a$ and $h_2=b$. As $s\to+\infty$,

$$
s\big(L-s\widehat H(s)\big)
=\sum_{i=1}^2\frac{h_i}{1+h_i/\sqrt{\kappa s}}
+O\big(e^{-L\sqrt{s/\kappa}}\big).
$$

For every integer $j\ge0$, the coefficient of $s^{-j/2}$ in this asymptotic expansion is $(-1)^j\int y^j\,d\mu(y)$, where

$$
\mu=\sum_{i:\,h_i>0} h_i\,\delta_{h_i/\sqrt\kappa}.
$$

Here $\delta_y$ is unit mass at $y$. A common positive conductance contributes twice at the same location, and an insulated end contributes nothing. The four coefficients for $j=0,1,2,3$ determine $\mu$ uniquely among finite nonnegative measures on $[0,\infty)$ supported on at most two points.

## Depends on

- [Regular Sturm–Liouville operator with separated boundary conditions](separated-boundary-operator.md): the spatial operator with a Neumann condition at each insulated end.
- [A derivative vector at a point](../../../../calculus-in-normed-spaces/frechet-derivatives/derivatives-of-functions-of-one-variable/a-derivative-vector-at-a-point.md)
- [The one-sided Laplace transform](../../../../harmonic-analysis/integral-transforms/laplace-transform/laplace.md)
- [Point mass on a measurable set](../../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/dirac-measure.md)

## Proof depends on

- [Spectral theorem for regular Sturm–Liouville problems](eigenfunction-basis.md)
- [The quadratic form of a regular Sturm–Liouville operator on its domain](form-identity-on-the-operator-domain.md)
- [Monotone convergence theorem](../../../../../MeasureTheory/integration/monotone-convergence-theorem/monotone-convergence-integrals.md)
- [Integral of a decaying exponential on a half-line](../../../../real-functions/integration/evaluations-of-definite-and-improper-integrals/improper-integrals/integral-of-a-decaying-exponential-on-a-half-line.md)
- [Exponential decay dominates each fixed natural power](../../../../operator-theory/compact-and-fredholm/ill-posed-problems-and-regularization/ill-posed-equations-and-spectral-regularization/power-times-decaying-exponential.md)
- [Vandermonde determinant](../../../../../Algebra/zeros-of-polynomials/l1-norm-and-root-bounds-for-polynomials/graph-products-of-root-distances/vandermonde-determinant.md)

## Expansion

- Relate the termwise transform of the heat expansion to the integral of the Robin resolvent applied to one, using Green's identity.
- Estimate the interaction between the two ends and separate the successive coefficients in powers of $s^{-1/2}$.
- Compare two candidate measures on the union of their supports.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=219), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026), §6.1.1, (6.1.1), (6.1.3)–(6.1.5), printed p. 209 (not read; unverified), for the interval heat equation, initial data and separated time factor; §6.1.3(b),(e) and §6.1.4, printed p. 212 (not read; unverified), for the Neumann and Robin alternatives and the constant Neumann mode.
- The asymptotic formula and recovery of the measure are derived here.
