# Weak moving interfaces and initial measures of the finite-mass power-law family

Let $m>-2$ with $m\ne0$ and $a=1/(m+2)$. For $M>0$ let $F_C$ be the
[power-law profile of mass $M$](power-law-similarity-profiles-with-prescribed-mass-and-exact-moment-range.md).
For $x\in\mathbb R$ and $t>0$ set

$$
u(x,t)=t^{-a}F_C(xt^{-a}),\qquad J(x,t)=-a\frac{x}{t}u(x,t).
$$

The function $u$ is continuous and nonnegative, with $\int_{\mathbb R}u(x,t)\,dx=M$ at every positive time.
It solves $u_t=(u^m u_x)_x$ on $\mathbb R\times(0,\infty)$ in the following sense.

- If $m>0$, the support at time $t$ is $[-\xi_0 t^a,\xi_0 t^a]$ with $\xi_0=\sqrt{2C/(ma)}$.
  Off the two curves $x=\pm\xi_0 t^a$, the spatial derivative exists and $u^m u_x=J$.
  The flux extends continuously by zero at both edges and is locally bounded, even when the interior slope is unbounded.
- If $-2\lt m\lt0$, then $u$ is strictly positive and smooth everywhere for $t>0$, with $u^m u_x=J$ and $u_t=J_x$ pointwise.

In both cases, for every smooth test function $\varphi$ compactly supported in $\mathbb R\times(0,\infty)$,

$$
\int_0^\infty\!\int_{\mathbb R}\bigl(u\varphi_t-J\varphi_x\bigr)\,dx\,dt=0.
$$

As $t\downarrow0$ the measures $u(x,t)\,dx$ converge weakly to $M\delta_0$, where $\delta_0$ is unit mass at the origin.
That is, for every bounded continuous $f:\mathbb R\to\mathbb R$,

$$
\lim_{t\downarrow0}\int_{\mathbb R}f(x)u(x,t)\,dx=Mf(0).
$$

For $0\lt q\le1$, suppose in addition that $[f]_q=\sup_{x\ne y}|f(x)-f(y)|/|x-y|^q$ and the profile moment
$A_q(C)=\int_{\mathbb R}|\xi|^qF_C(\xi)\,d\xi$ are finite. Then

$$
\left|\int_{\mathbb R}f(x)u(x,t)\,dx-Mf(0)\right|\le [f]_q\,t^{aq} A_q(C).
$$

## Depends on

- [Power-law similarity profiles with prescribed mass and exact moment range](power-law-similarity-profiles-with-prescribed-mass-and-exact-moment-range.md), for the family and its moments
- [Test function on an open set](../../../elliptic-equations/weak-solutions-of-elliptic-equations/is-test-function-on.md)
- [The space $L^p$ of a measure](../../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md), for $p=1$
- [Point mass on a measurable set](../../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/dirac-measure.md)
- [Hölder continuity](../../../singularity-formation-for-the-euler-equations/holder.md)

## Proof depends on

- [Power-law similarity profiles with prescribed mass and exact moment range](power-law-similarity-profiles-with-prescribed-mass-and-exact-moment-range.md), for the first integral and finite mass
- [Chain rule for derivatives of functions of one variable over normed fields](../../../../calculus-in-normed-spaces/frechet-derivatives/chain-rule-holomorphic.md)
- [Change of variables in the Lebesgue integral on the line](../../../../real-functions/integration/change-of-variables-on-an-interval.md)
- [Fubini's theorem for iterated integrals](../../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/integral-integral-swap.md)
- [Integral of a derivative on an ordered interval](../../../../real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md)
- [Dominated convergence theorem along a countably generated filter](../../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)

## Related topics

- [Nonexistence of a nonzero finite-mass backward quadratic profile](nonexistence-of-a-nonzero-finite-mass-backward-quadratic-profile.md), for the equation with the opposite sign of diffusion when $m=1$
- [Moving-edge weak formulation for the quadratic similarity cap](moving-edge-weak-formulation-for-the-quadratic-similarity-cap.md), for the forward case $m=1$

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=134),
  University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, recorded access 11 December 2026),
  Problems to Chapter 3, Problem 11, printed p. 124 (not read; unverified),
  for the equation and finite-mass similarity problem, and Appendix 3.B, Example 3.B.1, p. 116 (not read; unverified), for the linear heat substitution.
- J. L. Vázquez, *The mathematical theories of diffusion: nonlinear and fractional diffusion*, Lecture Notes in Math. 2186 (2017), 205–278.
  In arXiv:1706.08241v1, §4.4, (4.6), p. 25 (not read; unverified), for the porous-medium profile, and §5.1, p. 33 (not read; unverified),
  for fast diffusion with $-1\lt m\lt0$, using the power $m+1$ of $u$ rather than the exponent $m$ on the coefficient of $u_x$.
- The moving-edge identity, the extension to $-2\lt m\le-1$, and the initial measure and its error bound are derived here.
