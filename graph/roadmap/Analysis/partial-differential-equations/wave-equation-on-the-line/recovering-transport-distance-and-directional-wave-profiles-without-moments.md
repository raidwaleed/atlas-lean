# Recovering transport distance and directional wave profiles without moments

Fix $T>0$. On the real line consider real distributional solutions of
$u_{tt}=c^2u_{xx}$ with constant $c>0$. The initial displacement is locally
absolutely continuous, with no decay condition. Both $u_x$ and $u_t$ are
continuous in time with values in $L^2(\mathbb R)$. An energy frame is the full
calibrated density, not an integrated energy or a signed displacement:

$$
e_j(x)=\tfrac12\bigl(u_t(x,jT)^2+c^2u_x(x,jT)^2\bigr),\qquad j=0,1,2.
$$

Write $\tau_b v(x)=v(x-b)$ and $a=cT$. The right and left directional energies
$f,g$ are the squares of the initial amplitudes $(u_t-cu_x)/2$ and
$(u_t+cu_x)/2$, respectively. They lie in $L^1(\mathbb R)$ and satisfy

$$
e_j=\tau_{ja}f+\tau_{-ja}g.
$$

All density and profile identities are up to Lebesgue null sets.

**Range test.** The following conditions are necessary and sufficient. First require nonnegative
integrable frames with the same mass $M=\int_{\mathbb R}e_j(x)\,dx$. If $M=0$,
every positive speed works, both directional energies vanish and the wave is
an arbitrary constant.

Suppose $M>0$. Use the Fourier convention
$\widehat v(\xi)=\int_{\mathbb R}e^{-i\xi x}v(x)\,dx$. The denominator below
is nonzero near zero. For a feasible triple the ratio there satisfies

$$
Q(\xi)=\frac{\widehat e_0(\xi)+\widehat e_2(\xi)}{2\widehat e_1(\xi)}
=\cos(a\xi).
$$

Require the following limit to exist as a finite positive real number and take
$a$ to be its positive square root:

$$
a^2=\lim_{\xi\to 0,\ \xi\ne 0}\frac{2(1-Q(\xi))}{\xi^2}.
$$

No first or second spatial moment is required. Set

$$
D=e_0-\tau_a e_1,\qquad
f=\sum_{m=0}^{\infty}\tau_{2ma}D,\qquad g=e_0-f.
$$

The series converges absolutely in $L^1(I)$ for every bounded interval $I$.
The remaining tests are

$$
0\le f\le e_0,\qquad e_2=\tau_{2a}f+\tau_{-2a}g.
$$

If the triple passes, $c=a/T$ and the two directional energies are unique.
When $c$ is given, a pair $e_0,e_1$ is feasible exactly when both are
nonnegative and integrable with equal mass and the same series with $a=cT$
gives $0\le f\le e_0$. This pair determines $f,g$ without the Fourier test.

**Initial data.** For any feasible record and compatible speed, choose independent measurable
signs $\sigma,\eta$ on the respective positive sets of $f,g$. Put
$r=\sigma\sqrt f$ and $l=\eta\sqrt g$, extending each by zero on its zero set.
All possible initial data, and only those, are

$$
u_t(\cdot,0)=r+l,\qquad
u(x,0)=C+\frac1c\int_0^x(l(y)-r(y))\,dy,\qquad C\in\mathbb R.
$$

## Depends on

- [Wave Energy](../riemann-problem-for-hyperbolic-systems/linear-hyperbolic-and-symmetric-systems/wave-energy.md), for the one-dimensional integrand with the factor $1/2$.
- [Action of a differential operator on distributions](../../distributions/distributional-derivatives/action-of-a-differential-operator-on-distributions.md)
- [Absolutely continuous function on an interval](../../../MeasureTheory/real-functions/absolutely-continuous-functions/absolute-continuity-on-an-interval/absolutely-continuous-on-interval.md)
- [The space $L^p$ of a measure](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md), with Lebesgue measure and $p=1,2$.
- [Fourier integral at an inverse continuous character](../../harmonic-analysis/continuous-character-fourier-integrals/fourier-integral.md), for $x\mapsto e^{i\xi x}$.

## Proof depends on

- [Constant distributions on an interval](../../distributions/distributional-derivatives/vanishing-derivatives-of-distributions/constant-distributions-on-an-interval.md), for the pairing with a translated test function.
- [Vanishing after every compactly supported smooth test](../../distributions/smooth-tests-detect-almost-everywhere-vanishing/vanishing-after-every-compactly-supported-smooth.md), to identify the transported amplitudes.
- [Smooth compactly supported functions are dense in $L^p$](../../../MeasureTheory/lp-spaces/density-of-smooth-functions-in-l/dense-has-compact-support-cont-diff.md) and [translation invariance of Lebesgue measure](../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/translation-invariance-of-lebesgue-measure/lebesgue-translation-invariance.md), for continuity of translations in $L^2$.
- [Right translation of the vector Fourier integral](../../harmonic-analysis/continuous-character-fourier-integrals/right-translation-of-the-vector-fourier-integral.md), with shift $-b$ for $\tau_b$.
- [Dominated convergence](../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md), for continuity of the Fourier transforms.
- [Sine quotient limit at zero](../../inequalities/hilbert-s-inequality/sine-quotient-limit-at-zero.md)
- [Fundamental theorem of calculus for absolutely continuous functions](../../../MeasureTheory/real-functions/absolutely-continuous-functions/fundamental-theorem-of-calculus/fundamental-theorem-of-calculus-for-absolutely-continuous-functions.md), for integration by parts along characteristics and the displacement constant.
- [Almost-everywhere differentiation of an indefinite integral](../../../MeasureTheory/differentiation-of-measures/real-line-differentiation/ae-has-deriv-at-integral-iic.md), applied after truncating the amplitudes to bounded intervals.

## Expansion

- Transport of a continuous $L^2$-valued distributional solution of $w_t+\kappa w_x=0$ by translation: $w(t)=\tau_{\kappa t}w(0)$.
- Distributional derivatives of $h(x+\kappa t)$ for a locally integrable or locally absolutely continuous $h$.

## Related topics

- [D'Alembert's formula for the wave equation on the line](d-alembert-s-formula.md) gives the classical unit-speed formula for smooth initial data.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=56), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026), §2.3.2, (2.3.2)–(2.3.7), printed p. 46 (not read; unverified), for the characteristic variables and the two traveling profiles; §2.7.1, (2.7.2)–(2.7.4), printed p. 88 (not read; unverified), for the energy density and flux conventions. The main result is derived here.
