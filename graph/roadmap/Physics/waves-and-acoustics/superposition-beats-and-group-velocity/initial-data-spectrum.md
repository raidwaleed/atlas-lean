# Initial-data spectrum on a single dispersion branch

Take a Schwartz initial profile $f:\mathbb R\to\mathbb C$ on the line. Choose a continuous real dispersion branch $\omega:\mathbb R\to\mathbb R$ for the angular wavenumber $k$. Use the spatial harmonics $e^{ikx}$ at position $x$, with $i^2=-1$. The initial amplitude per unit wavenumber is

$$
A(k)=\frac{1}{2\pi}\int_{\mathbb R}f(s)e^{-iks}\,ds.
$$

In the linear model, each harmonic has an amplitude $b(k,t)$ differentiable in time $t\in\mathbb R$ and governed by

$$
\partial_t b(k,t)=-i\omega(k)b(k,t),\qquad b(k,0)=A(k).
$$

Then $b(k,t)=A(k)e^{-i\omega(k)t}$ is the unique solution for each $k$. Summing the harmonics gives an absolutely convergent integral for the field $u$:

$$
u(x,t)=\int_{\mathbb R} b(k,t)e^{ikx}\,dk
      =\int_{\mathbb R} A(k)e^{i(kx-\omega(k)t)}\,dk,
\qquad u(x,0)=f(x).
$$

No restriction to a finite band of wavenumbers is required.

## Depends on

- [Continuous map between topological spaces](../../../Topology/topological-spaces/continuous-map.md) for $\omega$.
- [Fréchet differentiability at a point](../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/fr-chet-differentiability/differentiability-at-a-point.md) over $\mathbb R$ for the time dependence of $b$.
- [Schwartz functions and their seminorm topology](../../../Analysis/distributions/tempered-distributions/definitions-and-examples/schwartz-space.md)
- [Lebesgue integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lebesgue-integral.md)

## Proof depends on

- [Fourier transform on the Schwartz space](../../../Analysis/harmonic-analysis/fourier-transform/fourier-transform-clm.md)
- [Integrability from polynomial decay](../../../Analysis/partial-differential-equations/elliptic-equations/ornstein-uhlenbeck-uniqueness/integrable-of-poly-decay.md)
- [Change of variables on an injective differentiable image](../../../Analysis/real-functions/multivariable-calculus/integration-in-several-variables/change-of-variables-on-an-injective-differentiable-image.md) with $k\mapsto k/(2\pi)$ on $\mathbb R$.
- [Fourier inversion formula](../../../Analysis/harmonic-analysis/fourier-transform/fourier-inv-fourier-eq.md)
- [Derivative of the exponential curve in a Banach algebra](../../../Analysis/ordinary-differential-equations/one-parameter-groups-of-matrices/derivative-of-the-exponential-curve-in-a-banach-algebra.md)
- [Derivative of a product of functions with values in a normed algebra](../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-of-a-product-in-a-normed-algebra.md)
- [Mean value theorem for real functions](../../../Analysis/real-functions/differential-calculus/mean-value-and-taylor-theorems/mean-value-theorem.md) applied componentwise to the integrating-factor product.

## Related topics

- [Group velocity of a narrow-band wave packet](group-velocity-of-a-wave-packet.md)
- [Cauchy–Poisson Fourier solution for an initial elevation in deep water](cauchy-poisson-initial-elevation.md)

## Sources

- M. Ruzhansky and M. Sugimoto, [*Smoothing estimates for non-dispersive equations*](https://biblio.ugent.be/publication/8585370/file/8585371.pdf), Mathematische Annalen 365 (2016), §1, (1.1), p. 242, and opening of §2, p. 246 (evolution by the multiplier $e^{ita(\xi)}$ for real $a$); Appendix A.1, (5.2), p. 263 (Fourier convention). Here $n=1$, $a(k)=-\omega(k)$ and the initial datum is $f$. The factor $1/(2\pi)$ is included in $A$. We take a continuous symbol and Schwartz data, and assert the equation only for the individual modes, not a smoothing estimate.
- Mathlib, [exponential curve derivative](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Exponential.lean#L381-L386) and [uniqueness for an ordinary differential equation](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/ODE/ExistUnique.lean#L339-L351), with time real and state complex. For fixed $k$ the coefficient $-i\omega(k)$ acts by multiplication with Lipschitz constant $|\omega(k)|$.
- Mathlib, [Schwartz transform](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Distribution/SchwartzSpace/Fourier.lean#L48-L57), [real scaling of the integral](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/Haar/NormedSpace.lean#L151-L157) and [Fourier inversion](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Fourier/Inversion.lean#L166-L179). For the initial value, Mathlib's frequency variable is $k/(2\pi)$.
- D. Tong, Fluid Mechanics, Cambridge lecture notes, 10 June 2026, §4.1.2, p. 118, unnumbered integral before (4.14) (not read; unverified).
- For comparison only: T. Tao, [*Nonlinear dispersive equations: local and global analysis*](https://www.math.ucla.edu/~tao/preprints/chapter.pdf), UCLA draft excerpt, PDF metadata dated 8 October 2007, §2.1, (2.11)–(2.12), p. 63; §2.6, pp. 100–101; Appendix A, p. 329. The factor in the inverse transform on p. 329 is absent in (2.12). This draft is not used to establish the theorem.
