# Arrival from arithmetic samples of Gaussian and Laplace wave averages

Let $A\ge 0$ be self-adjoint on a complex Hilbert space $H$. Let
$P:X\to H$ and $Q:H\to Y$ be bounded linear maps between complex
Hilbert spaces. For the wave with initial displacement supplied by
$P$ and zero initial velocity, define its observed displacement and
first arrival by

$$
W(r)=Q\cos(r\sqrt A)P,\qquad
d=\inf\{r\ge 0: W(r)\ne 0\},\qquad \inf\varnothing=\infty.
$$

The delay $d$ is the end of the initial interval of silence. If
$0 < d < \infty$, then $W(d)=0$.

For $s>0$ put $L(s)=sQ(A+s^2I)^{-1}P$ and $G(s)=Qe^{-A/(4s)}P$.
The following identities hold after pairing with any $x\in X$ and
$y\in Y$:

$$
L(s)=\int_0^\infty e^{-sr}W(r)\,dr,\qquad
G(s)=2\sqrt{\frac{s}{\pi}}\int_0^\infty e^{-sr^2}W(r)\,dr.
$$

In operator norm,

$$
\|L(s)\|\le\|Q\|\|P\|\frac{e^{-sd}}{s},\qquad
\|G(s)\|\le\|Q\|\|P\|\operatorname{erfc}(\sqrt{s}\,d),
$$

where $\operatorname{erfc}(a)=2\pi^{-1/2}\int_a^\infty e^{-u^2}\,du$.
Both bounds are zero at infinite delay.

On every arithmetic progression $s_n=s_0+nh$ with $s_0,h>0$,

$$
\limsup_{n\to\infty}\frac{\log\|L(s_n)\|}{s_n}=-d,\qquad
\limsup_{n\to\infty}\frac{\log\|G(s_n)\|}{s_n}=-d^2.
$$

Here $\log 0=-\infty$. Both rates are zero when $d=0$ and both are
$-\infty$ when $d=\infty$. No positivity of the observed transfer,
finite propagation assumption or operator-norm continuity of $W$ is
required.

## Depends on

- [Spectral resolution and measurable calculus](../../../../operator-theory/spectral-theory/spectral-measures-and-integrals/unbounded-self-adjoint-and-trace-class-operators.md)
- [Bounded linear operators and the operator norm](../../../../operator-theory/bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-linear-operator.md)
- [Complementary error function](../../../parabolic-equations/heat-equation/fick-diffusion/erfc.md)

## Proof depends on

- [Dominated convergence](../../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)
- [Fubini's theorem for iterated integrals](../../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/integral-integral-swap.md)
- [Laplace transforms of a constant and of a cosine](../../../../ordinary-differential-equations/mechanical-and-engineering-models/undamped-oscillator-response/laplace-transforms-of-a-constant-and-a-cosine.md)
- [Gaussian integral](../../../../real-functions/integration/elementary-derivatives-and-integrals/integrable-and-integral-gaussian.md)
- [Cosine integral of the Gaussian](../../../../harmonic-analysis/dispersive-equations-and-bourgain-spaces/cosine-integral-of-the-gaussian.md)
- [Cauchy–Hadamard formula for a complex power series](../../../../sequences-and-series/power-series/cauchy-hadamard-complex-power-series.md)
- [Identity theorem for holomorphic maps](../../../../../Geometry/differential-geometry/differentiable-manifolds/complex-geometry/identity-and-open-mapping-theorems-for-holomorph/eq-of-frequently-eq.md)
- [Two-sided Stieltjes inversion for a complex measure](../../../../harmonic-analysis/integral-transforms/two-sided-stieltjes-inversion-for-a-complex-measure.md)

## Expansion

Recover the top of the support of a complex measure on $[0,1]$ from
the root limsup of its moments. Apply this to the two scalar transforms
of a continuous wave entry. Pass to operator norms without assuming
that one fixed entry realizes the earliest arrival.

## Related topics

- [Sine propagator for an abstract wave equation](abstract-wave-sine-propagator.md), for the initial velocity.

## Sources

The recovery formulas and bounds are derived here.

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, 2nd ed.](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=160), §5.1, Problem 5.3, (5.8)–(5.10), printed pp. 148–149 (not read; unverified), for the abstract wave equation and the cosine convention for initial displacement.
