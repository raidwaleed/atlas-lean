# One-sided visit deficits force an irrational rotation eigenvalue

Give $\mathbb T=\mathbb R/\mathbb Z$ normalized arclength and work on complex $L^2(\mathbb T)$. Fix $\alpha\in\mathbb R$, $0 < r < 1$ and $0 < \delta < 1$. Take the half-open gate $I=[0,\delta)$ in the representatives $[0,1)$. Write $M_w$ for multiplication by an essentially bounded weight $w$. At each unit-time sample, translate the profile and then multiply by $r$ on the gate:

$$
(R_\alpha f)(x)=f(x+\alpha),\qquad (M_w f)(x)=w(x)f(x),\qquad T=M_{r^{\mathbf 1_I}}R_\alpha.
$$

The sign of the shift refers to the profile, not the forward trajectory. Translating the gate does not change the power norms. For each integer $n\ge 0$ set

$$
N_n(x)=\sum_{j=0}^{n-1}\mathbf 1_I(x+j\alpha),\qquad
m_n=\operatorname*{ess\,inf}_{x\in\mathbb T}N_n(x),\qquad N_0=m_0=0.
$$

For every shift and all $n\ge 0$ the operator norm satisfies $\|T^n\|=r^{m_n}$. If $\alpha$ is irrational, then

$$
\lim_{n\to\infty}\frac{\log\|T^n\|}{n}=\delta\log r.
$$

For such an irrational shift, suppose the visit deficits $n\delta-m_n$ are bounded above, equivalently

$$
C_*:=\sup_{n\ge 0}r^{-n\delta}\|T^n\| < \infty.
$$

Then there exists $g\in L^2(\mathbb T)$ with $|g|=1$ almost everywhere and $R_\alpha g=e^{2\pi i\delta}g$. In particular $\delta\equiv k\alpha\pmod 1$ for some integer $k$.

For irrational $\alpha$ with no such integer $k$, the normalized norms $r^{-n\delta}\|T^n\|$ tend to infinity along a subsequence. Every strictly slower positive decay rate still admits a uniform bound: for each $0 < \lambda < -\delta\log r$ there exists $C_\lambda < \infty$ with $\|T^n\|\le C_\lambda e^{-\lambda n}$ for all $n\ge 0$.

## Depends on

- [Normalized Haar measure on the circle](../../../harmonic-analysis/fourier-series/fourier-basis-of-the-circle/normalized-haar.md)
- [Multiplication on complex $L^2$](../../../operator-theory/integral-and-multiplication/multiplication-operators-on-l/lp-mul-clm.md) and [the operator norm](../../../operator-theory/bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-linear-operator.md)
- [Essential supremum](../../../../MeasureTheory/lp-spaces/essential-supremum/ess-sup.md), with $m_n=-\operatorname*{ess\,sup}(-N_n)$

## Proof depends on

- [Isometry of measure-preserving pullback](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/pullback-by-a-measure-preserving-map-is-an-isometry.md) and [norm of a multiplication operator](../../../operator-theory/integral-and-multiplication/multiplication-operators-on-l/norm-lp-mul-clm-of-measurable.md)
- [Irrational visit frequencies for a periodically gated boundary damper](../../optimal-robust-and-adaptive-control/hyperbolic-pde-boundary-stabilization/sharp-decay-of-a-periodically-gated-boundary-damper.md): the same half-open gate counts satisfy $m_n/n\to\delta$.
- [Circle characters under rotation](../../../../Dynamics/low-dimensional-dynamics/circle-homeomorphisms/circle-rotation-character-eigenvalues.md), [finite geometric sums](../../../sequences-and-series/convergence/limits-of-specific-sequences-and-partial-sums/geom-sum-eq.md) and [Fejér's uniform approximation theorem](../../../harmonic-analysis/fourier-series/summability-kernels/fej-r-kernel-and-fej-r-s-theorem/fejer-uniform-convergence.md)
- [Invariance of the integral](../../../../Dynamics/ergodic-theory/ergodic-theorems-and-averages/kingman-s-subadditive-ergodic-theorem/integral-comp-measure-preserving.md) and [almost everywhere vanishing of a nonnegative function of integral zero](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral-eq-zero-iff.md)
- [Fourier coefficients on the circle](../../../harmonic-analysis/fourier-series/fourier-basis-of-the-circle/coefficient.md) and [Fourier convergence in $L^2$](../../../harmonic-analysis/fourier-series/convergence-of-fourier-series/fourier-series-converges-in-l2.md)

## Related topics

- [Kesten's theorem on intervals of bounded remainder](../../../../NumberTheory/diophantine-approximation/uniform-distribution-metric/bounded-remainder-sets/bounded-remainder-interval-length-holds.md) concerns a two-sided discrepancy bound along a specified orbit.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=38), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, original access date 11 December 2026), §2.1.2, (2.1.4)–(2.1.5), printed p. 28 (not read; unverified), for the constant-speed translation between pulses.

The main result is derived here.
