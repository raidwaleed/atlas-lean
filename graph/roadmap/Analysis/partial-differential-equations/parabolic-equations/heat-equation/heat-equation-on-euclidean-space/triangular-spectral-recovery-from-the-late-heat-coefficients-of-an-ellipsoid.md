# Triangular spectral recovery from the late heat coefficients of an ellipsoid

Let $B_d$ be the Euclidean unit ball in unknown integer dimension $d\ge1$.
Let $Q,D$ be real symmetric positive definite $d\times d$ matrices, with positive
definite square roots. For $c\in\mathbb R^d$ set $E=c+Q^{1/2}B_d$, $V=|E|$ and
$S=D^{-1/2}QD^{-1/2}$. Here $|E|$ denotes Lebesgue volume.

For $u_t=\operatorname{div}(D\nabla u)$ with initial temperature $\mathbf 1_E$ on
all of $\mathbb R^d$, take the heat semigroup solution. With $G$ a standard real
Gaussian vector, the unnormalized retained heat at time $t>0$ is

$$
H(t)=\int_E u(t,x)\,dx,\qquad
u(t,x)=\mathbb E\bigl[\mathbf 1_E(x+\sqrt{2t}\,D^{1/2}G)\bigr].
$$

There is no absorbing boundary. Let $U,U'$ be independent uniform points of $B_d$
and let $\theta$ be uniform on the unit sphere, with the two signs equally likely
when $d=1$. For integers $k\ge0$ put

$$
R_k=\mathbb E\bigl[\|U-U'\|^{2k}\bigr],\qquad m_k=\mathbb E\bigl[(\theta^\top S\theta)^k\bigr],
\qquad L=\frac{V^2}{\sqrt{\det D}}.
$$

The retained heat has the convergent expansion

$$
H(t)=\frac{L}{(4\pi t)^{d/2}}
\sum_{k=0}^\infty\frac{R_k m_k}{k!}\left(-\frac{1}{4t}\right)^k.
$$

Here $R_0=m_0=1$ and the positive radial factors depend only on $d$:

$$
\frac{R_k}{R_{k-1}}=\frac{2(d+2k-2)(d+2k-1)}{(d+2k)(d+k)}\qquad(k\ge1).
$$

For $z$ near zero the directional moments satisfy

$$
\left(\sum_{k=0}^\infty\frac{(d/2)_k}{k!}m_k z^k\right)^{-2}=\det(I-zS),
\qquad (a)_k=\prod_{j=0}^{k-1}(a+j),\quad (a)_0=1.
$$

Exact values of $H(t_j)$ at any labeled positive times $t_j\to\infty$ determine
$d$, $V$, $\det D$ and the eigenvalues of $S$ with multiplicity. Their square roots
are the semiaxes in diffusion coordinates. After the leading power and amplitude $L$,
the next $d$ consecutive coefficients suffice. With $V$ independently given, the next
$d-1$ suffice, including no further coefficient for $d=1$. No early observation is required.

## Depends on

- [Ellipsoid with centre $a$ and matrix $A$](../../../../convex-analysis-and-variations/optimization-algorithms/ellipsoid-method/ellipsoid.md)
- [Positive definite matrix](../../../../../LinearAlgebra/positive-definite-matrices/positive-definite-and-semidefinite-matrices/pos-def.md)
- [Inverse of the positive semidefinite square root](../../../../../LinearAlgebra/positive-definite-matrices/positive-definite-and-semidefinite-matrices/pos-semidef-inv-sqrt.md)
- [Standard Gaussian measure via its density](../../../../../Probability/distributions/continuous/gaussian-and-log-normal-laws/multivariate-normal-distribution/gaussian-density/std-gaussian-density-measure.md)
- [Sphere Law](../../../../../Probability/high-dimensional-probability/noiseless-gaussian-regression/sphere-law.md)

## Proof depends on

- [Fundamental solution of the heat equation](../heat-kernel.md)
- [Volume of an ellipsoid](../../../../convex-analysis-and-variations/optimization-algorithms/ellipsoid-method/volume-ellipsoid.md)
- [Change of variables on an injective differentiable image](../../../../real-functions/multivariable-calculus/integration-in-several-variables/change-of-variables-on-an-injective-differentiable-image.md)
- [Fubini's theorem for iterated integrals](../../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/integral-integral-swap.md)
- [Polar coordinates for additive Haar measure](../../../../harmonic-analysis/real-variable-methods/polar-coordinates-for-additive-haar-measure.md)
- [The beta integral in terms of the gamma function](../../../../special-functions/gamma-function/gamma-beta-relation.md)
- [Spectral theorem for Hermitian matrices](../../../../../LinearAlgebra/eigenvalues-and-canonical-forms/canonical-and-normal-forms-of-matrices/spectral-theorem-for-hermitian-matrices.md)
- [Moment generating function of the square of a standard normal](../../../../../Probability/distributions/continuous/gamma-and-chi-square-laws/chi-square-distribution/mgf-sq-std-gaussian.md)
- [Dominated convergence theorem along a countably generated filter](../../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)

## Expansion

Separate the distance moments from the overlap of two balls, the even radial moments of a Gaussian vector and the recovery of consecutive coefficients along a labeled sequence. Include repeated eigenvalues in the determinant reconstruction.

## Sources

The tensor expansion, moment identities and spectral recovery are derived here. The reference is for isotropic whole-space heat convolution and the Gaussian kernel only.

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=121), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026), §3.2.4, (3.2.18)–(3.2.24), printed pp. 111–112 (not read; unverified).
