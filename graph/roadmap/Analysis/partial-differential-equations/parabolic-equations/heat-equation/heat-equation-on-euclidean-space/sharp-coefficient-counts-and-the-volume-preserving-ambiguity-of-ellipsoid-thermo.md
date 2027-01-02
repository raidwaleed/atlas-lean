# Sharp coefficient counts and the volume-preserving ambiguity of ellipsoid thermometry

Let $E=c+Q^{1/2}B_d$ where $B_d$ is the Euclidean unit ball in dimension $d\ge1$,
$c\in\mathbb R^d$, and $Q$ and the constant diffusion tensor $D$ are real symmetric
positive definite matrices. Use their positive definite square roots. For the whole-space
heat equation $u_t=\operatorname{div}(D\nabla u)$ with initial temperature $\mathbf 1_E$,
take the unnormalized record

$$
H(t)=\int_E\mathbb E\bigl[\mathbf 1_E(x+\sqrt{2t}\,D^{1/2}G)\bigr]\,dx,
\qquad t>0,
$$

where $G$ is a standard real Gaussian vector. Write $V=|E|$, $L=V^2/\sqrt{\det D}$
and $S=D^{-1/2}QD^{-1/2}$. Count the successive coefficients of $t^{-1},t^{-2},\ldots$
in the late expansion of $(4\pi t)^{d/2}H(t)/L$ after its constant term.

At fixed $d$ and $L$, the minimum number of these consecutive coefficients sufficient
in general to determine $V$, $\det D$ and the spectrum of $S$ with multiplicities is $d$.
With $V$ also given the minimum is $d-1$, hence zero when $d=1$.

Two models have equal records at any given common sequence of labeled times tending to
infinity if and only if they have the same dimension and there exist a real matrix $C$
with $|\det C|=1$ and a translation $b\in\mathbb R^d$ such that

$$
c_2=Cc_1+b,\qquad Q_2=CQ_1C^\top,\qquad D_2=CD_1C^\top.
$$

In this case $E_2=CE_1+b$ and the records agree at every positive time.
Within the class of isotropic tensors the scalar diffusivity is unique and the ellipsoid
is determined up to rigid motion. For a common known ball the tensor is determined up
to orthogonal conjugation. Its eigenvalues are fixed, but its orientation is not. For a
scalar tensor the orthogonal orbit consists of just that tensor.

The early limit is $\lim_{t\downarrow0} H(t)=V$. It can supply the volume independently
but is not required for recovery from the late record.

## Depends on

- [Ellipsoid with centre $a$ and matrix $A$](../../../../convex-analysis-and-variations/optimization-algorithms/ellipsoid-method/ellipsoid.md)
- [Positive definite matrix](../../../../../LinearAlgebra/positive-definite-matrices/positive-definite-and-semidefinite-matrices/pos-def.md)
- [Inverse of the positive semidefinite square root](../../../../../LinearAlgebra/positive-definite-matrices/positive-definite-and-semidefinite-matrices/pos-semidef-inv-sqrt.md)
- [Standard Gaussian measure via its density](../../../../../Probability/distributions/continuous/gaussian-and-log-normal-laws/multivariate-normal-distribution/gaussian-density/std-gaussian-density-measure.md)

## Proof depends on

- [Triangular spectral recovery from the late heat coefficients of an ellipsoid](triangular-spectral-recovery-from-the-late-heat-coefficients-of-an-ellipsoid.md)
- [Volume of an ellipsoid](../../../../convex-analysis-and-variations/optimization-algorithms/ellipsoid-method/volume-ellipsoid.md)
- [Intermediate value theorem](../../../../real-functions/continuity-and-functional-equations/continuity-on-intervals/intermediate-value-theorem.md)
- [Simultaneous diagonalization by congruence](../../../../../LinearAlgebra/bilinear-and-quadratic-forms/simultaneous-diagonalization-by-congruence/simultaneous-diagonalization-pos-def.md)
- [Spectral theorem for Hermitian matrices](../../../../../LinearAlgebra/eigenvalues-and-canonical-forms/canonical-and-normal-forms-of-matrices/spectral-theorem-for-hermitian-matrices.md)
- [Orthogonal congruence preserves the determinant](../../../../../LinearAlgebra/bilinear-and-quadratic-forms/quadratic-forms-of-real-matrices-under-congruenc/det-congr-of-mem-orthogonal-group.md)
- [Change of variables on an injective differentiable image](../../../../real-functions/multivariable-calculus/integration-in-several-variables/change-of-variables-on-an-injective-differentiable-image.md)
- [Dominated convergence theorem along a countably generated filter](../../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)

## Expansion

Distinguish sharpness with and without a supplied volume from equivalence of full records. For the latter, separate simultaneous congruence from the isotropic and known-ball restrictions.

## Sources

The sharp counts, equivalence and early limit are derived here. The reference is for isotropic whole-space heat convolution and the Gaussian kernel only.

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=121), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026), §3.2.4, (3.2.18)–(3.2.24), printed pp. 111–112 (not read; unverified).
