# A measurable rank-one spectral family with normalized averaged Poisson transform

Let $A$ be a self-adjoint operator on a separable complex Hilbert space $H$, with no lower bound required. Take the inner product linear in its second argument. Fix a unit vector $v\in H$. For every real $a$ the operator

$$
A_a u=Au+a\langle v,u\rangle v,\qquad D(A_a)=D(A),
$$

is self-adjoint. Write $E_a$ for its spectral projection measure. The scalar measures

$$
\mu_a(B)=\langle v,E_a(B)v\rangle
$$

form a Borel probability kernel: each $\mu_a$ has mass one and for every Borel set $B\subseteq\mathbb R$ the map $a\mapsto\mu_a(B)$ is Borel measurable.

For $x\in\mathbb R$, $\eta>0$ and $z=x+i\eta$, put

$$
m_a(z)=\langle v,(A_a-zI)^{-1}v\rangle,\qquad
P_\eta(t)=\frac{\eta}{\pi(t^2+\eta^2)}.
$$

Then

$$
\frac{1}{\pi}\operatorname{Im}m_a(z)=\int_{\mathbb R}P_\eta(x-t)\,d\mu_a(t),\qquad
\int_{\mathbb R}\operatorname{Im}m_a(z)\,da=\pi.
$$

The last integral is over the coupling $a$, not the energy $x$. Neither cyclicity of $v$ nor absolute continuity of the individual measures is assumed.

## Depends on

- [Densely defined Hilbert operators and their adjoints](../densely-defined-hilbert-operators-and-adjoints.md)
- [Arbitrary-Hilbert spectral resolution and measurable calculus](../spectral-measures-and-integrals/unbounded-self-adjoint-and-trace-class-operators.md)
- [Projection-valued measures on a Hilbert space](../spectral-measures-and-integrals/projection-valued-measures.md)
- [Borel σ-algebra](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md)
- [A probability law at every input](../../../../Probability/kernels/markov-kernels/a-probability-law-at-every-input.md)
- [Normalized Poisson kernel for the upper half-plane](../../../potential-theory/harmonic-extension-to-a-half-space/robin-and-neumann-data-on-the-upper-half-plane/half-plane-poisson-kernel.md)
- [Lebesgue measure on the real line](../../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/lebesgue-measure.md)

## Proof depends on

- [Resolvent of a self-adjoint operator after a rank-one perturbation](resolvent-of-a-self-adjoint-rank-one-perturbation.md)
- [Scalar coefficient identity of the spectral integral](../spectral-measures-and-integrals/integral/inner-spectral-integral-apply.md)
- [The half-plane Poisson kernel has unit mass](../../../potential-theory/harmonic-extension-to-a-half-space/robin-and-neumann-data-on-the-upper-half-plane/half-plane-poisson-kernel-unit-mass.md)
- [Poisson extension of bounded continuous data on a half-space](../../../potential-theory/green-s-identities-and-green-s-functions/poisson-extension-on-a-half-space.md)
- [Tonelli's theorem for iterated integrals](../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/lintegral-lintegral-swap.md)
- [Dominated convergence theorem for nonnegative functions](../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/tendsto-lintegral-of-dominated-convergence.md)
- [Monotone convergence theorem](../../../../MeasureTheory/integration/monotone-convergence-theorem/monotone-convergence-integrals.md)
- [Dynkin's π–λ theorem](../../../../MeasureTheory/measurable-spaces/pi-systems-and-the-theorem/dynkin-s-pi-lambda-theorem/induction-on-inter.md)

## Expansion

- Check the adjoint domain after adding the bounded symmetric term and the sign of the scalar resolvent on the upper half-plane.
- Establish measurability for continuous compactly supported tests before passing to all Borel sets.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, 2nd ed.](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=172), AMS Graduate Studies in Mathematics 157 (2014), §6.1, Problem 6.4, p. 160 (not read; unverified), for the rank-one perturbation of a self-adjoint operator.
- The kernel assertion and coupling integral in this generality are derived here.
