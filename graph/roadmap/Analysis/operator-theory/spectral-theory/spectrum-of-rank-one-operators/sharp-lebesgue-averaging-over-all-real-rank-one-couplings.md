# Sharp Lebesgue averaging over all real rank-one couplings

Let $A$ be self-adjoint on a separable complex Hilbert space, with inner product linear in the second argument. Let $v$ be a unit vector. For $a\in\mathbb R$ set

$$
A_a u=Au+a\langle v,u\rangle v,\qquad u\in D(A).
$$

Write $E_a$ for the spectral projection measure of $A_a$ and $\mu_a(B)=\langle v,E_a(B)v\rangle$. For every Borel set $B\subseteq\mathbb R$,

$$
\int_{\mathbb R}\mu_a(B)\,da=|B|,
$$

where $da$ is Lebesgue measure on the coupling line and $|B|$ is Lebesgue measure on the energy line. The identity includes infinite values. No lower bound on $A$, cyclicity of $v$ or absolute continuity of any individual $\mu_a$ is required.

Let $w$ be a probability density on the coupling line with $0\le w\le M$ almost everywhere for a finite $M>0$. Then

$$
\nu_w(B)=\int_{\mathbb R}\mu_a(B)w(a)\,da
$$

is an absolutely continuous probability measure with density at most $M$ almost everywhere. The factor one in this bound is sharp. In one dimension with $A=0$, $\mu_a$ is the unit point mass at $a$ and the density of $\nu_w$ is $w$ itself.

## Depends on

- [Densely defined Hilbert operators and their adjoints](../densely-defined-hilbert-operators-and-adjoints.md)
- [Projection-valued measures on a Hilbert space](../spectral-measures-and-integrals/projection-valued-measures.md)
- [Borel σ-algebra](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md)
- [Lebesgue measure on the real line](../../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/lebesgue-measure.md)
- [Integrating against a Radon–Nikodym derivative](../../../../MeasureTheory/absolute-continuity-densities/radon-nikodym-theorem/lintegral-rn-deriv-mul.md)
- [Point mass on a measurable set](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/dirac-measure.md)

## Proof depends on

- [A measurable rank-one spectral family with normalized averaged Poisson transform](a-measurable-rank-one-spectral-family-with-normalized-averaged-poisson-transform.md)
- [Integrating a nonnegative measurable function](../../../../Probability/kernels/measurability-of-a-kernel-integral/integrating-a-nonnegative-measurable-function.md)
- [Tonelli's theorem for iterated integrals](../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/lintegral-lintegral-swap.md)
- [Poisson extension of bounded continuous data on a half-space](../../../potential-theory/green-s-identities-and-green-s-functions/poisson-extension-on-a-half-space.md)
- [Monotone convergence theorem](../../../../MeasureTheory/integration/monotone-convergence-theorem/monotone-convergence-integrals.md)
- [Dominated convergence theorem for nonnegative functions](../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/tendsto-lintegral-of-dominated-convergence.md)
- [Dynkin's π–λ theorem](../../../../MeasureTheory/measurable-spaces/pi-systems-and-the-theorem/dynkin-s-pi-lambda-theorem/induction-on-inter.md)
- [Lebesgue decomposition theorem](../../../../MeasureTheory/absolute-continuity-densities/lebesgue-decomposition-of-measures/have-lebesgue-decomposition-of-sigma-finite.md)
- [Absolute continuity and the Radon–Nikodym density](../../../../MeasureTheory/absolute-continuity-densities/radon-nikodym-theorem/absolute-continuity-and-the-radon-nikodym-density.md)

## Expansion

- Establish local finiteness and an integrable tail bound for the smoothed tests before identifying the averaged measure.
- Distinguish the infinite unweighted average from the probability average with bounded density.

## Sources

- B. Simon, *Spectral analysis of rank one perturbations and applications*, CRM Proc. Lecture Notes 8 (1995), 109–149; author’s preprint mp_arc 94-91, §I.3, Theorem I.8, (I.17)–(I.18) (not read; unverified), for averaging with a nonnegative unperturbed operator. A scalar shift covers operators bounded below.
- The extension to operators not bounded below, the bounded-density consequence and the one-dimensional sharpness example are derived here.
