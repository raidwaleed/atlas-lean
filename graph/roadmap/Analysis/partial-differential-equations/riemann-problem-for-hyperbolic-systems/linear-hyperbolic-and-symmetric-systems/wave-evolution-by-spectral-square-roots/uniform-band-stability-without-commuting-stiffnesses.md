# Uniform band stability without commuting stiffnesses

Fix $s,t>0$ with $s/t$ irrational and a finite bound $L>0$. There is a
constant $0<K=K(s,t,L)<\infty$ that works on every complex Hilbert space $H$.

Let $A$ and $B$ be bounded self-adjoint operators on $H$ with
$0\le A,B\le LI$, where $I$ is the identity and the inequalities are in
quadratic form order. For the cosine samples $C_h(A)=\cos(h\sqrt A)$ and
$C_h(B)=\cos(h\sqrt B)$, set

$$
d=\max_{h\in\{s,t,s+t\}}\|C_h(A)-C_h(B)\|.
$$

Then in operator norm,

$$
\|A-B\|\le Kd,\qquad
\|\sqrt A-\sqrt B\|\le \frac{4}{\pi}\sqrt{Kd}.
$$

No commutation between $A$ and $B$ is assumed. The exponent $1/2$ for the
frequency operator is sharp on every band $[0,L]$: for each $\alpha>1/2$
there is no finite constant $M$ such that $\|\sqrt A-\sqrt B\|\le M d^\alpha$
throughout the band, even on a one-dimensional space.

## Depends on

- [Hilbert space](../../../../hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md)
- [Bounded linear operators and operator norm](../../../../operator-theory/bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-linear-operator.md)
- [Positive operator on a real or complex inner product space](../../../../operator-theory/bounded-operators/positive-operator-hilbert.md)
- [Square root by the continuous functional calculus](../../../../operator-algebras/banach-algebras-and-functional-calculus/powers-and-square-roots-of-positive-operators/sqrt.md) and [uniqueness of positive square roots](../../../../operator-algebras/banach-algebras-and-functional-calculus/powers-and-square-roots-of-positive-operators/mul-self-eq-mul-self-iff.md)

## Proof depends on

- [Three cosine coordinates separate wave stiffness and its domain](three-cosine-coordinates-separate-wave-stiffness-and-its-domain.md), for scalar injectivity including zero
- [Arbitrary-Hilbert spectral resolution and measurable calculus](../../../../operator-theory/spectral-theory/spectral-measures-and-integrals/unbounded-self-adjoint-and-trace-class-operators.md), applied separately to each stiffness
- [Commutation of bounded spectral integrals](../../../../operator-theory/spectral-theory/spectral-measures-and-integrals/integral-representation/spectral-integral-commute.md) and [contractivity of spectral integration](../../../../operator-theory/spectral-theory/spectral-measures-and-integrals/integral/spectral-integral-clm.md)
- [Inverse function theorem](../../../../calculus-in-normed-spaces/inverse-function-theorem.md)
- [Smooth partitions of unity subordinate to a finite open cover](../../../../distributions/test-function-partition-of-unity.md)
- [Fourier transform on the Schwartz space](../../../../harmonic-analysis/fourier-transform/fourier-transform-clm.md) and [Fourier inversion](../../../../harmonic-analysis/fourier-transform/fourier-inv-fourier-eq.md)
- [Passing a continuous linear map through a Bochner integral](../../../../../MeasureTheory/integration/bochner-integration-and-integrability/continuous-linear-maps-commute-with-integration/passing-a-continuous-linear-map-through-a-bochne.md)
- [Exponential of a bounded operator](../../../../operator-theory/bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-extension-and-operator-convergence/exponential-of-a-bounded-operator-is-a-uniformly-continuous-group.md) and [integration of a derivative](../../../../real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md)

## Expansion

Distinguish a smooth inverse for the scalar sample curve, including its
endpoints, from the norm estimate comparing two operator triples.

## Sources

The estimates and sharpness are derived here. The reference supplies only
the wave equation and the cosine convention for zero initial velocity.

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, 2nd ed.](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=160), §5.1, Problem 5.3, (5.8)–(5.10), printed pp. 148–149 (not read; unverified).
