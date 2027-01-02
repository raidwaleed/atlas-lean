# An exact sensor range norm and the finite-atom stability criterion

Let $A$ be self-adjoint on a separable complex Hilbert space $H$, with spectral resolution $E$ and spectrum in $[a,\infty)$ for some real $a$. The inner product is linear in the second argument. For $m\ge 1$ sensors $g_1,\ldots,g_m\in H$ and a bounded Lebesgue measurable set $S\subset\mathbb R$ of positive measure, consider the complex amplitudes, including phase,

$$
(Tf)_j(t)=\langle g_j,e^{-itA}f\rangle,\qquad f\in H,\quad t\in S.
$$

Use the spectral calculus for the exponential and equality almost everywhere in $L^2(S;\mathbb C^m)$. For Borel sets $B$ put

$$
C=\overline{\operatorname{span}}\{E(B)g_j:B\text{ Borel},\ 1\le j\le m\},\qquad
\mu(B)=\sum_{j=1}^m\|E(B)g_j\|^2.
$$

The finite positive measure $\mu$ admits a Borel matrix density $G$ for the sensor coefficients, characterized by

$$
\int_B G_{ij}(\lambda)\,d\mu(\lambda)=\langle g_i,E(B)g_j\rangle
\qquad(1\le i,j\le m).
$$

Its entries are integrable. The matrix is unique up to $\mu$-null sets and is Hermitian positive semidefinite almost everywhere. Write $G^+$ for its pointwise inverse on $\operatorname{ran}G$, extended by zero on $\ker G$.

A proposed record $Y\in L^2(S;\mathbb C^m)$ equals $Tf$ for some $f\in H$ if and only if both conditions hold:

1. There exist finite complex Borel measures $\nu_j$ on $[a,\infty)$ such that $Y_j(t)=\int e^{-it\lambda}\,d\nu_j(\lambda)$ almost everywhere on $S$. These measures, if they exist, are unique even without imposing absolute continuity.
2. Each $\nu_j\ll\mu$. The column $y=(d\nu_j/d\mu)_{j=1}^m$ lies in $\operatorname{ran}G$ almost everywhere for $\mu$, and its energy is finite:

    $$
    \mathcal E(y)=\int_{[a,\infty)} y(\lambda)^*G(\lambda)^+y(\lambda)\,d\mu(\lambda) < \infty.
    $$

For a realizable record the minimum **squared** norm is $\mathcal E(y)$. The unique minimizing state $f_0$ belongs to $C$, and the set of all realizing states is $f_0+C^\perp$.

A finite constant $K>0$ with $\|f\|_H\le K\|Tf\|_{L^2(S;\mathbb C^m)}$ for every $f\in C$ exists exactly when $\mu$ is carried by a finite set. In this case

$$
\dim C=\sum_{\lambda:\,\mu(\{\lambda\})>0}\operatorname{rank}G(\lambda).
$$

If all sensors vanish then $\mu=0$, $C=\{0\}$, the sum is empty and only the zero record is realizable.

## Depends on

- [Arbitrary-Hilbert spectral resolution and measurable calculus](../../operator-theory/spectral-theory/spectral-measures-and-integrals/unbounded-self-adjoint-and-trace-class-operators.md) and [Projection-valued measures on a Hilbert space](../../operator-theory/spectral-theory/spectral-measures-and-integrals/projection-valued-measures.md)
- [The unitary exponential of a self-adjoint operator](../../operator-theory/spectral-theory/partial-hilbert-operators/unitary-evolution-and-product-formulas/unitary-exponential-and-its-domain.md) and [Finite complex coefficient measure of a PVM](../../operator-theory/spectral-theory/spectral-measures-and-integrals/scalar-measure/scalar-measure.md)
- [The space $L^p$ of a measure](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md) and [Orthogonal complement in a Hilbert space](../../hilbert-spaces/hilbert-projection-theorem/orthogonal-complement.md)
- [Spectral Pseudo Inverse](../../operator-theory/spectral-theory/hermitian-matrices-and-singular-values/spectral-pseudo-inverse.md)

## Proof depends on

- [Uniqueness of semibounded sensor measures from partial time data](uniqueness-of-semibounded-sensor-measures-from-partial-time-data.md) for uniqueness of the representing measures and the kernel of $T$.
- [Radon–Nikodym theorem for finite signed measures](../../../MeasureTheory/signed-vector-measures/absolute-continuity-and-decomposition-of-vector/radon-nikodym-theorem-for-signed-measures/with-density-rn-deriv-eq.md) applied to real and imaginary parts.
- [Spectral theorem for Hermitian matrices](../../../LinearAlgebra/eigenvalues-and-canonical-forms/canonical-and-normal-forms-of-matrices/spectral-theorem-for-hermitian-matrices.md) and [Uniform polynomial approximation on a closed interval](../../approximation-theory/polynomial-approximation-and-interpolation/weierstrass-approximation-theorem/uniform-polynomial-approximation-on-a-closed-int.md) for measurable matrix functions.
- [Simple functions are dense in $L^p$](../../../MeasureTheory/lp-spaces/density-of-simple-functions-in-lp/lp-simple-functions-dense.md) and [Dominated convergence theorem along a countably generated filter](../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md) for the range model.
- [Closed subspaces as ranges of orthogonal projections](../../hilbert-spaces/hilbert-projection-theorem/closed-subspaces-and-ranges-of-orthogonal-projections.md) for minimization.
- [Heine–Borel theorem: in a proper metric space, compact means closed and bounded](../../../Topology/metric-spaces/heine-borel.md), [The support of a measure on a hereditarily Lindelöf space is conull](../../../MeasureTheory/measures/regular-measures/support-membership-by-positive-mass-in-every-nei/support-of-a-measure-is-conull.md) and [Cauchy–Schwarz inequality in an inner product space](../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md) for the stability test.

## Expansion

Separate the existence of a Fourier representation from the fiberwise range and energy tests. Model the closed sensor span by square-integrable fields in the ranges of $G$. Approximate inverse square roots by bounded matrix functions without assuming a constant rank or a spectral gap. Compare finite atomic support with sets of arbitrarily small positive sensor mass.

## Sources

The range, minimum norm and stability results are derived here. For the cyclic subspace generated by one vector: Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, 2nd ed.](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=117), §3.1, (3.35), printed pp. 105–106 (not read; unverified).
