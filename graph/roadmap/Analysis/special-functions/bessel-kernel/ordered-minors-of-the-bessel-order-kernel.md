# All ordered minors of the Bessel order kernel are positive

Fix $x>0$. For real order $v$ put

$$
 B_x(v)=\frac12\int_0^\infty e^{-x(t+t^{-1})/2}\,t^{v-1}\,dt.
$$

This uses half the normalization of the archimedean Bessel kernel. For every $n\ge1$ and any two strictly increasing lists $a_1<\cdots<a_n$ and $b_1<\cdots<b_n$ of real orders,

$$
 \det\big[B_x(a_i+b_j)\big]_{i,j=1}^n>0.
$$

The two lists need not coincide. In particular, for every $v\in\mathbb R$ and $h>0$ one has the strict inequality $B_x(v)^2<B_x(v-h)B_x(v+h)$.

## Depends on

- [Matrices with positive minors](../../../LinearAlgebra/special-matrices/total-positivity/totally-positive-matrices/has-positive-minors.md)

## Proof depends on

- [Integrability of the Bessel integrand](integrable-on-exp-neg-mul-add-inv-mul-cp.md): every order $v$ gives a finite $B_x(v)$, and all products $t^{a_i}t^{b_j}$ are integrable for the measure used.
- [Integrating against a measure with a density](../../../MeasureTheory/absolute-continuity-densities/measures-with-a-density/lintegral-with-density-eq-lintegral-mul.md): integrals against $\nu$ are integrals of the density times the integrand, for the moments and the interval masses.
- [Andréief identity for determinants of moments](../../../MeasureTheory/integration/product-measures-and-iterated-integrals/andreief-identity-for-determinants-of-moments.md): the minor as an integral of products of two exponential determinants.
- [Exponential sums have full column rank](../elementary-transcendental-functions/eq-zero-of-sum-mul-exp-eq-zero.md): nonvanishing of $\det[t_j^{a_i}]$ at distinct nodes.
- [Leibniz formula for the determinant](../../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-matrices/leibniz-formula/det-apply.md): the determinant is a polynomial in the entries, hence continuous; it vanishes with two equal columns; and the $2\times2$ case evaluates to $ad-bc$.
- [Intermediate value theorem](../../real-functions/continuity-and-functional-equations/continuity-on-intervals/intermediate-value-theorem.md): a determinant that never vanishes along a segment of increasing exponent lists keeps its sign.
- [Lebesgue measure of an open interval](../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/open-interval.md): open intervals have positive length.
- [A nonnegative function with integral zero vanishes almost everywhere](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral-eq-zero-iff.md): a positive density gives positive mass to open intervals.
- [Measure of a box in a finite product](../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/measure-pi-pi.md): the product measure of a box is the product of the masses.
- [Heine–Borel theorem: in a proper metric space, compact means closed and bounded](../../../Topology/metric-spaces/heine-borel.md): a closed box is compact.
- [A continuous function attains its minimum on a nonempty compact set](../../../Topology/compactness/extreme-value-theorem/exists-is-min-on.md): a positive continuous function has a positive minimum on a compact box.
- [Monotonicity of the integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral-mono.md): the integrand is at least $c\,\mathbf 1_K$.
- [Integral of a constant on a set](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral-indicator-const.md): the integral of a constant on a box.
- [Integral of a nonnegative integrable function](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/of-real-integral-eq-lintegral-of-real.md): the real integral of the nonnegative integrand as an extended integral.

## Related topics

- [Derivatives of the Bessel kernel](has-deriv-at-bessel-kernel-and-has-deriv.md): uses the full archimedean normalization and differentiates in the argument rather than comparing different orders.

## Expansion

- Check the Bessel-function convention against [Gerald Teschl, *Mathematical Methods in Quantum Mechanics* (§7.5, (7.52)–(7.53), p. 202)][teschl2014mathematical].
- Check the strict positivity of the ordered minors against A. Belton, D. Guillot, A. Khare and M. Putinar, *Totally positive kernels, Pólya frequency functions, and their transforms*, J. Anal. Math. 150 (2023), Proposition 7.4(2).

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=214), 2nd ed., AMS Graduate Studies in Mathematics 157 (2014), §7.5, (7.52)–(7.53), printed p. 202, for the convention used here: the second-kind Bessel function given by the integral of $e^{-x\cosh s}\cosh(vs)$ over $s>0$, there at order $v=d/2-1$, where $d$ is the spatial dimension.

- A. Belton, D. Guillot, A. Khare and M. Putinar, *Totally positive kernels, Pólya frequency functions, and their transforms*, J. Anal. Math. **150** (2023), 83–158, doi:10.1007/s11854-022-0259-7. Proposition 7.4(2), arXiv:2006.16213v5, p. 32 (proof p. 34), gives strict positivity of the ordered minors because the exponential-moment measure has infinite support. The two-by-two inequality is the second-order case.

[teschl2014mathematical]: https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=214
