# Pairing slots of Malliavin smooth tensors

On the completed space of an isonormal process over a separable real
Hilbert space $H$, let $U\in\mathbb D^\infty(H^{\otimes a})$ and
$V\in\mathbb D^\infty(H^{\otimes b})$, with $a,b\ge0$ integers.
Choose an integer $0\le c\le\min(a,b)$ and match $c$ slots of each tensor
in disjoint pairs, one slot from each tensor. Contract each pair using the
inner product and retain the unmatched slots in order. The result lies
in $\mathbb D^\infty(H^{\otimes(a+b-2c)})$.

Here $c=0$ gives the tensor product, including multiplication by a
scalar. In particular the inner product of two smooth $H$-valued
fields is a smooth scalar.

## Depends on

- [Isonormal Gaussian process and Wiener chaoses](isonormal-gaussian-process-and-wiener-chaos.md)
- [Hilbert space](../../../../Analysis/hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md)
- [Separable space](../../../../Topology/topological-spaces/topological-bases-and-countability-axioms/separable-space.md)
- [Completion of a measure](../../../../MeasureTheory/measures/completion-of-measures-and-null-measurable-sets/completed-measure.md)
- [Malliavin smooth tensor fields](malliavin-smooth-tensor-fields.md)
- [Orthonormal bases of a completed Hilbert tensor product](../../../../Analysis/hilbert-spaces/hilbert-tensor-products/completed-tensor-product.md)
- [Positive-definite real or complex inner product](../../../../Analysis/hilbert-spaces/inner-product-spaces-and-their-completions/complex-inner-product-and-its-induced-norm.md)

## Proof depends on

- [A separable Hilbert space admits a countable Hilbert basis](../../../../Analysis/hilbert-spaces/separable-hilbert-spaces/exists-countable-hilbert-basis.md)
- [Cauchy–Schwarz inequality in an inner product space](../../../../Analysis/hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md)
- [Derivative of a product of functions with values in a normed algebra](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-of-a-product-in-a-normed-algebra.md)
- [Hölder’s inequality for nonnegative functions](../../../../MeasureTheory/lp-spaces/h-lder-and-minkowski-inequalities-for-integrals/h-lder-s-inequality/lintegral-mul-le-lp-mul-lq.md): apply to powers of the two tensor norms.
- [Triangle inequality for the $L^p$ seminorm](../../../../MeasureTheory/lp-spaces/triangle-inequality-for-lp-seminorms/e-lp-norm-add-le.md)
- [$L^p$ convergence through representatives](../../../../MeasureTheory/lp-spaces/completeness-of-lp-spaces/lp-convergence-through-representatives.md)

## Expansion

Sum over all matched indices together. For the remaining indices the
squared norm estimate is a sum of scalar Cauchy–Schwarz bounds. Pairing
two slots of the same tensor would require a different estimate.

## Sources

Derived from the product rule and the Hilbert norm bound for contractions between two factors.
