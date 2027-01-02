# Malliavin smooth tensor fields

Let $W$ be isonormal over a separable real Hilbert space $H$ and use the
completed probability space it generates. For an integer $q\ge1$ put
$V=H^{\otimes q}$ with the Hilbert tensor norm. On finite sums of smooth
cylindrical scalars times fixed tensors in $V$, apply the Malliavin
derivative to the scalar coefficients. For integers $k\ge0$ and real
$1\le p<\infty$, write

$$
\|U\|_{k,p;V}=\left(\sum_{j=0}^k
  \mathbb E\|D^jU\|_{H^{\otimes j}\otimes V}^{p}\right)^{1/p},
\qquad D^0U=U.
$$

The completion is $\mathbb D^{k,p}(V)$, identified with its values in
$L^p(\Omega;V)$. The intersection over $k,p$ is denoted by
$\mathbb D^\infty(V)$. For $q=0$ take $V=\mathbb R$ and the usual
scalar spaces.

## Depends on

- [Isonormal Gaussian process and Wiener chaoses](isonormal-gaussian-process-and-wiener-chaos.md)
- [Hilbert space](../../../../Analysis/hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md)
- [Separable space](../../../../Topology/topological-spaces/topological-bases-and-countability-axioms/separable-space.md)
- [Probability measure](../../../foundations/probability-measures/is-probability-measure.md)
- [Completion of a measure](../../../../MeasureTheory/measures/completion-of-measures-and-null-measurable-sets/completed-measure.md)
- [The separated space of Cauchy filters](../../../../Topology/uniform-spaces/hausdorff-completion-by-cauchy-filters/the-separated-space-of-cauchy-filters.md)
- [Positive-definite real or complex inner product](../../../../Analysis/hilbert-spaces/inner-product-spaces-and-their-completions/complex-inner-product-and-its-induced-norm.md)
- [Malliavin derivative and Gaussian Sobolev spaces $\mathbb{D}^{k,p}$](malliavin-derivative-and-sobolev-spaces.md)
- [Orthonormal bases of a completed Hilbert tensor product](../../../../Analysis/hilbert-spaces/hilbert-tensor-products/completed-tensor-product.md)
- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Expected value of a random variable](../../../foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)

## Proof depends on

- [A separable Hilbert space admits a countable Hilbert basis](../../../../Analysis/hilbert-spaces/separable-hilbert-spaces/exists-countable-hilbert-basis.md)
- [Almost everywhere](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/ae.md)
- [Cauchy–Schwarz inequality in an inner product space](../../../../Analysis/hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md)
- [$L^p$ is complete for $1 \le p \le \infty$](../../../../MeasureTheory/lp-spaces/completeness-of-lp-spaces/inst-complete-space.md)
- [Comparison of the $L^p$ seminorms on a probability space](../../../../MeasureTheory/lp-spaces/inclusions-between-lp-spaces/finite-measure-spaces/e-lp-norm-le-e-lp-norm-mul-rpow-measure-univ.md)

## Expansion

Apply scalar closability in a countable tensor basis to check that the
derivative limits are unique.
One approximating sequence suffices for all orders and finite exponents.

## Sources

The scalar Gaussian Sobolev norms applied to Hilbert-valued cylindrical functions.
