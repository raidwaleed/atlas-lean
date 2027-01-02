# Smooth entries of the inverse Malliavin covariance

Let $F=(F^1,\ldots,F^n)$, $n\ge1$, be Malliavin nondegenerate on the
completed space of an isonormal process over a separable real Hilbert
space. For its Malliavin covariance $\gamma_F$, each entry of
$\gamma_F^{-1}$ belongs to $\mathbb D^\infty$. Set the entries equal
to zero on the null event of singularity.

## Depends on

- [Isonormal Gaussian process and Wiener chaoses](isonormal-gaussian-process-and-wiener-chaos.md)
- [Hilbert space](../../../../Analysis/hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md)
- [Separable space](../../../../Topology/topological-spaces/topological-bases-and-countability-axioms/separable-space.md)
- [Completion of a measure](../../../../MeasureTheory/measures/completion-of-measures-and-null-measurable-sets/completed-measure.md)
- [Malliavin nondegeneracy](malliavin-nondegeneracy.md)
- [Malliavin derivative and Gaussian Sobolev spaces $\mathbb{D}^{k,p}$](malliavin-derivative-and-sobolev-spaces.md)
- [Almost everywhere](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/ae.md)
- [Recording pairwise inner products](../../../../LinearAlgebra/positive-definite-matrices/gram-matrices/recording-pairwise-inner-products.md)
- [Inverse of a square matrix](../../../../LinearAlgebra/matrix-algebra/invertible-matrices/inv.md)
- [Leibniz formula for the determinant](../../../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-matrices/leibniz-formula/det-apply.md)
- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)

## Proof depends on

- [Malliavin smooth tensor fields](malliavin-smooth-tensor-fields.md)
- [Pairing slots of Malliavin smooth tensors](pairing-slots-of-malliavin-smooth-tensors.md): pair the two first derivatives to form each covariance entry.
- [A multivariate chain rule for smooth Wiener functionals](a-multivariate-chain-rule-for-smooth-wiener-functionals.md)
- [Expansion of a determinant along a row](../../../../Analysis/calculus-in-normed-spaces/smooth-maps/iterated-derivatives-in-one-variable/determinant-expansion-along-a-row.md)
- [A matrix with two equal rows has determinant zero](../../../../Analysis/calculus-in-normed-spaces/smooth-maps/iterated-derivatives-in-one-variable/determinant-of-a-matrix-with-two-equal-rows.md)
- [Derivative of an integer power over a normed field](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-of-an-integer-power.md)
- [Derivative of a product of functions with values in a normed algebra](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-of-a-product-in-a-normed-algebra.md)
- [Fréchet derivative of a composition](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/fr-chet-differentiability/composition.md)
- [Hölder’s inequality for nonnegative functions](../../../../MeasureTheory/lp-spaces/h-lder-and-minkowski-inequalities-for-integrals/h-lder-s-inequality/lintegral-mul-le-lp-mul-lq.md)
- [Dominated convergence theorem along a countably generated filter](../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md): apply to powers of the errors in each derivative norm.
- [$L^p$ convergence through representatives](../../../../MeasureTheory/lp-spaces/completeness-of-lp-spaces/lp-convergence-through-representatives.md)
- [$L^p$ is complete for $1 \le p \le \infty$](../../../../MeasureTheory/lp-spaces/completeness-of-lp-spaces/inst-complete-space.md)

## Expansion

For the determinant $Z$ use $g_\varepsilon(x)=x/(x^2+\varepsilon^2)$
with $\varepsilon>0$. Control the derivative of order $j$ away from zero
by $C_j|x|^{-j-1}$ uniformly in $\varepsilon$.

## Sources

Derived from the inverse moments of the determinant and the cofactor formula.
