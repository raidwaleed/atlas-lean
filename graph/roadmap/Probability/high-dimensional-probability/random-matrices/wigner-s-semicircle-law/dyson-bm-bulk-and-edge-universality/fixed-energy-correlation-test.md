# Fixed-energy tests of eigenvalue correlation measures

Let $A$ be a random real symmetric or complex Hermitian matrix of size $N\ge 1$.
Write $\lambda_1\le\cdots\le\lambda_N$ for its eigenvalues with multiplicity. For
$1\le k\le N$, let $P^{(k)}_{N,A}$ be the probability law of
$(\lambda_{i_1},\ldots,\lambda_{i_k})$ when the ordered tuple of distinct indices is
chosen uniformly, independently of $A$. The indices, not necessarily the eigenvalues,
are distinct.

At $-2<E<2$ write $\rho=\rho_{\mathrm{sc}}(E)=\sqrt{4-E^2}/(2\pi)$. For continuous
compactly supported $O:\mathbb R^k\to\mathbb R$, the fixed-energy test is

$$
T_N(A,E;O)=N^k\int_{\mathbb R^k}
O\bigl(N\rho(x_1-E),\ldots,N\rho(x_k-E)\bigr)\,dP^{(k)}_{N,A}(x).
$$

When $P^{(k)}_{N,A}$ has Lebesgue density $p^{(k)}_{N,A}$, the same test reads

$$
\int_{\mathbb R^k} O(\alpha)\,\rho^{-k}\,
p^{(k)}_{N,A}\!\left(E+\frac{\alpha_1}{N\rho},\ldots,E+\frac{\alpha_k}{N\rho}\right)
\,d\alpha.
$$

## Depends on

- [Increasing eigenvalues](../spectral-laws-and-dyson-bm/increasing-eigenvalues.md)
- [Semicircle density](../semicircle-pdfreal.md)
- [Spectral theorem for Hermitian matrices](../../../../../LinearAlgebra/eigenvalues-and-canonical-forms/canonical-and-normal-forms-of-matrices/spectral-theorem-for-hermitian-matrices.md): the real symmetric and complex Hermitian cases both give real eigenvalues.
- [Definition of embeddings of sorts](../../../../../SetTheory/sets-functions-relations/functions-composition-and-inverses/embeddings-of-sorts/definition-of-embeddings-of-sorts.md)
- [The uniform distribution on a finite set](../../../../random-walks/recurrence-and-walks-on-graphs-and-groups/random-walks-on-finite-groups/uniform.md)
- [Independence of σ-fields, random variables and events](../../../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/independence-sigma-fields.md): use the σ-field clause for the matrix and the ordered sample of indices.
- [Law of a random element](../../../../foundations/probability-measures/probability-measure-map.md)
- [Compactly supported continuous functions](../../../../../Topology/function-spaces/compactly-supported-continuous-functions/compactly-supported-continuous-functions.md)
- [Lebesgue measure on $\mathbb R^n$](../../../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-rn.md)
- [Absolute continuity of a measure with a density](../../../../../MeasureTheory/absolute-continuity-densities/measures-with-a-density/with-density-absolutely-continuous.md)
- [Bochner integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

- [Hoffman–Wielandt inequality for Hermitian matrices](../../../../../LinearAlgebra/positive-definite-matrices/trace-and-eigenvalue-inequalities/hoffman-wielandt-inequality/hoffman-wielandt-hermitian.md): view real symmetric matrices as complex Hermitian matrices. Reversing both eigenvalue lists preserves the bound, including at ties.
- [Continuous maps are Borel measurable](../../../../../MeasureTheory/measurable-spaces/borel-algebras-and-continuous-maps/continuous-maps-are-borel-measurable/borel-measurable.md): apply to the ordered spectrum and the affine rescaling.
- [Composition of measurable maps](../../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/composition.md)
- [Independent random variables with prescribed laws](../../../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/exists-has-law-indep-fun.md): realize the matrix law and the independent uniform injection on a common probability space.
- [Measurable functions of independent random variables are independent](../../../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/i-indep-fun-comp.md): take the increasing spectrum of the matrix and the identity on the index set.
- [Law of an ordered sample of random coordinates](../../../../foundations/random-embeddings-orders-and-samplers/law-of-an-ordered-sample-of-random-coordinates.md): apply with $Y=(\lambda_1,\ldots,\lambda_N)$, keeping every ordered injection.
- [Real square root](../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-square-root/sqrt.md): $4-E^2>0$ gives $\rho>0$.
- [Continuous maps on a compact space are bounded](../../../../../Topology/function-spaces/continuous-functions-on-compact-spaces/continuous-maps-on-a-compact-space-are-bounded.md): restrict the test function to its compact support.
- [Constant functions are integrable on a finite measure space](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integrable-const.md)
- [Almost everywhere strong measurability on a measurable set of continuity](../../../../../MeasureTheory/measurable-spaces/strongly-measurable-functions/ae-strong-measurability-on-a-set-of-continuity.md): use the whole space for the continuous test and its rescaling.
- [A global big-O bound preserves integrability](../../../../../MeasureTheory/integration/bochner-integration-and-integrability/integrability-by-global-norm-comparison/a-global-big-o-bound-preserves-integrability.md)
- [Change of variables formula for expected values](../../../../foundations/laws-of-random-variables-and-identical-distribut/change-of-variables/expectation-change-of-variables.md): integrate $O$ against the law after rescaling.
- [The linear part is the derivative](../../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivatives-of-linear-and-affine-maps/the-linear-part-is-the-derivative.md): the inverse affine map has derivative $(N\rho)^{-1}I_k$.
- [The determinant of a linear map is the determinant of its matrix in any basis](../../../../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-linear-maps/determinant-of-a-linear-map/det-to-matrix.md)
- [Leibniz formula for the determinant](../../../../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-matrices/leibniz-formula/det-apply.md): only the identity permutation contributes to the determinant, giving $(N\rho)^{-k}$.
- Lebesgue measure on $\mathbb R^k$ is the additive Haar measure normalized by the unit cube (Mathlib, `MeasureTheory.addHaarMeasure_eq_volume_pi`).
- [Change of variables for densities](../../../../foundations/laws-of-random-variables-and-identical-distribut/densities-under-a-change-of-variables-normalizin/map-with-density-eq-with-density-abs-det.md): use the inverse Jacobian for the density of the rescaled tuple.
- [Integrating against a measure with a density](../../../../../MeasureTheory/absolute-continuity-densities/measures-with-a-density/lintegral-with-density-eq-lintegral-mul.md): apply separately to the two nonnegative parts of the test function.
- [Real integral from the two nonnegative parts](../../../../../Analysis/harmonic-analysis/real-variable-methods/fractional-integration-and-riesz-potentials/real-integral-from-two-nonnegative-integrals.md)
- [Homogeneity of the integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/additivity-of-the-integral/integral-smul.md)

## Expansion

Formalize the test first for the uniform mixture of the coordinate laws,
without assuming a density. For the density formula keep the factor $N^k$
separate from the reciprocal of the number of injections: it cancels the
$N^{-k}$ in the inverse Jacobian.

## Sources

The measure convention and its density formula are derived here. The reference is for the bulk scaling.

- P. Bourgade, L. Erdős, H.-T. Yau and J. Yin, [*Fixed energy universality for generalized Wigner matrices*](https://doi.org/10.1002/cpa.21624), Comm. Pure Appl. Math. 69 (2016), no. 10, 1815–1881, Theorem 2.2 (not read; unverified).
