# A scalar action on one vector detected on its spectral support

Let $A$ be bounded and self-adjoint on a separable complex Hilbert space, $v$ a unit vector and $S$ the support of its scalar spectral measure $\mu_v$ on $K=\sigma(A)$. For every continuous $f:K\to\mathbb C$ and $c\in\mathbb C$,

$$f(A)v=cv\quad\Longleftrightarrow\quad f(\lambda)=c\quad\text{for every }\lambda\in S.$$

In particular $e^{-itA}v=cv$ at a real time $t$ exactly when $e^{-it\lambda}=c$ on $S$. This tests the operator on $v$, not on the whole Hilbert space.

## Depends on

- [Hilbert space](../../../hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md)
- [Separable space](../../../../Topology/topological-spaces/topological-bases-and-countability-axioms/separable-space.md)
- [Bounded linear operator between normed spaces, and its operator norm](../../bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-linear-operator.md)
- [Adjoint of a bounded operator between Hilbert spaces](../../bounded-operators/adjoints-projections-and-block-operators/hilbert-adjoint-operator.md)
- [Scalar spectral measure of a vector](exists-spectral-measure.md)
- [Positive mass in every neighbourhood](../../../../MeasureTheory/measures/regular-measures/support-membership-by-positive-mass-in-every-nei/positive-mass-in-every-neighbourhood.md)
- [Continuous map between topological spaces](../../../../Topology/topological-spaces/continuous-map.md)
- [Applying a scalar function on the spectrum](../../../operator-algebras/banach-algebras-and-functional-calculus/continuous-functional-calculus/applying-a-scalar-function-on-the-spectrum.md)
- [The unitary exponential of a self-adjoint operator](../partial-hilbert-operators/unitary-evolution-and-product-formulas/unitary-exponential-and-its-domain.md)

## Proof depends on

- [Spectral integration agrees with continuous evaluation](spectral-integration-agrees-with-continuous-evaluation.md)
- [Scalar spectral measure of a vector](exists-spectral-measure.md): apply its real test-function identity to $|f-c|^2$ and to $1$.
- [Unital star homomorphism of bounded spectral integration](../spectral-measures-and-integrals/integral-representation/spectral-integral-star-alg-hom.md)
- [Adjoint preservation by spectral integration](../spectral-measures-and-integrals/integral-representation/spectral-integral-star.md)
- [Product preservation by spectral integration](../spectral-measures-and-integrals/integral-representation/spectral-integral-mul.md)
- [Self-pairing as a squared seminorm](../../../hilbert-spaces/inner-product-spaces-and-their-completions/self-pairing-as-a-squared-seminorm.md)
- [Integral of a constant](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral-const.md)
- [A nonnegative function with integral zero vanishes almost everywhere](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral-eq-zero-iff.md)
- [A closed conull set contains the support](../../../../MeasureTheory/measures/regular-measures/support-membership-by-positive-mass-in-every-nei/closed-conull-sets-contain-the-support.md)
- [Second-countable topological space](../../../../Topology/topological-spaces/topological-bases-and-countability-axioms/second-countable-topological-space.md): rational intervals restricted to $K$ form a countable basis.
- [The support of a measure on a hereditarily Lindelöf space is conull](../../../../MeasureTheory/measures/regular-measures/support-membership-by-positive-mass-in-every-nei/support-of-a-measure-is-conull.md): every subspace of $K$ inherits such a basis, so each open cover has a countable subcover.
- [The complex exponential is holomorphic and equal to its own derivative](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-exponential-derivative.md): in particular the exponential is continuous.

## Expansion

Express $\|(f(A)-cI)v\|^2$ as a scalar integral. Use the closed level set of $f$ for one implication and the full measure of the support for the other.

## Sources

Derived here from the linked results.
