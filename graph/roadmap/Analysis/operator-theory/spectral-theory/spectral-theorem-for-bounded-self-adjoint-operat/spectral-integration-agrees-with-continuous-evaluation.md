# Spectral integration agrees with continuous evaluation

Let $A$ be a bounded self-adjoint operator on a nonzero separable complex Hilbert space, $K=\sigma(A)\subseteq\mathbb R$ and $P$ its spectral resolution. If $f:K\to\mathbb C$ is continuous, then

$$\int_K f(\lambda)\,dP(\lambda)=f(A),$$

where the right side uses the continuous functional calculus. On the left one may extend $f$ by zero off $K$ for the Borel calculus; this extension need not be continuous on the real line.

## Depends on

- [Hilbert space](../../../hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md)
- [Separable space](../../../../Topology/topological-spaces/topological-bases-and-countability-axioms/separable-space.md)
- [Bounded linear operator between normed spaces, and its operator norm](../../bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-linear-operator.md)
- [Adjoint of a bounded operator between Hilbert spaces](../../bounded-operators/adjoints-projections-and-block-operators/hilbert-adjoint-operator.md)
- [Continuous map between topological spaces](../../../../Topology/topological-spaces/continuous-map.md)
- [Applying a scalar function on the spectrum](../../../operator-algebras/banach-algebras-and-functional-calculus/continuous-functional-calculus/applying-a-scalar-function-on-the-spectrum.md)
- [Projection-valued measures on a Hilbert space](../spectral-measures-and-integrals/projection-valued-measures.md)
- [Spectral integration against a projection-valued measure](../spectral-measures-and-integrals/spectral-integration-against-a-pvm.md)

## Proof depends on

- [The C\*-algebra of bounded operators on a Hilbert space](../../../operator-algebras/representations-and-states/gns-construction/bounded-operators-hilbert-cstar-algebra.md)
- [A self-adjoint element of a unital C*-algebra has real spectrum](../../../operator-algebras/banach-algebras-and-functional-calculus/spectra-of-elements-in-c-algebras/cstar-hermitian-real-spectrum.md)
- [Spectral radius formula in a complex Banach algebra](../../../operator-algebras/banach-algebras-and-functional-calculus/spectral-radius-formula.md): the compactness assertion for the spectrum.
- [Arbitrary-Hilbert spectral resolution and measurable calculus](../spectral-measures-and-integrals/unbounded-self-adjoint-and-trace-class-operators.md)
- [The spectrum of a self-adjoint operator from its interval projections](../spectrum-of-self-adjoint-operators/the-spectrum-from-projections-of-open-intervals.md): the projection on the spectrum is the identity.
- [Unital star homomorphism of bounded spectral integration](../spectral-measures-and-integrals/integral-representation/spectral-integral-star-alg-hom.md)
- The continuous calculus is a unital star homomorphism sending the coordinate to the operator (Mathlib, `cfcHom` and `cfcHom_id`).
- [Stone–Weierstrass theorem for star subalgebras](../../../../Topology/function-spaces/stone-weierstrass-star-subalgebra.md): complex polynomials in the real coordinate separate points and are closed under conjugation.
- [Uniform limits give operator-norm spectral limits](../spectral-measures-and-integrals/integral-representation/tendsto-spectral-integral.md)
- [Passing a uniform spectral limit through evaluation](../../../operator-algebras/banach-algebras-and-functional-calculus/uniform-convergence-in-continuous-functional-cal/passing-a-uniform-spectral-limit-through-evaluat.md)

## Expansion

Work on $K$ throughout. Compare the two maps first on constants and the coordinate function, then on polynomials, then take uniform limits. If using extensions by zero, the indicator of $K$ represents the unit.

## Sources

Derived here from the linked results.
