# Representations as modules over monoid algebras

For a commutative ring $k$ and a monoid $G$, the category of $k$-linear representations of $G$ is equivalent to the category of modules over the monoid algebra $k[G]$.

## Idea

The action of each monoid element extends by linearity to finite formal sums. Conversely, letting each basis element $g$ act recovers the monoid action.

## Statements

- [Equivalence with the module category](equivalence-with-the-module-category.md) (`Rep.equivalenceModuleMonoidAlgebra`)
- [Monoid algebra and group algebra](monoid-algebra.md) (`MonoidAlgebra`)

## In Mathlib

- [Extending the action to an algebra homomorphism into linear endomorphisms (`Representation.asAlgebraHom`)](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/RepresentationTheory/Basic.lean#L119 "Representation.asAlgebraHom").
