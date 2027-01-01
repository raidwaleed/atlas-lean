# Morphism properties

Let $C$ have objects, morphisms, identities and composition. A morphism property assigns a proposition to each arrow $f:X\to Y$ for every pair of objects $X,Y$ in $C$.

## Idea

A property can test the endpoints, the arrow itself, or both. Closure under composition is a separate condition, not part of being an arrow property.

## Statements

- [A predicate on the arrows of a category](definition.md) (`CategoryTheory.MorphismProperty`)

## In Mathlib

- [Closure under composition](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/CategoryTheory/MorphismProperty/Composition.lean#L117 "CategoryTheory.MorphismProperty.IsStableUnderComposition")
- [Testing injectivity of the underlying function](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/CategoryTheory/MorphismProperty/Concrete.lean#L42 "CategoryTheory.MorphismProperty.injective")
- [Test a morphism by prescribed properties of its source and target](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/CategoryTheory/MorphismProperty/OfObjectProperty.lean#L31 "CategoryTheory.MorphismProperty.ofObjectProperty")
- [Isomorphisms in a functor category are detected componentwise](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/CategoryTheory/MorphismProperty/FunctorCategory.lean#L87 "CategoryTheory.MorphismProperty.functorCategory_isomorphisms")
