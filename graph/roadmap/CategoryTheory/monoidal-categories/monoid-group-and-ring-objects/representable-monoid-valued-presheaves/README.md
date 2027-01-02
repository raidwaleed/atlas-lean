# Representable monoid-valued presheaves

In a cartesian monoidal category, let a monoid-valued presheaf have underlying set-valued presheaf represented by $X$. The representing bijections give $X$ a monoid structure: its unit represents the identity element over the terminal object, and its multiplication represents the product of the two projections over $X\times X$.

## Idea

The projections are the universal pair of generalized elements. Multiplying this single pair determines multiplication on every test object by naturality.

## Statements

- [Representable monoid-valued presheaves](statement.md) (`CategoryTheory.MonObj.ofRepresentableBy`)

## In Mathlib

- With a braiding on the cartesian monoidal category, a commutative-monoid-valued presheaf with represented underlying presheaf induces a commutative monoid object: [`CategoryTheory.IsCommMonObj.ofRepresentableBy`](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/CategoryTheory/Monoidal/Cartesian/CommMon_.lean#L29 "CategoryTheory.IsCommMonObj.ofRepresentableBy").
- Recovering inversion when the represented presheaf takes values in groups: [`CategoryTheory.GrpObj.ofRepresentableBy`](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/CategoryTheory/Monoidal/Cartesian/Grp.lean#L37 "CategoryTheory.GrpObj.ofRepresentableBy").
- With a braiding on the cartesian monoidal category, representing the underlying presheaf of an abelian-group-valued presheaf gives a commutative group object: [`CategoryTheory.CommGrpObj.ofRepresentableBy`](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/CategoryTheory/Monoidal/Cartesian/CommGrp_.lean#L37 "CategoryTheory.CommGrpObj.ofRepresentableBy").
- Shrinking the monoid-valued Yoneda functor to the universe of local smallness: [`CategoryTheory.shrinkYonedaMon`](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/CategoryTheory/Monoidal/Cartesian/ShrinkYoneda.lean#L46 "CategoryTheory.shrinkYonedaMon").
