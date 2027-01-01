# Complexes supported in one degree

Fix a complex shape whose indices have decidable equality, and a category with a zero object and zero morphisms. At a chosen index $j$, the single-degree functor sends an object $A$ to the complex with $A$ in degree $j$ and zero in every other degree, with all differentials zero. It sends $f:A\to B$ to $f$ in degree $j$ and to zero elsewhere.

## Idea

With no nonzero incoming or outgoing differential, every element of a module in the chosen degree is a cycle and none is a nonzero boundary.

## Statements

- [Complexes supported in one degree](statement.md) (`HomologicalComplex.single`)

## In Mathlib

- Homology in the chosen degree is canonically the original object: [`HomologicalComplex.singleObjHomologySelfIso`](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Algebra/Homology/SingleHomology.lean#L66 "HomologicalComplex.singleObjHomologySelfIso").
