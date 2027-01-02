# Polynomial functors

For a natural number $n$, an $n$-variable polynomial functor is specified by a type $A$ of shapes and, for each shape $a$, an $n$-tuple of types of positions. The shapes and all position types lie in the same universe.

## Idea

Think of the variables as colours. Once the shape is fixed, a position of colour $i$ can be filled only by an element of the input type of colour $i$.

## Statements

- [Shapes and positions in several variables](shapes-and-positions-in-several-variables.md) (`MvPFunctor`).

## In Mathlib

- [Evaluating the polynomial by filling the positions of a chosen shape](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Data/PFunctor/Multivariate/Basic.lean#L46 "MvPFunctor.Obj").
- [Encoding the input types as a family indexed by the $n$ coordinates](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Data/TypeVec.lean#L41 "TypeVec").
- [Polynomial data in one variable: one position type for each shape](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Data/PFunctor/Univariate/Basic.lean#L35 "PFunctor").
