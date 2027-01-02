# The tensor product of graded objects

Let $I$ be an additive monoid and $C$ a monoidal category. For $I$-graded objects $X,Y$, assume that for each $n\in I$ the coproduct over all $(i,j)\in I\times I$ with $i+j=n$ exists. The degree-$n$ component of their tensor is the coproduct of $X_i\otimes Y_j$ over ordered pairs with $i+j=n$.

## Idea

A homogeneous tensor has the sum of the two input degrees. Keeping every way to obtain the same sum accounts for the coproduct rather than a single summand.

## Statements

- [The tensor product of graded objects](statement.md) (`CategoryTheory.GradedObject.Monoidal.tensorObj`)

## In Mathlib

- For the two chosen factorizations of the triple-degree indexing map, lift a bifunctor associator when the intermediate reindexed coproducts exist and both iterated constructions satisfy the triple-coproduct compatibility conditions: [`CategoryTheory.GradedObject.mapBifunctorAssociator`](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/CategoryTheory/GradedObject/Associator.lean#L57 "CategoryTheory.GradedObject.mapBifunctorAssociator").
- Apply a curried bifunctor to the separate degrees of two graded objects: [`CategoryTheory.GradedObject.mapBifunctor`](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/CategoryTheory/GradedObject/Bifunctor.lean#L41 "CategoryTheory.GradedObject.mapBifunctor").
- For a commutative additive grading with decidable equality, lift a braiding on the coefficient category to graded objects when all graded tensors exist, both triple-tensor compatibility conditions and the fourfold extensionality condition hold, and the coefficient category has an initial object preserved by tensoring on either side: [`CategoryTheory.GradedObject.braidedCategory`](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/CategoryTheory/GradedObject/Braiding.lean#L163 "CategoryTheory.GradedObject.braidedCategory").
- The corresponding trifunctor construction organizes triples of degrees: [`CategoryTheory.GradedObject.mapTrifunctor`](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/CategoryTheory/GradedObject/Trifunctor.lean#L62 "CategoryTheory.GradedObject.mapTrifunctor").
- For a bifunctor $F:C\times D\to D$, suppose $C$ has an initial object and each $F(-,Y)$ preserves it. Given $X$ with $F(X,-)\cong 1_D$, the graded left unitor exists for reindexing $p$ with $p(0,j)=j$ when the first index has zero and decidable equality and the required reindexed coproducts exist: [`CategoryTheory.GradedObject.mapBifunctorLeftUnitor`](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/CategoryTheory/GradedObject/Unitor.lean#L106 "CategoryTheory.GradedObject.mapBifunctorLeftUnitor").
