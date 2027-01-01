# Tensor-product pushouts of commutative rings

Let $R,A,B$ be commutative rings in the same universe equipped with maps $R\to A$ and $R\to B$. In commutative rings the canonical maps into $A\otimes_R B$ are a pushout cocone. For every commutative ring $T$ in that universe, every pair of ring maps $A\to T$, $B\to T$ agreeing on $R$ determines a unique ring map $A\otimes_R B\to T$ whose composites with the canonical maps from $A$ and $B$ are the given maps.

## Idea

Agreement on the base ring makes multiplication of the two images balanced over the base; this is what lets the map descend to the tensor product.

## Statements

- [Tensor-product pushouts of commutative rings — definition](statement.md) (`CommRingCat.pushoutCoconeIsColimit`)

## In Mathlib

- [A pushout over a field of two nontrivial commutative rings is nontrivial](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Algebra/Category/Ring/LinearAlgebra.lean#L33 "CommRingCat.nontrivial_of_isPushout_of_isField")
