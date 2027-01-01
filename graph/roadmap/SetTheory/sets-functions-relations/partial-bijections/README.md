# Partial bijections

A partial equivalence between types $A,B$ records functions in both directions and specified subsets $S$ of $A$ and $T$ of $B$. Each function sends its specified subset into the other. Their composites are the identity on $S$ and $T$, respectively.

## Idea

Only the restrictions must be inverse: values of the total functions outside the designated subsets do not participate in those laws.

## Statements

- [Definition of partial bijections (`PartialEquiv`)](definition-of-partial-bijections.md).

## In Mathlib

- [An alternative representation by optional maps, with matching pairs in the two directions](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Basic/PEquiv.lean#L55 "PEquiv").
