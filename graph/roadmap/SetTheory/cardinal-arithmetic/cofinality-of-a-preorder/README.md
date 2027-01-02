# Cofinality of a preorder

The cofinality of a preorder is the infimum of the cardinalities of its cofinal subsets. A subset is cofinal when each element of the preorder is at most some element of the subset.

## Idea

Cofinality measures the size of a collection needed to reach arbitrarily far in the order, not the size of the whole order.

## Statements

- [The least size of a cofinal subset (`Order.cof`)](the-least-size-of-a-cofinal-subset.md).

## In Mathlib

- [The cofinality of a well-order depends only on its ordinal type](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/SetTheory/Cardinal/Cofinality/Ordinal.lean#L50 "Ordinal.cof").
- [A monotone map from a linear order to a partial order of size below the source cofinality is eventually constant](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/SetTheory/Cardinal/EventuallyConst.lean#L40 "Filter.EventuallyConst.of_monotone_of_lt_cof").
