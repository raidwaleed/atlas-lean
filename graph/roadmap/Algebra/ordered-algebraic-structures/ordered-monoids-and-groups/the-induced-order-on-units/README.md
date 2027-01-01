# The induced order on units

Let $M$ be a monoid with a preorder. A unit is an element equipped with a two-sided inverse; write $v(u)$ for its value in $M$. For units $u,w$, one has $v(u)\le v(w)$ in $M$ if and only if $u\le w$ in the induced preorder on units.

## Idea

There is no need to compare the inverse components: the order is pulled back along the function forgetting the inverse.

## Statements

- [The induced order on units](statement.md) — `Units.val_le_val`.

## In Mathlib

- [In a commutative monoid whose multiplication preserves the preorder, multiplication of units inherits that compatibility](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Algebra/Order/Group/Units.lean#L26 "Units.isOrderedMonoid")
