# Integer casts respect order

In a partially ordered additive commutative group with one, suppose left translation is monotone and zero is at most one. Then the canonical map from the integers is monotone.

## Idea

Adding one repeatedly cannot decrease a value. No strict positivity of one is assumed.

## Statements

- [Integer casts respect order](statement.md) — `Int.cast_mono`.

## In Mathlib

- [Lower bounds for natural numerals — `one_le_two`](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Algebra/Order/Monoid/NatCast.lean#L47 "one_le_two")
- [Integer bounds derived from membership in a scaled open interval — `IsStrictOrderedRing.int_mem_Icc_of_mul_mem_Ioo`](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Algebra/Order/Ring/Interval.lean#L30 "IsStrictOrderedRing.int_mem_Icc_of_mul_mem_Ioo")
