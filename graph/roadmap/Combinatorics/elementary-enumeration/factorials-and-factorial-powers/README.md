# Factorials and factorial powers

The factorial of zero is one. For each natural $n$, the factorial of $n+1$ is $(n+1)n!$.

## Idea

To arrange $n+1$ distinct objects in order, choose the first object and permute the rest. The empty arrangement accounts for the initial value.

## Statements

- [The recursive factorial function](the-recursive-factorial-function.md) (`Nat.factorial`)
- [Splitting a factorial at a falling factorial](factorial-mul-desc-factorial.md) (`Nat.factorial_mul_descFactorial`)
- [Monotonicity of falling factorials](desc-factorial-le.md) (`Nat.descFactorial_le`)

## In Mathlib

- [`Nat.factorial_eq_prod_range_add_one`](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Data/Nat/Factorial/BigOperators.lean#L45 "Nat.factorial_eq_prod_range_add_one") — Writing the recursive factorial as a finite product.
- [`Nat.cast_descFactorial_two`](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Data/Nat/Factorial/Cast.lean#L40 "Nat.cast_descFactorial_two") — Casting the two-factor falling factorial.
- [`IsUnit.natCast_factorial_of_le`](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Data/Nat/Factorial/NatCast.lean#L31 "IsUnit.natCast_factorial_of_le") — Passing invertibility from a factorial to smaller factorials.
- [`Nat.ascFactorial`](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Data/Nat/Factorial/Basic.lean#L200 "Nat.ascFactorial") — The rising factorial starts at the input and increases successive factors.
- [`Nat.descFactorial`](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Data/Nat/Factorial/Basic.lean#L332 "Nat.descFactorial") — The falling factorial decreases successive factors.
