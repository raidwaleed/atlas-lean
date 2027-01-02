# Non-integrality of harmonic numbers

For every natural $n\ge2$, the rational number $H_n=\sum_{j=1}^n 1/j$ is not an integer.

## Idea

Among the denominators up to $n$, only one is divisible by the largest power of two in that range. Its contribution has a power of two in the denominator that the other terms cannot cancel.

## Statements

- [No harmonic sum from the second onward is an integer](no-harmonic-sum-from-the-second-onward-is-an-int.md) — `harmonic_not_int`.

## In Mathlib

- [`padicValRat_two_harmonic`](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/NumberTheory/Harmonic/Int.lean#L32 "padicValRat_two_harmonic") — the two-adic valuation of the harmonic sum.
