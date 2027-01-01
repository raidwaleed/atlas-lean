# Bézout coefficients computed by the Euclidean algorithm

For all integers $x,y$, the extended Euclidean algorithm gives integer coefficients $A(x,y),B(x,y)$ satisfying $\gcd(x,y)=xA(x,y)+yB(x,y)$, with the greatest common divisor taken nonnegative, including $\gcd(0,0)=0$.

## Idea

Each remainder can be tracked as a combination of the two starting integers. Recording its two coefficients retains more information than computing the gcd alone.

## Statements

- [An integer linear combination equal to the greatest common divisor](an-integer-linear-combination-equal-to-the-great.md) — `Int.gcd_eq_gcd_ab`.

## In Mathlib

- [`Nat.gcd_greatest`](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Data/Nat/GCD/Basic.lean#L38 "Nat.gcd_greatest") — the divisibility characterisation of the natural-number gcd.
- [`Int.coe_gcd`](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Algebra/GCDMonoid/Nat.lean#L131 "Int.coe_gcd") — compatibility with the normalised gcd in the integer ring.
- [`PNat.gcd_eq`](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Data/PNat/Xgcd.lean#L448 "PNat.gcd_eq") — correctness of the positive-natural extended-gcd output.
