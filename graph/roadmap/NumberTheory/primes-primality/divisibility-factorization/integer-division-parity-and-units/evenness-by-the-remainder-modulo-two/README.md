# Evenness by the remainder modulo two

For every integer $n$, there is an integer $k$ with $n=2k$ if and only if the Euclidean remainder of $n$ on division by $2$ is $0$.

## Idea

Think of counting in pairs. Adding or removing a pair changes the quotient by one without changing the remainder. This works on either side of zero: for instance, $-5=2(-3)+1$.

## Statements

- [An integer is even exactly when its remainder is zero](statement.md) — `Int.even_iff`.

## In Mathlib

- [Evenness of a natural number by its remainder modulo two](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Algebra/Group/Nat/Even.lean#L30 "Nat.even_iff")
- [Odd integers give the other remainder, one](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Algebra/Ring/Int/Parity.lean#L31 "Int.odd_iff")
