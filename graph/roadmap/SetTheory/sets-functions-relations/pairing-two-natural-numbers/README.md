# Pairing two natural numbers

The code of a pair of natural numbers $(a,b)$ is $b^2+a$ when $a<b$, and $a^2+a+b$ otherwise.

## Idea

The maximum coordinate determines a square-shaped layer; the remaining coordinate determines the position within that layer.

## Statements

- [Definition of pairing two natural numbers (`Nat.pair`)](definition-of-pairing-two-natural-numbers.md).

## In Mathlib

- [Transferring pairing to a type equipped with a bijection to the naturals](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Logic/Equiv/Nat.lean#L58 "Equiv.prodEquivOfEquivNat").
