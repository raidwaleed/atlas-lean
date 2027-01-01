# Arithmetic of fixed-width words modulo a power of two

For each natural width $w$, the map sending a $w$-bit vector to its unsigned value is a ring isomorphism onto the integers from $0$ through $2^w-1$ with arithmetic modulo $2^w$. The inverse writes the representative in exactly $w$ bits. Both zero and one are reduced modulo $2^w$; at width zero the ring has one element.

## Idea

Discarding the carry from the most significant bit subtracts a multiple of $2^w$. The same residue therefore results whether one truncates the binary arithmetic or reduces the answer modulo $2^w$.

## Statements

- [The ring equivalence between bit vectors and finite residues](the-ring-equivalence-between-bit-vectors-and-fin.md) — `BitVec.equivFin`.

## In Mathlib

- [`ZMod.finEquiv`](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Data/ZMod/Basic.lean#L45 "ZMod.finEquiv") — the positive-modulus identification with the residue ring.
