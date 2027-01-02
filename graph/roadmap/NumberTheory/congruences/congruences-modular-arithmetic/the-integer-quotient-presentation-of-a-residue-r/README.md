# The integer quotient presentation of a residue ring

For each natural $n$, the quotient ring $\mathbb Z/(n)$ by the ideal of integer multiples of $n$ is isomorphic to the ring of integers modulo $n$. The map sends the coset of $a$ to its residue and the inverse takes a residue to the coset of any integer representative. Addition and multiplication use representatives, the identities are the classes of zero and one, and additive inverse is represented by negation. At $n=0$ the residue ring is $\mathbb Z$.

## Idea

Changing an integer representative by a multiple of $n$ is exactly adding an element to it from the kernel of reduction. Hence taking the quotient removes the ambiguity and nothing more.

## Statements

- [A ring equivalence modulo the principal ideal](a-ring-equivalence-modulo-the-principal-ideal.md) — `Int.quotientSpanNatEquivZMod`.

## In Mathlib

- [`Int.quotientZMultiplesNatEquivZMod`](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Data/ZMod/QuotientGroup.lean#L43 "Int.quotientZMultiplesNatEquivZMod") — the corresponding additive-group quotient.
- [`ZMod.ker_intCastRingHom`](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/RingTheory/ZMod.lean#L32 "ZMod.ker_intCastRingHom") — the kernel of integer reduction.
- [`ZMod.commRing`](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Data/ZMod/Defs.lean#L172 "ZMod.commRing") — the commutative ring structure on residues.
- [`ZMod.valMinAbs_spec`](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Data/ZMod/ValMinAbs.lean#L82 "ZMod.valMinAbs_spec") — a canonical signed representative at positive modulus.
