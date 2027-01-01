# Which residue rings have cyclic unit groups?

For $n\in\mathbb N$, the multiplicative group of invertible elements of $\mathbb Z/n\mathbb Z$ is cyclic exactly for $n=0,1,2,4$, and for $n=p^m$ or $n=2p^m$ with $p$ an odd prime and $m\ge1$. At modulus zero the unit group is the two-element group of units of $\mathbb Z$.

## Idea

An element of maximal possible order must generate all the units at once. Separating a modulus into prime powers makes visible the obstructions that arise when more than one independent even-order factor is present.

## Statements

- [Classification of moduli admitting a primitive root](classification-of-moduli-admitting-a-primitive-r.md) — `ZMod.isCyclic_units_iff`.

## In Mathlib

- [`Nat.pow_totient_mod_eq_one`](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/NumberTheory/PowModTotient.lean#L36 "Nat.pow_totient_mod_eq_one") — the totient exponent bound for a unit modulo n.
- [`ZMod.unitOfIsCoprime`](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Data/ZMod/Units.lean#L152 "ZMod.unitOfIsCoprime") — turning a coprime integer representative into a unit.
- [`ZMod.eq_zero_iff_gcd_ne_one`](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Data/ZMod/Coprime.lean#L32 "ZMod.eq_zero_iff_gcd_ne_one") — the prime-modulus test for a vanishing residue.
