# Simultaneous congruence modulo pairwise coprime moduli

For natural numbers $a,b$ and a finite sequence of pairwise coprime natural moduli $m_i$, the congruence $a\equiv b\pmod{\prod_i m_i}$ holds if and only if $a\equiv b\pmod {m_i}$ for every index $i$. An empty product is one, and congruence modulo zero means equality.

## Idea

A difference divisible by each of several coprime moduli is divisible by their product. This is the uniqueness side of the Chinese remainder theorem: two compatible solutions cannot give different classes modulo the product.

## Statements

- [The solution class modulo the product](the-solution-class-modulo-the-product.md) — `Nat.modEq_list_prod_iff`.

## In Mathlib

- [`Nat.modEq_iff_dvd`](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Data/Nat/ModEq.lean#L114 "Nat.modEq_iff_dvd") — natural congruence as divisibility of the integer difference.
- [`Int.natCast_modEq_iff`](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Data/Int/ModEq.lean#L94 "Int.natCast_modEq_iff") — comparison with congruence after casting to integers.
