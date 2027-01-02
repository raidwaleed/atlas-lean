# The universal property of a finite least common multiple

Let $M$ be a commutative monoid with zero in which nonzero factors cancel, equipped with a normalized gcd monoid structure (gcd and lcm are fixed by normalization). For a finite set $S$, a family $f(i)\in M$ indexed by $i\in S$, and $a\in M$, the least common multiple of the $f(i)$ divides $a$ exactly when $f(i)$ divides $a$ for every $i\in S$.

## Idea

The condition expresses leastness in the divisibility order, not in a numerical order.

## Statements

- [The universal property of a finite least common multiple](statement.md) — `Finset.lcm_dvd_iff`.

## In Mathlib

- [The least common multiple divides the finite product — `Finset.lcm_dvd_prod`](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Algebra/GCDMonoid/FinsetLemmas.lean#L30 "Finset.lcm_dvd_prod")
- [Folding least common multiples over a multiset — `Multiset.lcm`](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Algebra/GCDMonoid/Multiset.lean#L45 "Multiset.lcm")
