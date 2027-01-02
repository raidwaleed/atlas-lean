# A prime divisor of a product of primes

Let $M$ be a commutative monoid with zero in which nonzero factors cancel, and let $s$ be a finite multiset of prime elements of $M$. If a prime $p$ divides their product, some entry $q$ of $s$ is associated to $p$: there is a unit $u$ with $pu=q$. Here a unit is an invertible element.

## Idea

The ambiguity is by a unit, so literal equality with a factor is not generally justified.

## Statements

- [A prime divisor of a product of primes](statement.md) — `exists_associated_mem_of_dvd_prod`.

## In Mathlib

- [A prime dividing a list product of primes is a member of that list when the unit group is trivial — `mem_list_primes_of_dvd_prod`](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Data/List/Prime.lean#L54 "mem_list_primes_of_dvd_prod")
