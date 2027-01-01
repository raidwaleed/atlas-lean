# Euclid’s theorem: a prime at or above every bound

For each natural number $n$ (including zero), there is a prime natural number $p$ with $n\le p$. The bound is inclusive: if $n$ is prime, $p=n$ is allowed.

## Idea

Every prime at most $n$ divides the factorial $n!$, so none of them divides $n!+1$. Yet $n!+1$ is greater than one and has a prime divisor. It is the divisor, not necessarily the number $n!+1$ itself, that supplies a new prime.

## Statements

- [A prime at least as large as any given natural number](a-prime-at-least-as-large-as-any-given-natural-n.md) — `Nat.exists_infinite_primes`.

## In Mathlib

- [`Nat.not_bddAbove_setOfPred_prime`](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Data/Nat/Prime/Infinite.lean#L50 "Nat.not_bddAbove_setOfPred_prime") — the set of primes has no upper bound.
- [`Nat.infinite_setOfPred_prime`](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Data/Nat/PrimeFin.lean#L30 "Nat.infinite_setOfPred_prime") — the same conclusion expressed as infinitude of the set of primes.
