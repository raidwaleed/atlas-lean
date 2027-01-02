# Primality as having no factorization into smaller factors

A natural number $n$ is prime if and only if $n\ge2$ and there are no natural $a,b<n$ with $ab=n$.

## Idea

For a number larger than one, a factorisation using the unit repeats the original number as the other factor. Requiring both factors to shrink rules out precisely these uninformative factorisations.

## Statements

- [Primality tested by a two-factor decomposition](primality-tested-by-a-two-factor-decomposition.md) — `Nat.prime_iff_not_exists_mul_eq`.
- [The least prime factor does not exceed its cofactor](least-prime-factor-and-cofactor.md) (`Nat.minFac_le_div`), a bound on the two factors when the number is composite.

## In Mathlib

- [`Nat.not_prime_of_mul_eq`](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Data/Nat/Prime/Basic.lean#L34 "Nat.not_prime_of_mul_eq") — two nonunit factors obstruct primality in the naturals.
- [`Int.not_prime_of_int_mul`](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Data/Int/NatPrime.lean#L25 "Int.not_prime_of_int_mul") — testing a natural number using factors of either sign.
- [`Nat.prime_iff_prime_int`](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Data/Nat/Prime/Int.lean#L26 "Nat.prime_iff_prime_int") — comparison with the ring-theoretic prime predicate on the integers.
