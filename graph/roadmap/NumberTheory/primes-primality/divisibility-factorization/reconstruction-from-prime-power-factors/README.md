# Reconstruction from prime-power factors

For $n\in\mathbb N$ with $n\ne0$, let $e_p$ be the exponent of $p$ in its prime factorisation. The finite product of $p^{e_p}$ over primes $p$ with $e_p>0$ equals $n$. When $n=1$, this is the empty product.

## Idea

One record per prime stores all multiplicities, unlike a sequence that repeats a prime once for each occurrence. Divisors can then be read by lowering the exponents independently.

## Statements

- [A positive natural number is the product of its recorded prime powers](a-positive-natural-number-is-the-product-of-its.md) — `Nat.prod_factorization_pow_eq_self`.

## In Mathlib

- [`Nat.factorization_prime_le_iff_dvd`](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Data/Nat/Factorization/Basic.lean#L146 "Nat.factorization_prime_le_iff_dvd") — divisibility as coordinatewise comparison of prime exponents.
- [`Nat.divisors_eq_image_Iic_factorization_prod_pow`](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Data/Nat/Factorization/Divisors.lean#L34 "Nat.divisors_eq_image_Iic_factorization_prod_pow") — reconstruction restricted to exponent vectors of divisors.
- [`Nat.multiplicative_factorization`](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Data/Nat/Factorization/Induction.lean#L110 "Nat.multiplicative_factorization") — the same reconstruction for a multiplicative map.
- [`Nat.prod_primeFactorsList`](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Data/Nat/Factors.lean#L74 "Nat.prod_primeFactorsList") — the factor-sequence version of reconstruction.
- [`Nat.mem_primeFactors`](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Data/Nat/PrimeFin.lean#L45 "Nat.mem_primeFactors") — membership of the finite prime support.
- [`PNat.prod_factorMultiset`](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Data/PNat/Factors.lean#L233 "PNat.prod_factorMultiset") — recovery of a positive natural from its prime multiset.
- [`Nat.factors_eq`](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/RingTheory/UniqueFactorizationDomain/Nat.lean#L51 "Nat.factors_eq") — agreement with normalised irreducible factors.
