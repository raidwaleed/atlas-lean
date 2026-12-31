/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ArithmeticFunction.JordanTotient

/-!
# Finite products of the Eisenstein sieve factors

Apply the finite Möbius expansion to the multiplicative weight `φ(s)^k / s^(d+k)`.
The order-one Jordan totient gives both multiplicativity and the values at primes.
-/

open ArithmeticFunction

namespace MathlibExt

/-- **Finite products of the Eisenstein sieve factors.** For integers `d ≥ 2`, `k ≥ 1`
and `M ≥ 1`, the product of `1 - (p - 1)^k / p^(d+k)` over the distinct prime divisors of
`M` equals the sum of `μ(s) φ(s)^k / s^(d+k)` over all positive divisors `s` of `M`.
The Möbius function vanishes on nonsquarefree divisors. For `M = 1` the product is empty
and the sole summand is `1`. The sieve assumes `d ≥ 2`, but the finite identity needs only
`k ≥ 1` to ensure both exponents are positive. -/
public theorem totient_moebius_product (d k M : ℕ) (_hd : 2 ≤ d) (hk : 1 ≤ k) (hM : 1 ≤ M) :
    (∏ p ∈ M.primeFactors, (1 - ((p : ℚ) - 1) ^ k / (p : ℚ) ^ (d + k))) =
      ∑ s ∈ M.divisors, (moebius s : ℚ) * (s.totient : ℚ) ^ k / (s : ℚ) ^ (d + k) := by
  let w := ((jordanTotient 1 : ArithmeticFunction ℚ).ppow k).pdiv
    ((ArithmeticFunction.id : ArithmeticFunction ℚ).ppow (d + k))
  have hw : w.IsMultiplicative :=
    (isMultiplicative_jordanTotient 1).natCast.ppow.pdiv isMultiplicative_id.natCast.ppow
  have hw' (s : ℕ) : w s = (jordanTotient 1 s : ℚ) ^ k / (s : ℚ) ^ (d + k) := by
    have hdk : 0 < d + k := hk.trans (Nat.le_add_left k d)
    simp only [w, pdiv_apply, ppow_apply hk, ppow_apply hdk, natCoe_apply, id_apply]
  refine Eq.trans ?_ ((hw.prodPrimeFactors_one_sub w (Nat.ne_of_gt hM)).trans ?_)
  · refine Finset.prod_congr rfl fun p hp => ?_
    have h := Nat.prime_of_mem_primeFactors hp
    rw [hw', jordanTotient_prime h, pow_one, Nat.cast_sub h.one_le, Nat.cast_one]
  · refine Finset.sum_congr rfl fun s _ => ?_
    rw [hw', jordanTotient_one_apply, mul_div_assoc]

end MathlibExt
