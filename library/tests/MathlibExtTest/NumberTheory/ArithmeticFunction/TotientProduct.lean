/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ArithmeticFunction.TotientProduct
import Mathlib.Tactic.NormNum

/-! # The empty product and a repeated prime in the Eisenstein sieve -/

open ArithmeticFunction MathlibExt

/-- At `M = 1` the empty product equals the term for the unique divisor `1`. -/
example (d k : ℕ) (hd : 2 ≤ d) (hk : 1 ≤ k) :
    (∑ s ∈ ({1} : Finset ℕ), (moebius s : ℚ) * (s.totient : ℚ) ^ k / (s : ℚ) ^ (d + k)) = 1 := by
  simpa only [Nat.primeFactors_one, Finset.prod_empty, Nat.divisors_one] using
    (totient_moebius_product d k 1 hd hk le_rfl).symm

/-- At `M = 20` the product uses `2` and `5` once each, not `3`. The divisor sum still
includes the terms at `4` and `20`, where the Möbius function vanishes. -/
example : (∑ s ∈ Nat.divisors 20, (moebius s : ℚ) * (s.totient : ℚ) ^ 2 / (s : ℚ) ^ 4) =
    1827 / 2000 := by
  have hp : Nat.primeFactors 20 = {2, 5} := by
    rw [show 20 = 2 ^ 2 * 5 by decide, Nat.primeFactors_mul (by decide) (by decide),
      Nat.primeFactors_prime_pow (by decide) Nat.prime_two, Nat.prime_five.primeFactors]
    simp
  rw [← totient_moebius_product 2 2 20 le_rfl (by decide) (by decide), hp,
    Finset.prod_pair (by decide : (2 : ℕ) ≠ 5)]
  norm_num
