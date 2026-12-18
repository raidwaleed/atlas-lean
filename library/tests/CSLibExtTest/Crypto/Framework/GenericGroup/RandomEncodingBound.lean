/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Crypto.Framework.GenericGroup.RandomEncodingBound

/-! # Tests for Shoup's generic group bound with random identifiers -/

namespace Cslib.Crypto.Framework.GenericGroup.RandomEncoding.Tests

/-- Positive test: applying `winProb_lt_sq_div_twice_largestPrime` to `N = 6`, `n = 3`, `q = 1`,
`m = 13` (`Nat.clog 2 6 = 3`, `p = 3`) with a strategy making one `compose` query. -/
example :
    (6 : ℕ).primeFactors.max' (Nat.nonempty_primeFactors.mpr (by decide : 1 < 6)) = 3 ∧
      winProb ((experiment (by decide : 1 < 6) (by decide : 6 ≤ 2 ^ 3) (PMF.pure ())
        ((fun _ _ _ => .query (.compose 0 1) (fun _ => .output 2)) :
          Unit → Strategy 6 3 1)).map
        fun z => decide (z.2 = z.1)) <
        (13 : ℝ) ^ 2 / (2 * ((6 : ℕ).primeFactors.max'
          (Nat.nonempty_primeFactors.mpr (by decide : 1 < 6)))) := by
  have hp : (6 : ℕ).primeFactors.max' (Nat.nonempty_primeFactors.mpr (by decide : 1 < 6)) = 3 := by
    refine le_antisymm (Finset.max'_le _ _ _ fun q hq => ?_) (Finset.le_max' _ _ ?_)
    · rcases Nat.mem_primeFactors.mp hq with ⟨hq_p, hq_dvd, _⟩
      have hq_le : q ≤ 6 := Nat.le_of_dvd (by decide) hq_dvd
      interval_cases q <;> first | omega | exact absurd hq_p (by decide)
    · exact Nat.mem_primeFactors.mpr ⟨by decide, by decide, by decide⟩
  have hclog : Nat.clog 2 6 ≤ 3 := (Nat.clog_le_iff_le_pow (by decide)).mpr (by decide)
  have hm : 1 + 4 * Nat.clog 2 6 ≤ 13 := by omega
  refine ⟨hp, ?_⟩
  exact winProb_lt_sq_div_twice_largestPrime (by decide) (by decide) hm
    (PMF.pure ()) ((fun _ _ _ => .query (.compose 0 1) (fun _ => .output 2)) :
      Unit → Strategy 6 3 1)

/-- Negative boundary test: when `q + 4 * Nat.clog 2 N ≤ m` is dropped (`N = 2`, `n = 1`,
`q = 0`, `m = 1`, `p = 2`), the constant-guess strategy achieves `winProb = 1 / 2`, which
exceeds `1 ^ 2 / (2 * 2) = 1 / 4`. -/
example :
    (2 : ℕ).primeFactors.max' (Nat.nonempty_primeFactors.mpr (by decide : 1 < 2)) = 2 ∧
      (1 : ℝ) ^ 2 / (2 * ((2 : ℕ).primeFactors.max'
        (Nat.nonempty_primeFactors.mpr (by decide : 1 < 2)))) <
        winProb ((experiment (by decide : 1 < 2) (by decide : 2 ≤ 2 ^ 1) (PMF.pure ())
          ((fun _ _ _ => .output 0) : Unit → Strategy 2 1 0)).map
          fun z => decide (z.2 = z.1)) := by
  have hp : (2 : ℕ).primeFactors.max' (Nat.nonempty_primeFactors.mpr (by decide : 1 < 2)) = 2 := by
    simp only [Nat.Prime.primeFactors Nat.prime_two, Finset.max'_singleton]
  have hwin : winProb ((experiment (by decide : 1 < 2) (by decide : 2 ≤ 2 ^ 1) (PMF.pure ())
      ((fun _ _ _ => .output 0) : Unit → Strategy 2 1 0)).map
      fun z => decide (z.2 = z.1)) =
      (1 : ℝ) / 2 := by
    simpa using winProb_of_secret_independent (by decide : 1 < 2) (by decide : 2 ≤ 2 ^ 1)
      (PMF.pure ()) ((fun _ _ _ => .output 0) : Unit → Strategy 2 1 0) (fun _ _ => 0)
      (fun _ _ _ => rfl)
  refine ⟨hp, ?_⟩
  rw [hp, hwin]
  norm_num

end Cslib.Crypto.Framework.GenericGroup.RandomEncoding.Tests
