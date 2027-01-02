/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.KomlosDiscrepancyBanaszczyk1998SqrtLogUpperBoundHolds

open MatrixDiscrepancy KomlosDiscrepancyWanted

namespace MathlibExtTest.Combinatorics.KomlosDiscrepancyBanaszczyk1998SqrtLogUpperBoundHolds

-- Enlarge the coefficient to cover every dimension from two onward.
example : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
    ∀ A : Matrix (Fin n) (Fin n) ℝ, ColumnAdmissible A →
      ∃ x : Fin n → Fin 2,
        ‖A.mulVec (fun j => signValue (x j))‖ ≤ C * Real.sqrt (Real.log n) := by
  obtain ⟨c, hc, N, _, hN⟩ := banaszczyk1998SqrtLogUpperBound_holds
  let r := Real.sqrt (Real.log 2)
  have hr : 0 < r := Real.sqrt_pos_of_pos (Real.log_pos (by norm_num))
  let C := max c (N / r)
  refine ⟨C, hc.trans_le (le_max_left _ _), ?_⟩
  intro n hn A hA
  have hnReal : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hroot : r ≤ Real.sqrt (Real.log n) :=
    Real.sqrt_le_sqrt (Real.log_le_log (by norm_num) hnReal)
  by_cases h : N ≤ n
  · have hb := (dimensionConstant_le_iff n _).mp (hN n h) A hA
    obtain ⟨x, hx⟩ := (discrepancy_le_iff A _).mp hb
    have hx' := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hx
    exact ⟨x, hx'.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _))⟩
  · refine ⟨fun _ => 0, (signing_norm_le_dimension hA _).trans ?_⟩
    have hNr : (N : ℝ) ≤ C * r := (div_le_iff₀ hr).mp (le_max_right _ _)
    have hnN : (n : ℝ) ≤ N := by exact_mod_cast (Nat.le_of_lt (Nat.lt_of_not_ge h))
    exact hnN.trans (hNr.trans (mul_le_mul_of_nonneg_left hroot
      (hc.le.trans (le_max_left _ _))))

-- Dimension one cannot be included because its constant is 1 and its logarithm is 0.
example (c : ℝ) :
    ¬ dimensionConstant 1 ≤ ENNReal.ofReal (c * Real.sqrt (Real.log (1 : ℕ))) := by
  simp [dimensionConstant_one]

end MathlibExtTest.Combinatorics.KomlosDiscrepancyBanaszczyk1998SqrtLogUpperBoundHolds
