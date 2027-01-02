/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.LemniscateAreaLowerBoundErdosProblem116

/-! # Tests for the polynomial lower bound for lemniscate areas

The examples check the shape of the proved bound, that it forces positive area for every admissible
choice of zeros, and that it applies to concrete polynomials.
-/

open MeasureTheory
open MathlibExt.Analysis.LemniscateAreaLowerBoundErdosProblem116Wanted

/-- The bound, written out. -/
example : ∃ c : ℝ, 0 < c ∧ ∃ C : ℕ, ∀ n : ℕ, 0 < n → ∀ z : Fin n → ℂ, (∀ i, ‖z i‖ ≤ 1) →
    ENNReal.ofReal (c / (n : ℝ) ^ C) ≤ volume {w : ℂ | ‖∏ i, (w - z i)‖ < 1} :=
  lemniscateAreaPolynomialLowerBound_holds

/-- Every admissible lemniscate has positive area. -/
private theorem volume_lemniscate_pos {n : ℕ} (hn : 0 < n) (z : Fin n → ℂ)
    (hz : ∀ i, ‖z i‖ ≤ 1) : 0 < volume {w : ℂ | ‖∏ i, (w - z i)‖ < 1} := by
  obtain ⟨c, hc, C, h⟩ := lemniscateAreaPolynomialLowerBound_holds
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  exact (ENNReal.ofReal_pos.mpr (by positivity)).trans_le (h n hn z hz)

/-- The two zeros `1` and `-1` on the unit circle: `{w : |(w - 1) (w + 1)| < 1}`. -/
example : 0 < volume {w : ℂ | ‖(w - 1) * (w + 1)‖ < 1} := by
  have h := volume_lemniscate_pos (n := 2) two_pos ![1, -1] (by
    intro i
    fin_cases i <;> simp)
  simpa [Fin.prod_univ_two] using h

/-- For `n` coincident zeros on the unit circle the bound is uniform in the polynomial's degree. -/
example : ∃ c : ℝ, 0 < c ∧ ∃ C : ℕ, ∀ n : ℕ, 0 < n →
    ENNReal.ofReal (c / (n : ℝ) ^ C) ≤ volume {w : ℂ | ‖(w - 1) ^ n‖ < 1} := by
  obtain ⟨c, hc, C, h⟩ := lemniscateAreaPolynomialLowerBound_holds
  refine ⟨c, hc, C, fun n hn => ?_⟩
  simpa using h n hn (fun _ => 1) (by simp)
