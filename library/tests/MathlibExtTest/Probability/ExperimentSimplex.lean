/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.ExperimentSimplex

/-! # Boundary allocations and separation of experiment laws -/

open Finset MathlibExt MeasureTheory

-- Only one experiment is informative. Its count can be any nonnegative real, including zero.
example : ∃ I : ℝ,
    IsGreatest ((fun q : Bool → ℝ ↦ q true * 2) '' {q | (∀ e, 0 ≤ q e) ∧ ∑ e, q e = 1}) I ∧
    0 < I ∧ ∀ t : ℝ, 0 ≤ t → t * 2 ≤ I * t := by
  let D := fun (_ : Unit) (e : Bool) ↦ if e then (2 : ℝ) else 0
  obtain ⟨I, hmax, hI, h⟩ := experiment_max_min_rate_pos D
    (by intro j e; cases e <;> simp [D]) (fun j ↦ ⟨true, by simp [D]⟩)
  refine ⟨I, ?_, hI, fun t ht ↦ ?_⟩
  · simpa [D] using hmax
  · simpa [D] using h (fun e ↦ if e then t else 0) (by intro e; cases e <;> simp [ht])

-- An actual maximizing distribution gives strictly positive information against every rival.
example {Θ E Ω : Type*} [Fintype Θ] [Nontrivial Θ] [Fintype E] [MeasurableSpace Ω]
    (P : Θ → E → Measure Ω) [∀ i e, IsProbabilityMeasure (P i e)]
    (hac : ∀ i j e, P i e ≪ P j e)
    (h₂ : ∀ i j, i ≠ j → ∀ e, MemLp (llr (P i e) (P j e)) 2 (P i e))
    (hsep : ∀ i j, i ≠ j → ∃ e, 0 < ∫ x, llr (P i e) (P j e) x ∂P i e) (i : Θ) :
    ∃ q : E → ℝ, ((∀ e, 0 ≤ q e) ∧ ∑ e, q e = 1) ∧ ∀ j, j ≠ i →
      0 < ∑ e, q e * ∫ x, llr (P i e) (P j e) x ∂P i e := by
  classical
  obtain ⟨I, ⟨⟨q, hq, rfl⟩, _⟩, hpos, _⟩ := experiment_max_min_rate_pos_of_llr P hac h₂ hsep i
  exact ⟨q, hq, fun j hj ↦ (lt_inf'_iff _).mp hpos ⟨j, hj⟩ (mem_univ _)⟩
