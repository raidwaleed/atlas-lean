/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Normed.SimultaneousUnboundedness

/-!
# Thresholds, rates, and the two obstructions to simultaneous unboundedness
-/

open MathlibExt Set Filter
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

-- Threshold zero does not need completeness.
example (U : Set (E →L[ℝ] ℝ)) (h : ∀ C : ℝ, ∃ T ∈ U, C < ‖T‖) :
    Dense {x : E | 0 < ⨆ T : U, ENNReal.ofReal ‖T.val x‖} := by
  obtain ⟨he, _, hd⟩ := (open_dense_operator_threshold U h).2.2 0 le_rfl
  rw [he] at hd
  simpa using hd

-- The same x works in every row, with no common choice of indices required.
example [CompleteSpace E] (T : ℕ → ℕ → E →L[ℝ] ℝ) (r : ℕ → ℕ → ℝ)
    (hr : ∀ m n, 0 < r m n) (hu : ∀ m (C : ℝ), ∃ n, C < ‖T m n‖ / r m n) :
    ∃ x : E, ∀ m, limsup (fun n => (↑(‖T m n x‖ / r m n) : EReal)) atTop = ⊤ :=
  ((dense_Gdelta_simultaneously_unbounded (𝕜 := ℝ) (E := E) (fun _ => ℝ)).2 T r hr hu).2.nonempty

-- Both scalar rows have infinite limsup at one.
example (b : Bool) :
    limsup (fun n : ℕ => (↑‖(if decide (Even n) = b then
      (n : ℝ) • ContinuousLinearMap.id ℝ ℝ else 0) 1‖ : EReal)) atTop = ⊤ :=
  (limits_of_simultaneous_unboundedness.{0, 0} (𝕜 := ℝ)).1.2.1 1 one_ne_zero b

-- An annihilating family exists in every dimension at least two, including infinite rank.
example [CompleteSpace E] (h : 2 ≤ Module.rank ℝ E) :
    ∃ φ : {y : E // y ≠ 0} → E →L[ℝ] ℝ, ∀ y, φ y ≠ 0 ∧ φ y y.val = 0 :=
  ((limits_of_simultaneous_unboundedness (𝕜 := ℝ)).2 h).1
