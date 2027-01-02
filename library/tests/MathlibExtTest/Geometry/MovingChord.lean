/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.MovingChord
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum

open Set

local notation "V" => EuclideanSpace ℝ (Fin 2)

-- Antipodal endpoints with a fixed midpoint give a diameter through the origin.
example (x : V) (hx : x ≠ 0) :
    LinearMap.det (fderiv ℝ (fun y : V ↦ -y) x).toLinearMap = 1 := by
  have h : ∀ y ∈ ({0}ᶜ : Set V), ‖-y‖ = ‖y‖ ∧ -y ≠ y ∧
      ∃ q ∈ Ioo (0 : ℝ) 1, (0 : V) = (1 - q) • y + q • (-y) := by
    intro y hy
    refine ⟨norm_neg y, ?_, 1 / 2, by constructor <;> norm_num, by module⟩
    intro he
    have htwo : (2 : ℝ) • y = 0 := by rw [two_smul, ← neg_eq_iff_add_eq_zero, he]
    exact hy ((smul_eq_zero.mp htwo).resolve_left two_ne_zero)
  have hp : ∀ v, ∃ c : ℝ, fderiv ℝ (fun _ : V ↦ (0 : V)) x v = c • (-x - x) := by
    intro v
    exact ⟨0, by simp⟩
  have hd := MovingChord.signed_chord_determinant {0}ᶜ (fun y ↦ -y) (fun _ ↦ 0) x
    isOpen_compl_singleton hx h differentiableAt_id.neg (differentiableAt_const _) hp
  simpa [hx] using hd
