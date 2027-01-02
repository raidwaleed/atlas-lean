/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import MathlibExt.Analysis.ODE.LienardCriticalArc

/-! # Tests for first arcs through a point and the critical arc -/

@[expose] public section

open Filter LienardFirstArc Set

-- `1/2 + 2 = 5/2`, and `1/2` is the smaller of the two roots.
example : lowerRatio (5 / 2) = 1 / 2 := by
  rw [lowerRatio, show ((5 : ℝ) / 2) ^ 2 - 4 = (3 / 2) ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]
  norm_num

-- For the damped oscillator `u' = v - u`, `v' = -u` some first arc passes through `(1, 2)`.
example : ∃ (q : ℝ → ℝ) (U : ℝ), IsFirstArc (fun u => -u) q U ∧ 1 < U ∧ q 1 = 2 := by
  have hd : deriv (fun u : ℝ => -u) = fun _ => -1 := by
    funext u
    simp
  exact exists_firstArc_through (by fun_prop) (by rw [hd]; exact continuous_const)
    tendsto_neg_atTop_atBot (by rw [hd]; norm_num) zero_le_one (by norm_num)

-- Two of its first arcs with different heights stay apart until the lower one turns.
example {q₁ q₂ : ℝ → ℝ} {U₁ U₂ : ℝ} (h₁ : IsFirstArc (fun u => -u) q₁ U₁)
    (h₂ : IsFirstArc (fun u => -u) q₂ U₂) (h : q₁ 0 < q₂ 0) :
    U₁ ≤ U₂ ∧ ∀ u ∈ Ico 0 U₁, q₁ u < q₂ u := by
  have hf : Continuous fun u : ℝ => -u := by fun_prop
  have hU := h₁.turn_le_of_lt hf h₂ h
  exact ⟨hU, fun u hu => h₁.lt_of_lt hf h₂ ⟨le_rfl, h₁.turn_pos⟩ h₂.turn_pos h hu
    (hu.2.trans_le hU)⟩
