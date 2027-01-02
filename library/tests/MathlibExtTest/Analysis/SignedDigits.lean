/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.SignedDigits
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open MathlibExt

-- The initial tie rounds up. In base four the next digit attains the negative bound.
example : ∃ a : ℕ → ℤ, a 0 = 1 ∧ a 1 = -2 ∧
    HasSum (fun k => (a k : ℝ) * ((4 : ℝ) ^ k)⁻¹) (1 / 2) := by
  obtain ⟨a, h, _, _, hs⟩ :=
    (nearest_truncations_signed_expansion 4 (1 / 2) (by decide) (by norm_num)).2
  have h₀ := h 0
  have h₁ := h 1
  norm_num at h₀ h₁
  refine ⟨a, ?_, ?_, hs⟩
  · exact_mod_cast h₀.symm
  · exact_mod_cast (show (a 1 : ℝ) = -2 by linarith)

-- In base three the next grid also has a tie, so the digit is -1, not -2.
example : ∃ a : ℕ → ℤ, a 1 = -1 ∧ HasSum (fun k => (a k : ℝ) * ((3 : ℝ) ^ k)⁻¹) (1 / 2) := by
  obtain ⟨a, h, _, _, hs⟩ :=
    (nearest_truncations_signed_expansion 3 (1 / 2) (by decide) (by norm_num)).2
  have h₁ := h 1
  norm_num at h₁
  exact ⟨a, by exact_mod_cast (show (a 1 : ℝ) = -1 by linarith), hs⟩

-- Both endpoints are allowed in every base and have the corresponding initial digit.
example (b : ℕ) (hb : 2 ≤ b) (z : ℝ) (hz : z = 0 ∨ z = 1) :
    ∃ a : ℕ → ℤ, (a 0 : ℝ) = z ∧ HasSum (fun k => (a k : ℝ) * ((b : ℝ) ^ k)⁻¹) z := by
  obtain ⟨a, h, _, _, hs⟩ :=
    (nearest_truncations_signed_expansion b z hb (by rcases hz with rfl | rfl <;> simp)).2
  refine ⟨a, ?_, hs⟩
  have h₀ := (h 0).symm
  rcases hz with rfl | rfl <;> norm_num at h₀ ⊢ <;> exact h₀
