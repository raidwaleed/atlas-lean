/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Normed.Operator.ContinuousRightInverse

example {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (f : E →L[ℝ] F) (hf : Function.Surjective f) :
    ∃ C > 0, ∃ s : C(F, E), s 0 = 0 ∧ Function.RightInverse s f ∧ ∀ y, ‖s y‖ ≤ C * ‖y‖ := by
  obtain ⟨C, hC, s, hs, hnorm⟩ := f.exists_continuous_bounded_rightInverse hf
  have hzero : ‖s 0‖ ≤ 0 := by simpa only [norm_zero, mul_zero] using hnorm 0
  exact ⟨C, hC, s, norm_eq_zero.mp (le_antisymm hzero (norm_nonneg _)), hs, hnorm⟩

example {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E →L[ℝ] F) (g : F → E) (hg : Continuous g) (C : ℝ) (hC : 0 ≤ C)
    (hNorm : ∀ y, ‖g y‖ ≤ C * ‖y‖)
    (hResidual : ∀ y, ‖y - f (g y)‖ ≤ (1 / 2 : ℝ) * ‖y‖) :
    ∃ s : F → E, Continuous s ∧ Function.RightInverse s f ∧ ∀ y, ‖s y‖ ≤ 2 * C * ‖y‖ :=
  f.exists_continuous_rightInverse_of_approximate g hg C hC hNorm hResidual

example {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E →L[ℝ] F) (g : F → E) (hg : Continuous g)
    (hNorm : ∀ y, ‖g y‖ ≤ 0 * ‖y‖)
    (hResidual : ∀ y, ‖y - f (g y)‖ ≤ (1 / 2 : ℝ) * ‖y‖) :
    ∀ y : F, y = 0 := by
  obtain ⟨s, _, hright, hbound⟩ :=
    f.exists_continuous_rightInverse_of_approximate g hg 0 le_rfl hNorm hResidual
  intro y
  have hz : ‖s y‖ ≤ 0 := by simpa only [mul_zero, zero_mul] using hbound y
  have hs : s y = 0 := norm_eq_zero.mp (le_antisymm hz (norm_nonneg _))
  exact (hright y).symm.trans (by rw [hs, map_zero])
