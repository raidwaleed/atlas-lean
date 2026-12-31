/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Concentration.BennettOneStepMGF
import Mathlib.Probability.ProbabilityMassFunction.Monad
import Mathlib.Tactic

/-! # Bennett's one-step moment generating function bound: checks -/

open MeasureTheory ProbabilityTheory Real

namespace MathlibExtTest.Probability.BennettOneStepMGF

-- The outcome types of parts 3 and 4 share a universe; parts 1 and 2 fix it with `.{0}`.

-- The scalar part at `b = 1`, `u = -1`.
example : exp (-1) - 1 - (-1) ≤ (-1) ^ 2 / 1 ^ 2 * (exp 1 - 1 - 1) :=
  bennett_one_step_mgf_bound.{0}.2.1 1 (-1) one_pos (by norm_num)

-- The monotone quotient at `0` and at `1`.
example : (1 / 2 : ℝ) ≤ (exp 1 - 1 - 1) / 1 ^ 2 := by
  have h := bennett_one_step_mgf_bound.{0}.1 (show (0 : ℝ) ≤ 1 by norm_num)
  simpa using h

-- The probability-space part, for a constant variable `X = 0` under any probability measure.
example {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] {t : ℝ}
    (ht : 0 ≤ t) :
    μ[fun _ : Ω ↦ exp (t * 0)] ≤ exp (0 / 1 ^ 2 * (exp (t * 1) - 1 - t * 1)) :=
  bennett_one_step_mgf_bound.2.2.1 μ (fun _ ↦ 0) 1 0 t (memLp_const 0) one_pos
    (ae_of_all _ fun _ ↦ zero_le_one) (by simp) (by simp) ht

-- The discrete part, for a point mass at `-1` on `ℝ` (an uncountable outcome type).
example {t : ℝ} (ht : 0 ≤ t) :
    ∑' a : ℝ, ((PMF.pure (-1 : ℝ)) a).toReal * exp (t * a) ≤
      exp (1 / 1 ^ 2 * (exp (t * 1) - 1 - t * 1)) := by
  refine bennett_one_step_mgf_bound.{0}.2.2.2 (PMF.pure (-1 : ℝ)) id 1 1 t one_pos ?_ ?_ ?_ ?_ ht
  · intro a ha
    rw [PMF.support_pure, Set.mem_singleton_iff] at ha
    simp [ha]
  · exact (hasSum_ite_eq (-1 : ℝ) (1 : ℝ)).summable.congr fun a ↦ by
      by_cases h : a = -1 <;> simp [PMF.pure_apply, h]
  · rw [tsum_eq_single (-1 : ℝ) fun a h ↦ by simp [PMF.pure_apply, h]]
    simp
  · rw [tsum_eq_single (-1 : ℝ) fun a h ↦ by simp [PMF.pure_apply, h]]
    simp

-- The value `1 / 2` at `0` matters: with Lean's `x / 0 = 0` the quotient is not monotone, since
-- its value `e⁻¹` at `-1` exceeds its value `0` at `0`.
example : ¬ Monotone (fun u : ℝ ↦ (exp u - 1 - u) / u ^ 2) := by
  intro h
  have h1 := h (show (-1 : ℝ) ≤ 0 by norm_num)
  norm_num at h1
  linarith [exp_pos (-1)]

end MathlibExtTest.Probability.BennettOneStepMGF
