/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Ecology.SmithFretwell
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Checks for the Smith–Fretwell optimal offspring size -/

open Domains.Biology.Ecology.SmithFretwell

-- Classic saturating offspring fitness `f(s) = (s - 1) / s` with optimal size `s* = 2`.
private noncomputable def offspringFit (s : ℝ) : ℝ := (s - 1) / s

private lemma offspringFit_div_le (s : ℝ) (hs : 0 < s) :
    offspringFit s / s ≤ offspringFit 2 / 2 := by
  simp only [offspringFit]
  have hsq : 0 ≤ (s - 2) ^ 2 / (4 * s ^ 2) := by positivity
  have hdiff : ((2 : ℝ) - 1) / 2 / 2 - (s - 1) / s / s = (s - 2) ^ 2 / (4 * s ^ 2) := by
    field_simp [hs.ne']
    ring
  linarith

-- Optimal size `s* = 2` maximizes parental fitness for any positive budget (`R = 10`, `R = 100`).
example (s : ℝ) (hs : 0 < s) :
    parentalFitness 10 offspringFit s ≤ parentalFitness 10 offspringFit 2 :=
  (isMaxOn_iff_div 10 (by norm_num) offspringFit 2 (by norm_num)).mpr offspringFit_div_le s hs

example (s : ℝ) (hs : 0 < s) :
    parentalFitness 100 offspringFit s ≤ parentalFitness 100 offspringFit 2 :=
  (isMaxOn_iff_div 100 (by norm_num) offspringFit 2 (by norm_num)).mpr offspringFit_div_le s hs

-- Tangency condition at `s* = 2`: `f'(2) = f(2) / 2 = 1 / 4`.
example : deriv offspringFit 2 = 1 / 4 := by
  have hmax : ∀ s : ℝ, 0 < s →
      parentalFitness 10 offspringFit s ≤ parentalFitness 10 offspringFit 2 :=
    (isMaxOn_iff_div 10 (by norm_num) offspringFit 2 (by norm_num)).mpr offspringFit_div_le
  have hdiff : DifferentiableAt ℝ offspringFit 2 := by
    have h := ((hasDerivAt_id' (2 : ℝ)).sub_const 1).div (hasDerivAt_id' 2) (by norm_num)
    exact h.differentiableAt
  have htan := deriv_eq_div_of_isMaxOn 10 (by norm_num) offspringFit 2 (by norm_num) hmax hdiff
  rw [htan]
  norm_num [offspringFit]
