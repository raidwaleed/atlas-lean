/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Calculus.QuinticCutoff
import Mathlib.Tactic.NormNum

open MathlibExt Polynomial Set

-- On [0, 5] with width one, check both ends of the plateau and the two outer joins.
example (p : ℂ[X]) :
    let H := fun t : ℝ => if t ≤ 0 then 0 else
      if t < 1 then 10 * t ^ 3 - 15 * t ^ 4 + 6 * t ^ 5 else 1
    let χ : ℝ → ℝ := fun x => H (x - 1) * H (5 - x - 1)
    χ 1 = 0 ∧ χ 2 = 1 ∧ χ 3 = 1 ∧ χ 4 = 0 ∧
      ContDiffOn ℝ 2 (fun x : ℝ => (χ x : ℂ) * p.eval (x : ℂ)) (Icc 0 5) := by
  intro H χ
  obtain ⟨_, hzero, hone, hsmooth⟩ :=
    endpoint_quintic_cutoff 0 5 1 (by norm_num) (by norm_num) (by norm_num)
  simp only [sub_zero, div_one] at hzero hone hsmooth
  exact ⟨hzero 1 (by norm_num), hone 2 (by norm_num), hone 3 (by norm_num),
    hzero 4 (by norm_num), hsmooth p⟩
