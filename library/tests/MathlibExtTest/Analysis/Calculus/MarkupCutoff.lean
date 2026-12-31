/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Calculus.MarkupCutoff
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.NormNum

open Set Filter MarkupCutoff
open scoped Topology

-- One radius works for the endpoint z = 3 and every higher productivity.
example : ∃ δ > (0 : ℝ), Ioo (-δ) δ ⊆ Ioo (-1) 1 ∧
    ∀ t ∈ Ioo (-δ) δ, ∀ z ≥ (3 : ℝ), 1 < z - Real.exp t ∧ 3 / 2 < z / Real.exp t := by
  obtain ⟨δ, hδ, hI, _, _, h⟩ := uniform_cutoff_margin (Ioo (-1) 1) Real.exp 3 isOpen_Ioo
    inferInstance (by norm_num) (fun t _ => Real.exp_pos t) Real.continuous_exp.continuousAt
    (by norm_num)
  refine ⟨δ, hδ, hI, fun t ht z hz => ?_⟩
  simpa only [Real.exp_zero, show ((3 : ℝ) - 1) / 2 = 1 by norm_num,
    show 1 + ((3 : ℝ) - 1) / (3 + 1) = 3 / 2 by norm_num] using (h t ht).2 z hz

-- Unit log growth of cost and cutoff with markup elasticity two gives log price slope −1.
example : HasDerivAt (fun t => Real.log (Real.exp t / 3 * (3 / Real.exp t) ^ 2)) (-1) 0 := by
  have h := hasDerivAt_log_price univ Real.exp Real.exp (fun x => x ^ 2) 3 isOpen_univ
    inferInstance (mem_univ _) (Real.exp_pos _) (Real.exp_pos _)
    Real.differentiableAt_exp Real.differentiableAt_exp (by norm_num)
    (fun _ hx => pow_pos (zero_lt_one.trans hx) 2) (differentiableAt_id.pow 2)
  have hd := h.2
  norm_num [deriv_pow_field] at hd
  exact hd
