/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.InnerProductSpace.GramDefect
import Mathlib.Tactic.NormNum

/-! # Real and complex Gram estimates, including the empty and sharp cases -/

namespace MathlibExtTest.GramDefect

open Finset MathlibExt
open scoped InnerProductSpace

private theorem real_case {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (n : ℕ) (v : Fin n → H) (a : Fin n → ℝ) (hv : ∀ j, ‖v j‖ = 1) :
    |‖∑ j, a j • v j‖ ^ 2 - ∑ j, |a j| ^ 2| ≤
      ‖a‖ ^ 2 * ∑ i, ∑ j ∈ univ.erase i, |⟪v i, v j⟫_ℝ| := by
  simpa only [Real.norm_eq_abs] using gram_defect_off_diagonal n v a hv

private theorem complex_case {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (n : ℕ) (v : Fin n → H) (a : Fin n → ℂ) (hv : ∀ j, ‖v j‖ = 1) :
    |‖∑ j, a j • v j‖ ^ 2 - ∑ j, ‖a j‖ ^ 2| ≤
      ‖a‖ ^ 2 * ∑ i, ∑ j ∈ univ.erase i, ‖⟪v i, v j⟫_ℂ‖ :=
  gram_defect_off_diagonal n v a hv

example {𝕜 : Type*} [RCLike 𝕜] (n : ℕ) (a : Fin (n + 1) → 𝕜) :
    IsGreatest (Set.range fun i => ‖a i‖) ‖a‖ := IsGreatest.pi_norm a

example (a v : Fin 0 → ℂ) : ‖a‖ = 0 ∧ |‖∑ j, a j • v j‖ ^ 2 - ∑ j, ‖a j‖ ^ 2| ≤ 0 := by
  have ha : a = 0 := Subsingleton.elim _ _
  refine ⟨by rw [ha, norm_zero], (complex_case 0 v a (fun i => Fin.elim0 i)).trans_eq ?_⟩
  simp

-- Two identical unit vectors attain the bound: each ordered off-diagonal term contributes one.
example : (|‖∑ _ : Fin 2, (1 : ℝ) • (1 : ℝ)‖ ^ 2 - ∑ _ : Fin 2, |(1 : ℝ)| ^ 2| : ℝ) =
    ‖fun _ : Fin 2 => (1 : ℝ)‖ ^ 2 *
      ∑ i : Fin 2, ∑ _j ∈ univ.erase i, |⟪(1 : ℝ), (1 : ℝ)⟫_ℝ| := by
  norm_num [Fin.sum_univ_two, pi_norm_const, Real.inner_apply]

end MathlibExtTest.GramDefect
