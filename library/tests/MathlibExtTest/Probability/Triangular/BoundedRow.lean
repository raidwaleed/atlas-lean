/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Triangular.BoundedRow
import MathlibExtTest.Probability.DeMoivreLaplace
import Mathlib.Tactic.NormNum

/-! # Tests for bounded triangular arrays -/

open Filter MeasureTheory ProbabilityTheory MathlibExtTest.Probability.DeMoivreLaplace
open scoped Topology

-- Each row uses the same sequence of coin flips, keeping only the even coordinates.
-- The first entry is shared by all positive rows, and the second entry is constant.
example :
    let S := fun (n : ℕ) (ω : ℕ → Bool) =>
      ∑ i : Fin n, if Even i.val then fairCoinSeq i ω - 1 / 2 else 0
    (∫ ω, S 5 ω ^ 4 ∂fairCoinSpace) ≤ 75 / 16 ∧
      ∀ᵐ ω ∂fairCoinSpace, Tendsto (fun n => S n ω / n) atTop (𝓝 0) := by
  intro S
  let Y := fun (n : ℕ) (i : Fin n) (ω : ℕ → Bool) =>
    if Even i.val then fairCoinSeq i ω - 1 / 2 else 0
  have h (n : ℕ) : iIndepFun (Y n) fairCoinSpace ∧ ∀ i, Measurable (Y n i) ∧
      (∫ ω, Y n i ω ∂fairCoinSpace) = 0 ∧ ∀ᵐ ω ∂fairCoinSpace, |Y n i ω| ≤ 1 / 2 := by
    constructor
    · exact (iIndepFun_fairCoinSeq.precomp (Fin.val_injective (n := n))).comp
        (fun i x => if Even i.val then x - 1 / 2 else 0) (fun i => by
          by_cases hi : Even i.val <;> simp only [hi, ite_true, ite_false] <;> fun_prop)
    intro i
    by_cases hi : Even i.val
    · simp only [Y, ite_eq_left hi]
      have hm : Measurable (fairCoinSeq i) := measurable_coin.comp (measurable_pi_apply _)
      have hint := integrable_of_ae_eq_zero_or_one hm.aemeasurable (fairCoinSeq_mem_zero_one i)
      refine ⟨hm.sub_const _, ?_, ?_⟩
      · rw [integral_sub hint (integrable_const _), integral_fairCoinSeq]
        simp
      · filter_upwards [fairCoinSeq_mem_zero_one i] with ω hω
        rcases hω with hω | hω <;> norm_num [hω]
    · simp [Y, hi]
  obtain ⟨h₄, ht⟩ := MathlibExt.bounded_row_fourth_moment_strong_law fairCoinSpace
    (1 / 2) Y (by norm_num) (fun n _ => h n)
  refine ⟨?_, ht⟩
  convert h₄ 5 (by decide) using 1
  norm_num
