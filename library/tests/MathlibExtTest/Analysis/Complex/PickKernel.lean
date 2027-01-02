/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Complex.PickKernel
import Mathlib.Tactic.NormNum

/-! # Pick matrices for a single atom -/

open MathlibExt MeasureTheory Complex
open scoped ComplexConjugate ENNReal

-- The atom at 1 has a nonzero regularizer, which cancels in the divided difference.
example (a b : ℝ) (hb : 0 ≤ b) :
    let F := fun z : ℂ ↦ (a : ℂ) + b * z + ((1 - z)⁻¹ - 1 / 2)
    (F I - conj (F I)) / (I - conj I) = b + (2 : ℂ)⁻¹ := by
  have h := (pick_kernel_integral a b (Measure.dirac 1) hb
    (integrable_dirac (by simp))).1 I I (by simp) (by simp)
  have he : ((1 : ℂ) - I) * (1 - conj I) = 2 := by
    rw [conj_I, sub_neg_eq_add, mul_comm, ← sq_sub_sq, I_sq]
    norm_num
  simpa only [integral_dirac, ofReal_one, one_pow, one_add_one_eq_two, he] using h.2.2

-- There are three distinct nodes, but only one support point. Only the positive slope
-- supplies a second direction, and its magnitude is not part of the rank.
example :
    let z := fun i : Fin 3 ↦ (i.val : ℂ) + I
    let F := fun (b : ℝ) (w : ℂ) ↦ b * w + ((1 - w)⁻¹ - 1 / 2)
    let A := fun b ↦ Matrix.of fun i j ↦ (F b (z i) - conj (F b (z j))) / (z i - conj (z j))
    (A 0).rank = 1 ∧ (A 5).rank = 2 := by
  intro z F A
  have hz (i : Fin 3) : 0 < (z i).im := by simp [z]
  have hinj : Function.Injective z := by
    intro i j h
    exact Fin.ext (by simpa [z] using congrArg Complex.re h)
  have hs : (Measure.dirac (1 : ℝ)).support = {1} := by
    apply Set.Subset.antisymm
    · apply Measure.support_subset_of_isClosed isClosed_singleton
      simp [ae_dirac_eq]
    · rw [Set.singleton_subset_iff, Measure.mem_support_iff_forall]
      intro U hU
      rw [Measure.dirac_apply_of_mem (mem_of_mem_nhds hU)]
      exact zero_lt_one
  have hr (b : ℝ) (hb : 0 ≤ b) :
      ((A b).rank : ℕ∞) = min (↑(3 : ℕ) : ℕ∞) (1 + if 0 < b then 1 else 0) := by
    have h := pick_rank_from_support 0 b (Measure.dirac 1) hb
      (integrable_dirac (by simp)) 3 z (by decide) hz hinj
    simpa only [hs, Set.encard_singleton, A, F, ofReal_zero, zero_add, integral_dirac,
      ofReal_one, one_pow, one_add_one_eq_two] using h.2.1
  constructor
  · simpa using hr 0 le_rfl
  · have h := hr 5 (by norm_num)
    norm_num at h
    exact_mod_cast h
