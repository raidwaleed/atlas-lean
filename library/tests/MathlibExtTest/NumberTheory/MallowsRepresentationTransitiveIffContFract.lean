/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.NumberTheory.Real.GoldenRatio
import MathlibExt.NumberTheory.MallowsRepresentationTransitiveIffContFract

/-!
# The reciprocal golden ratio is not transitive

All of its partial denominators, starting at index zero, are one. The missing singleton
word $[2]$ therefore rules out transitivity of its Mallows representation.
-/

namespace MetaMathlibExt

open GenContFract Real
open scoped goldenRatio

example : ¬ ∀ w : List MallowsLetter, InfiniteWord.IsFactor w (mallowsRep φ⁻¹) := by
  have hi := goldenRatio_irrational.inv
  have hα : φ⁻¹ ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨inv_pos.mpr goldenRatio_pos, inv_lt_one_of_one_lt₀ one_lt_goldenRatio⟩
  have hf : Int.fract φ⁻¹ = φ⁻¹ := Int.fract_eq_self.mpr ⟨hα.1.le, hα.2⟩
  have hp : IntFractPair.of φ = ⟨1, φ⁻¹⟩ := by
    have hfl : ⌊φ⌋ = 1 := Int.floor_eq_iff.mpr ⟨by simpa using one_lt_goldenRatio.le,
      by norm_num; exact goldenRatio_lt_two⟩
    simp only [IntFractPair.of, Int.fract, hfl, Int.cast_one, inv_goldenRatio]
    congr 1
    linarith [goldenRatio_add_goldenConj]
  have stream (k : ℕ) : IntFractPair.stream φ⁻¹ (k + 1) = some ⟨1, φ⁻¹⟩ := by
    induction k with
    | zero =>
      rw [IntFractPair.stream_succ_of_some (IntFractPair.stream_zero _)
        (show Int.fract φ⁻¹ ≠ 0 from hf.trans_ne hi.ne_zero)]
      simpa only [show (IntFractPair.of φ⁻¹).fr = φ⁻¹ from hf, inv_inv] using congrArg some hp
    | succ k ih =>
      rw [IntFractPair.stream_succ_of_some ih hi.ne_zero]
      simpa only [inv_inv] using congrArg some hp
  have digits (k : ℕ) : (GenContFract.of φ⁻¹).partDens.get? k = some ((1 : ℕ) : ℝ) := by
    simpa using partDen_eq_s_b (get?_of_eq_some_of_succ_get?_intFractPair_stream (stream k))
  intro h
  obtain ⟨j, hj⟩ := (transitive_mallowsRep_iff_contFract _ hα hi (fun _ => 1) digits).mp h
    [2] (by simp)
  have hfirst := congrArg List.head? hj
  simp [InfiniteWord.factorList, List.ofFn_succ, InfiniteWord.factor] at hfirst

end MetaMathlibExt
