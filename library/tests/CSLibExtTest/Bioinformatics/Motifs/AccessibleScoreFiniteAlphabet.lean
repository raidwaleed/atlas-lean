/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Bioinformatics.Motifs.AccessibleScoreFiniteAlphabet

/-! # Tests for ACCESSIBLE SCORE over arbitrary finite alphabets -/

open Cslib.Bioinformatics.Motifs.PWM MetaMathlibExt.BitstringEncoding

/-- Three letters and signed entries: `-4 + 7 = 3`. -/
example : accessibleScoreDec (bitEncode (([[1, 2, -4], [0, 7, 5]] : List (List ℤ)), (3 : ℤ))) =
    true := by
  simp only [accessibleScoreDec, bitDecode_bitEncode, decide_eq_true_eq]
  exact ⟨3, by decide, ![2, 1], by decide⟩

/-- The target `1` lies between the smallest and largest scores `0` and `2` but is not a score. -/
example : accessibleScoreDec (bitEncode (([[0, 2]] : List (List ℤ)), (1 : ℤ))) = false := by
  simp only [accessibleScoreDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨k, hk, w, hw⟩
  obtain rfl : 2 = k := hk [0, 2] (by simp)
  revert w
  decide

/-- Columns of different lengths are no matrix. -/
example : accessibleScoreDec (bitEncode (([[1], [1, 0]] : List (List ℤ)), (2 : ℤ))) = false := by
  simp only [accessibleScoreDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨k, hk, -⟩
  exact absurd ((hk [1] (by simp)).trans (hk [1, 0] (by simp)).symm) (by decide)

/-- The empty matrix has the single score `0`; over the empty alphabet there is no word. -/
example : accessibleScoreDec (bitEncode (([] : List (List ℤ)), (0 : ℤ))) = true ∧
    accessibleScoreDec (bitEncode (([[]] : List (List ℤ)), (0 : ℤ))) = false := by
  simp only [accessibleScoreDec, bitDecode_bitEncode, decide_eq_true_eq, decide_eq_false_iff_not]
  refine ⟨⟨0, by simp, fun i => i.elim0, by simp [score]⟩, ?_⟩
  rintro ⟨k, hk, w, -⟩
  obtain rfl : 0 = k := hk [] (by simp)
  exact (w ⟨0, by simp⟩).elim0
