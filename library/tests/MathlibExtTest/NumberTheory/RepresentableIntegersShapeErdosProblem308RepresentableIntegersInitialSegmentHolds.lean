/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.RepresentableIntegersShapeErdosProblem308RepresentableIntegersInitialSegmentHolds
import Mathlib.Tactic.NormNum

/-! # Tests for the initial segment of representable integers -/

open Filter MathlibExt.NumberTheory.RepresentableIntegersShapeErdosProblem308Wanted

example : ∀ᶠ N : ℕ in atTop, ∃ m ≥ 2, m ∈ representableIntegers N ∧
    m + 1 ∉ representableIntegers N ∧ 0 ∉ representableIntegers N := by
  have h := representableIntegersInitialSegment_holds
  change ∀ᶠ N : ℕ in atTop, ∃ m, representableIntegers N = Set.Icc 1 m at h
  filter_upwards [h, eventually_ge_atTop (6 : ℕ)] with N hN h₆
  obtain ⟨m, hm⟩ := hN
  have ht : 2 ∈ representableIntegers N := by
    refine ⟨by decide, {1, 2, 3, 6}, ?_, ?_⟩
    · exact (show ({1, 2, 3, 6} : Finset ℕ) ⊆ Finset.Icc 1 6 by decide).trans
        (Finset.Icc_subset_Icc_right h₆)
    · norm_num [Finset.sum_insert]
  rw [hm] at ht ⊢
  exact ⟨m, ht.2, ⟨ht.1.trans ht.2, le_rfl⟩, by simp, by simp⟩

example : ∀ᶠ N : ℕ in atTop, ∀ j k : ℕ, 0 < j → j < k →
    k ∈ representableIntegers N → j ∈ representableIntegers N := by
  have h := representableIntegersInitialSegment_holds
  change ∀ᶠ N : ℕ in atTop, ∃ m, representableIntegers N = Set.Icc 1 m at h
  filter_upwards [h] with N hN
  obtain ⟨m, hm⟩ := hN
  rw [hm]
  exact fun j k hj hjk hk => ⟨hj, hjk.le.trans hk.2⟩
