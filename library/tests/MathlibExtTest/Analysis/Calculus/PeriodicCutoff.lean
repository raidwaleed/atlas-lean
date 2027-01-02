/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Calculus.PeriodicCutoff

/-! # A finite smooth sum representing the periodization on an interval -/

open MathlibExt Set
open scoped ContDiff

/-- The same finite set of translates works throughout a closed interval, endpoints included.
Their sum is smooth on the entire line and equals one on the interval. -/
example (L : ℝ) (hL : 0 < L) (a b : ℝ) :
    ∃ (χ : ℝ → ℝ) (s : Finset ℤ), ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
      ContDiff ℝ ∞ (fun x : ℝ => ∑ k ∈ s, χ (x - k * L)) ∧
      ∀ x ∈ Icc a b, ∑ k ∈ s, χ (x - k * L) = 1 := by
  obtain ⟨χ, hχ, hs, _, hsum, hfin⟩ := exists_smooth_cutoff_sum_translates L hL
  refine ⟨χ, (hfin a b).toFinset, hχ, hs, ?_, ?_⟩
  · exact ContDiff.sum fun k _ => hχ.comp (contDiff_id.sub contDiff_const)
  · intro x hx
    have hz (k : ℤ) (hk : k ∉ (hfin a b).toFinset) : χ (x - k * L) = 0 := by
      by_contra h
      exact hk ((hfin a b).mem_toFinset.mpr ⟨x, hx, h⟩)
    exact ((hsum x).unique (hasSum_sum_of_ne_finset_zero hz)).symm

/-- For period one the translated supports form a locally finite family, even at integers. -/
example : ∃ χ : ℝ → ℝ, LocallyFinite (fun k : ℤ => Function.support fun x : ℝ => χ (x - k)) ∧
    ∀ x : ℝ, HasSum (fun k : ℤ => χ (x - k)) 1 := by
  obtain ⟨χ, _, _, _, hsum, hfin⟩ := exists_smooth_cutoff_sum_translates 1 one_pos
  refine ⟨χ, fun x => ?_, by simpa using hsum⟩
  refine ⟨Icc (x - 1) (x + 1), Icc_mem_nhds (sub_one_lt x) (lt_add_one x), ?_⟩
  refine (hfin (x - 1) (x + 1)).subset ?_
  rintro k ⟨y, hy, hy'⟩
  exact ⟨y, hy', by simpa only [mul_one] using (Function.mem_support.mp hy)⟩
