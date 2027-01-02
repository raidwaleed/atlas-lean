/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Topology.Algebra.Support
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Mathlib.Tactic.Linarith

/-!
# A smooth cutoff for periodization

The difference of two shifted smooth transitions gives a cutoff supported in `[0, 2L]`.
At any point at most two adjacent translates contribute.
-/

open Set Real
open scoped ContDiff

namespace MathlibExt

/-- **A smooth cutoff whose translates sum to one.** For each real `L > 0` there is a
nonnegative smooth function `χ` on the real line with compact support such that the sum of
`χ (x - k * L)` over all integers `k` is `1` at every real `x`. On each bounded interval only
finitely many indices have a nonzero term anywhere in the interval. -/
public theorem exists_smooth_cutoff_sum_translates (L : ℝ) (hL : 0 < L) :
    ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ (∀ x, 0 ≤ χ x) ∧
      (∀ x : ℝ, HasSum (fun k : ℤ => χ (x - k * L)) 1) ∧
      ∀ a b : ℝ, {k : ℤ | ∃ x ∈ Icc a b, χ (x - k * L) ≠ 0}.Finite := by
  let χ (x : ℝ) := smoothTransition (x / L) - smoothTransition (x / L - 1)
  have hs (x : ℝ) (hx : χ x ≠ 0) : 0 < x / L ∧ x / L < 2 := by
    constructor <;> by_contra! h
    · exact hx (by simp [χ, smoothTransition.zero_of_nonpos h,
        smoothTransition.zero_of_nonpos (show x / L - 1 ≤ 0 by linarith)])
    · exact hx (by simp [χ, smoothTransition.one_of_one_le (show 1 ≤ x / L by linarith),
        smoothTransition.one_of_one_le (show 1 ≤ x / L - 1 by linarith)])
  have shift (x k : ℝ) : (x - k * L) / L = x / L - k := by
    rw [sub_div, mul_div_cancel_right₀ _ hL.ne']
  have active {a b x : ℝ} {k : ℤ} (hx : x ∈ Icc a b) (hk : χ (x - k * L) ≠ 0) :
      k ∈ Icc (⌊a / L⌋ - 1) ⌊b / L⌋ := by
    have h := hs _ hk
    rw [shift] at h
    have hlo : ⌊a / L⌋ < k + 2 := by
      rw [Int.floor_lt]
      push_cast
      linarith [div_le_div_of_nonneg_right hx.1 hL.le, h.2]
    exact ⟨by omega, Int.le_floor.mpr (by linarith [div_le_div_of_nonneg_right hx.2 hL.le, h.1])⟩
  refine ⟨χ, by unfold χ; fun_prop, ?_, ?_, ?_, ?_⟩
  · apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := 0) (b := 2 * L))
    intro x hx
    have h := hs x hx
    exact ⟨((div_pos_iff_of_pos_right hL).mp h.1).le, ((div_lt_iff₀ hL).mp h.2).le⟩
  · intro x
    apply sub_nonneg.mpr
    rcases le_total (x / L) 1 with h | h
    · rw [smoothTransition.zero_of_nonpos (sub_nonpos.mpr h)]
      exact smoothTransition.nonneg _
    · rw [smoothTransition.one_of_one_le h]
      exact smoothTransition.le_one _
  · intro x
    let n := ⌊x / L⌋
    have hz (k : ℤ) (hk : k ∉ ({n, n - 1} : Finset ℤ)) : χ (x - k * L) = 0 := by
      by_contra h
      have hmem : n - 1 ≤ k ∧ k ≤ n := active (left_mem_Icc.mpr le_rfl) h
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      omega
    have hsum : ∑ k ∈ ({n, n - 1} : Finset ℤ), χ (x - k * L) = 1 := by
      have h₀ : (n : ℝ) ≤ x / L := Int.floor_le _
      have h₁ : x / L < (n : ℝ) + 1 := Int.lt_floor_add_one _
      rw [Finset.sum_pair (show n ≠ n - 1 by omega)]
      simp only [χ, shift, Int.cast_sub, Int.cast_one]
      rw [smoothTransition.zero_of_nonpos (show x / L - n - 1 ≤ 0 by linarith),
        smoothTransition.one_of_one_le (show 1 ≤ x / L - (n - 1 : ℝ) by linarith),
        show x / L - (n - 1 : ℝ) - 1 = x / L - n by linarith]
      simp
    rw [← hsum]
    exact hasSum_sum_of_ne_finset_zero hz
  · intro a b
    refine (finite_Icc (⌊a / L⌋ - 1) ⌊b / L⌋).subset ?_
    rintro k ⟨x, hx, hk⟩
    exact active hx hk

end MathlibExt
