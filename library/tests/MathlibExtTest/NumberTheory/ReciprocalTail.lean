/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ReciprocalTail
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith

/-! # Tests for reciprocal tails -/

open MathlibExt

open Classical in
/-- For `{2, 3}` at `x = 2`, the count contributes `1/2` and the strict tail contributes `1/3`. -/
example : (1 : ℝ) / 2 + 1 / 3 ≤ 8 / Real.log 2 := by
  generalize hS : ({2, 3} : Set ℕ) = S
  have hc (t : ℝ) (ht : 3 / 2 ≤ t) :
      (((Finset.range (⌊t⌋₊ + 1)).filter (fun n ↦ n ∈ S)).card : ℝ) ≤ 8 * t / Real.log t ^ 2 := by
    have h1 : 1 < t := by linarith
    have h0 := zero_lt_one.trans h1
    have hlog := Real.log_pos h1
    have h := Real.log_le_rpow_div h0.le (by norm_num : (0 : ℝ) < 1 / 2)
    rw [← Real.sqrt_eq_rpow] at h
    have hc' : (Finset.range (⌊t⌋₊ + 1)).filter (fun n ↦ n ∈ S) ⊆ {2, 3} := by
      intro n hn
      simpa [← hS] using (Finset.mem_filter.mp hn).2
    refine (Nat.cast_le.mpr ((Finset.card_le_card hc').trans Finset.card_le_two)).trans ?_
    rw [le_div_iff₀ (by positivity)]
    push_cast
    nlinarith [Real.sq_sqrt h0.le, Real.sqrt_nonneg t]
  have h := (reciprocal_tail_counting_log S 2 8 (3 / 2) (by simp [← hS]) (by decide)
    (by norm_num) (by norm_num) hc).2 2 (by norm_num)
  have hp : (Finset.range (⌊(2 : ℝ)⌋₊ + 1)).filter (fun n ↦ n ∈ S) = {2} := by
    ext n
    norm_num [← hS]
    omega
  have ht (n : ℕ) : n ∈ S ∧ 2 < (n : ℝ) ↔ n = 3 := by
    simp only [← hS, Set.mem_insert_iff, Set.mem_singleton_iff]
    norm_cast
    omega
  simp only [hp, ht, tsum_ite_eq] at h
  norm_num [one_div] at h ⊢
  exact h

open Classical in
/-- At the nonintegral threshold `3/2`, a set containing `1` contributes `2/3` before
the tail. For `k = 3` the denominator includes the factor `2`. -/
example (S : Set ℕ) (h0 : 0 ∉ S) (h1 : 1 ∈ S) (C : ℝ) (hC : 0 < C)
    (hc : ∀ t : ℝ, 3 / 2 ≤ t →
      (((Finset.range (⌊t⌋₊ + 1)).filter (fun n ↦ n ∈ S)).card : ℝ) ≤ C * t / Real.log t ^ 3) :
    Summable (fun n : ℕ ↦ if n ∈ S then (n : ℝ)⁻¹ else 0) ∧
      2 / 3 + (∑' n : ℕ, if n ∈ S ∧ 3 / 2 < (n : ℝ) then (n : ℝ)⁻¹ else 0) ≤
        C / (2 * Real.log (3 / 2) ^ 2) := by
  obtain ⟨hs, h⟩ := reciprocal_tail_counting_log S 3 C (3 / 2) h0 (by decide) hC (by norm_num) hc
  refine ⟨hs, ?_⟩
  have hp : (Finset.range (⌊(3 / 2 : ℝ)⌋₊ + 1)).filter (fun n ↦ n ∈ S) = {1} := by
    have hf : ⌊(3 / 2 : ℝ)⌋₊ = 1 := (Nat.floor_eq_iff (by norm_num)).mpr (by norm_num)
    rw [hf, show Finset.range (1 + 1) = {0, 1} by decide]
    simp [Finset.filter_insert, Finset.filter_singleton, h0, h1]
  specialize h (3 / 2) le_rfl
  simp only [hp, Finset.card_singleton, Nat.cast_one] at h
  norm_num at h ⊢
  exact h
