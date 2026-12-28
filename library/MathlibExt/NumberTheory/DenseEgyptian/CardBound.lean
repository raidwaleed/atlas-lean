/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Rat.BigOperators
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# A lower bound on the largest Egyptian denominator

A set of `k` distinct positive denominators at most `m` with reciprocal sum one
satisfies `e k / (e - 1) ≤ m + 1`.
-/

namespace MathlibExt.NumberTheory.DenseEgyptian

open Finset

private lemma exp_step {x u : ℝ} (hx : 0 < x) (hu : x ≤ u) :
    x + 1 ≤ u * Real.exp (1 / x) := calc
  x + 1 = x * (1 / x + 1) := by field_simp; exact add_comm _ _
  _ ≤ x * Real.exp (1 / x) := mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) hx.le
  _ ≤ u * Real.exp (1 / x) := mul_le_mul_of_nonneg_right hu (Real.exp_pos _).le

private lemma interval_bound (m : ℕ) (s : Finset ℕ) (hs : s ⊆ Ioc 0 m) :
    (m : ℝ) + 1 ≤ (m + 1 - (s.card : ℝ)) * Real.exp (∑ n ∈ s, 1 / (n : ℝ)) := by
  induction m generalizing s with
  | zero =>
    have he : s = ∅ := by simpa using hs
    simp [he]
  | succ m ih =>
    have smaller {n : ℕ} (hn : n ∈ s) (hne : n ≠ m + 1) : n ∈ Ioc 0 m := by
      obtain ⟨hn₀, hnm⟩ := mem_Ioc.mp (hs hn)
      exact mem_Ioc.mpr ⟨hn₀, by omega⟩
    by_cases h : m + 1 ∈ s
    · let t := s.erase (m + 1)
      have ht : t ⊆ Ioc 0 m := fun _ hn ↦ smaller (mem_erase.mp hn).2 (mem_erase.mp hn).1
      have hc : s.card = t.card + 1 := (card_erase_add_one h).symm
      have hsum := (sum_erase_add s (fun n : ℕ ↦ 1 / (n : ℝ)) h).symm
      rw [hsum, hc, Nat.cast_add_one, Nat.cast_succ, Real.exp_add]
      have H := exp_step (by positivity : 0 < (m : ℝ) + 1) (ih t ht)
      dsimp only [t] at H ⊢
      convert H using 1
      ring
    · have ht : s ⊆ Ioc 0 m := fun _ hn ↦ smaller hn (fun he ↦ h (he ▸ hn))
      have hpos : 1 ≤ Real.exp (∑ n ∈ s, 1 / (n : ℝ)) := Real.one_le_exp (by positivity)
      rw [Nat.cast_succ]
      linarith only [ih s ht, hpos]

/-- For distinct positive denominators at most `m` with rational reciprocal sum one,
`m + 1` is at least `e / (e - 1)` times the number of denominators. -/
public theorem card_scaled_le_max_add_one {m : ℕ} (s : Finset ℕ) (h₀ : 0 ∉ s)
    (hm : ∀ n ∈ s, n ≤ m) (hs : ∑ n ∈ s, (1 : ℚ) / n = 1) :
    Real.exp 1 / (Real.exp 1 - 1) * s.card ≤ (m : ℝ) + 1 := by
  have hsub : s ⊆ Ioc 0 m := fun n hn ↦ mem_Ioc.mpr
    ⟨Nat.pos_of_ne_zero (fun he ↦ h₀ (he ▸ hn)), hm n hn⟩
  have H := interval_bound m s hsub
  have hsum : ∑ n ∈ s, (1 : ℝ) / n = 1 := by
    simpa only [Rat.cast_sum, Rat.cast_div, Rat.cast_natCast, Rat.cast_one] using
      congrArg (fun q : ℚ ↦ (q : ℝ)) hs
  rw [hsum] at H
  have he : 0 < Real.exp 1 - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr zero_lt_one)
  rw [div_mul_eq_mul_div, div_le_iff₀ he]
  linarith only [H]

end MathlibExt.NumberTheory.DenseEgyptian
