/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.DenseEgyptian.LcmTelescope
public import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Descending deletion of large prime-power layers

Corrections chosen at different lcm thresholds cannot reuse a denominator. The
local existence hypothesis is kept explicit; the induction does not assert it.
-/

namespace MathlibExt.NumberTheory.DenseEgyptian

open Finset

/-- Suppose `∀ q, 0 ≤ B q`. For each prime power `t < q ≤ Q`, assume any rational of exact lcm
layer `q` can be lowered by subtracting reciprocals of at most `B q` elements of `A` at that layer.
For any `r` with denominator dividing the lcm through `Q`, adding the reciprocals of some
`V ⊆ A` gives a denominator dividing the lcm through `t`. The cardinality of `V` is at most
`∑ q ∈ Ioc t Q, B q`, and every member of `V` divides the lcm through `Q`. -/
public theorem exists_large_layer_deletion (A : Finset ℕ) (t Q : ℕ) (B : ℕ → ℝ)
    (hB : ∀ q, 0 ≤ B q)
    (peel : ∀ j : ℕ, t < j + 1 → j + 1 ≤ Q → IsPrimePow (j + 1) → ∀ w : ℚ,
      w.den ∣ (j + 1).lcmUpto → ¬w.den ∣ j.lcmUpto → ∃ U ⊆ A,
        (U.card : ℝ) ≤ B (j + 1) ∧ (∀ n ∈ U, n ∣ (j + 1).lcmUpto ∧ ¬n ∣ j.lcmUpto) ∧
        (w - ∑ n ∈ U, (1 : ℚ) / n).den ∣ j.lcmUpto)
    (r : ℚ) (hr : r.den ∣ Q.lcmUpto) : ∃ V ⊆ A, (V.card : ℝ) ≤ ∑ q ∈ Ioc t Q, B q ∧
      (∀ n ∈ V, n ∣ Q.lcmUpto) ∧ (r + ∑ n ∈ V, (1 : ℚ) / n).den ∣ t.lcmUpto := by
  induction Q generalizing r with
  | zero =>
    refine ⟨∅, empty_subset _, by simp, by simp, ?_⟩
    simpa using hr.trans (Nat.lcmUpto_dvd_lcmUpto (Nat.zero_le t))
  | succ j ih =>
    by_cases hj : j + 1 ≤ t
    · refine ⟨∅, empty_subset _, by simp [Ioc_eq_empty_of_le hj], by simp, ?_⟩
      simpa using hr.trans (Nat.lcmUpto_dvd_lcmUpto hj)
    have hprev : ∀ s : ℚ, s.den ∣ j.lcmUpto → ∃ V ⊆ A, (V.card : ℝ) ≤ ∑ q ∈ Ioc t j, B q ∧
        (∀ n ∈ V, n ∣ j.lcmUpto) ∧ (s + ∑ n ∈ V, (1 : ℚ) / n).den ∣ t.lcmUpto :=
      ih (fun i hi hle ↦ peel i hi (hle.trans (Nat.le_succ j)))
    obtain ⟨U, hUA, hcU, hlev, hu⟩ : ∃ U ⊆ A, (U.card : ℝ) ≤ B (j + 1) ∧
        (∀ n ∈ U, n ∣ (j + 1).lcmUpto ∧ ¬n ∣ j.lcmUpto) ∧
        (r + ∑ n ∈ U, (1 : ℚ) / n).den ∣ j.lcmUpto := by
      by_cases hden : r.den ∣ j.lcmUpto
      · exact ⟨∅, empty_subset _, by simpa using hB _, by simp, by simpa using hden⟩
      have hq : IsPrimePow (j + 1) := by
        by_contra h
        exact hden (by simpa [lcmUpto_succ_ratio j, h] using hr)
      obtain ⟨U, hUA, hcU, hlev, hu⟩ := peel j (by omega) le_rfl hq (-r) (by simpa using hr)
        (by simpa using hden)
      have hid : -r - (∑ n ∈ U, (1 : ℚ) / n) = -(r + ∑ n ∈ U, (1 : ℚ) / n) := by ring
      rw [hid, Rat.neg_den] at hu
      exact ⟨U, hUA, hcU, hlev, hu⟩
    obtain ⟨V, hVA, hcV, hvq, hv⟩ := hprev _ hu
    have hdis : Disjoint U V := disjoint_left.mpr fun n h₁ h₂ ↦ (hlev n h₁).2 (hvq n h₂)
    refine ⟨U ∪ V, union_subset hUA hVA, ?_, ?_, ?_⟩
    · rw [card_union_of_disjoint hdis, Nat.cast_add, sum_Ioc_succ_top (by omega)]
      linarith
    · intro n hn
      exact (mem_union.mp hn).elim (fun h ↦ (hlev n h).1)
        (fun h ↦ (hvq n h).trans (Nat.lcmUpto_dvd_lcmUpto (Nat.le_succ j)))
    · rwa [sum_union hdis, ← add_assoc]

end MathlibExt.NumberTheory.DenseEgyptian
