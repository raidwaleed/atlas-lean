/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max

/-!
# Least number of signed interval indicators

Each signed interval contributes two unit jumps. Conversely, choose a plateau of maximal
absolute height. Moving its entries one step toward zero reduces the variation by exactly two.
-/

open Finset

namespace MathlibExt

private def pulse (s t : ℕ) (e : ℤ) (i : ℕ) : ℤ := if s ≤ i ∧ i ≤ t then e else 0

private def variation (n : ℕ) (w : ℕ → ℤ) : ℕ :=
  ∑ i ∈ range (n + 1), (w (i + 1) - w i).natAbs

private def Represents (n : ℕ) (w : ℕ → ℤ) (k : ℕ) : Prop :=
  ∃ s t : Fin k → ℕ, ∃ ε : Fin k → ℤ,
    (∀ j, 1 ≤ s j ∧ s j ≤ t j ∧ t j ≤ n ∧ (ε j = 1 ∨ ε j = -1)) ∧
    ∀ i ∈ Icc 1 n, w i = ∑ j, pulse (s j) (t j) (ε j) i

private theorem pulse_jump {s t : ℕ} (hs : 1 ≤ s) (hst : s ≤ t) (e : ℤ) (i : ℕ) :
    pulse s t e (i + 1) - pulse s t e i =
      if i = s - 1 then e else if i = t then -e else 0 := by
  unfold pulse
  split_ifs <;> omega

private theorem variation_pulse {n s t : ℕ} {e : ℤ} (hs : 1 ≤ s) (hst : s ≤ t)
    (ht : t ≤ n) (he : e = 1 ∨ e = -1) : variation n (pulse s t e) = 2 := by
  have h (i : ℕ) : (pulse s t e (i + 1) - pulse s t e i).natAbs =
      (if i = s - 1 then 1 else 0) + (if i = t then 1 else 0) := by
    rw [pulse_jump hs hst]
    split_ifs <;> omega
  unfold variation
  simp_rw [h]
  rw [sum_add_distrib, sum_ite_eq_of_mem' _ _ _ (mem_range.mpr (by omega)),
    sum_ite_eq_of_mem' _ _ _ (mem_range.mpr (by omega))]

private theorem variation_le_twice {n k : ℕ} {w : ℕ → ℤ} (h₀ : w 0 = 0)
    (h₁ : w (n + 1) = 0) (h : Represents n w k) : variation n w ≤ 2 * k := by
  obtain ⟨s, t, ε, hst, hw⟩ := h
  let c (j : Fin k) := pulse (s j) (t j) (ε j)
  have padded (i : ℕ) (hi : i ≤ n + 1) : w i = ∑ j, c j i := by
    by_cases h : i ∈ Icc 1 n
    · exact hw i h
    rw [mem_Icc] at h
    have hz : w i = 0 := by
      rcases (by omega : i = 0 ∨ i = n + 1) with rfl | rfl <;> assumption
    rw [hz]
    exact (sum_eq_zero fun j _ => by
      obtain ⟨hs, _, ht, _⟩ := hst j
      simp only [c, pulse, ite_eq_right (by omega : ¬(s j ≤ i ∧ i ≤ t j))]).symm
  calc
    variation n w ≤ ∑ i ∈ range (n + 1), ∑ j, (c j (i + 1) - c j i).natAbs := by
      refine sum_le_sum fun i hi => ?_
      rw [mem_range] at hi
      rw [padded (i + 1) (by omega), padded i (by omega), ← sum_sub_distrib]
      exact Int.natAbs_sum_le _ _
    _ = ∑ _j : Fin k, 2 := by
      rw [sum_comm]
      refine sum_congr rfl fun j _ => ?_
      obtain ⟨hs, hle, ht, he⟩ := hst j
      exact variation_pulse hs hle ht he
    _ = 2 * k := by simp [Nat.mul_comm]

private theorem remove_plateau {n : ℕ} {w : ℕ → ℤ} (h₀ : w 0 = 0) (h₁ : w (n + 1) = 0)
    (hnz : ¬ ∀ i ∈ Icc 1 n, w i = 0) :
    ∃ (s t : ℕ) (e : ℤ), 1 ≤ s ∧ s ≤ t ∧ t ≤ n ∧ (e = 1 ∨ e = -1) ∧
      variation n w = variation n (w - pulse s t e) + 2 := by
  push Not at hnz
  obtain ⟨j, hj, hj₀⟩ := hnz
  rw [mem_Icc] at hj
  obtain ⟨p, hp, hmax⟩ := exists_max_image (range (n + 2)) (fun i => (w i).natAbs)
    ⟨j, mem_range.mpr (by omega)⟩
  rw [mem_range] at hp
  have hp₀ : w p ≠ 0 := by
    have := hmax j (mem_range.mpr (by omega))
    omega
  have hp' : 0 < p ∧ p ≤ n := by
    have : p ≠ 0 := fun h => hp₀ (h ▸ h₀)
    have : p ≠ n + 1 := fun h => hp₀ (h ▸ h₁)
    omega
  -- The nearest positions on either side with a different value bound the plateau.
  let L := (range p).filter fun i => w i ≠ w p
  let U := (Icc (p + 1) (n + 1)).filter fun i => w i ≠ w p
  have hL : L.Nonempty := ⟨0, mem_filter.mpr ⟨mem_range.mpr hp'.1, by omega⟩⟩
  have hU : U.Nonempty := ⟨n + 1, mem_filter.mpr ⟨mem_Icc.mpr (by omega), by omega⟩⟩
  let a := L.max' hL
  let b := U.min' hU
  have ha : a < p ∧ w a ≠ w p := by
    simpa only [L, mem_filter, mem_range] using L.max'_mem hL
  have hb : (p + 1 ≤ b ∧ b ≤ n + 1) ∧ w b ≠ w p := by
    simpa only [U, mem_filter, mem_Icc] using U.min'_mem hU
  have flat (i : ℕ) (hai : a < i) (hib : i < b) : w i = w p := by
    by_contra h
    rcases lt_trichotomy i p with hi | rfl | hi
    · exact hai.not_ge (L.le_max' i (mem_filter.mpr ⟨mem_range.mpr hi, h⟩))
    · exact h rfl
    · exact hib.not_ge (U.min'_le i (mem_filter.mpr ⟨mem_Icc.mpr (by omega), h⟩))
  let e : ℤ := if 0 < w p then 1 else -1
  have he : e = 1 ∨ e = -1 := by unfold e; split <;> simp
  have hab : a + 1 ≤ b - 1 := by omega
  refine ⟨a + 1, b - 1, e, by omega, hab, by omega, he, ?_⟩
  -- Only the two edges at the ends of the plateau lose a unit of variation.
  rw [← variation_pulse (by omega : 1 ≤ a + 1) hab (by omega : b - 1 ≤ n) he]
  unfold variation
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [Pi.sub_apply, sub_sub_sub_comm (w (i + 1)) (pulse _ _ _ (i + 1)),
    pulse_jump (by omega : 1 ≤ a + 1) hab, Nat.add_sub_cancel]
  split
  · subst i
    rw [flat (a + 1) (by omega) (by omega)]
    have := hmax a (mem_range.mpr (by omega))
    unfold e
    split <;> omega
  · split
    · subst i
      rw [Nat.sub_add_cancel (by omega : 1 ≤ b), flat (b - 1) (by omega) (by omega)]
      have := hmax b (mem_range.mpr (by omega))
      unfold e
      split <;> omega
    · simp

private theorem represents_empty {n : ℕ} {w : ℕ → ℤ} (hz : ∀ i ∈ Icc 1 n, w i = 0) :
    Represents n w 0 := by
  refine ⟨Fin.elim0, Fin.elim0, Fin.elim0, fun j => j.elim0, fun i hi => ?_⟩
  simp [hz i hi]

private theorem attain_variation (n : ℕ) (w : ℕ → ℤ) (h₀ : w 0 = 0) (h₁ : w (n + 1) = 0) :
    ∃ k, Represents n w k ∧ 2 * k = variation n w := by
  by_cases hz : ∀ i ∈ Icc 1 n, w i = 0
  · have hempty := represents_empty hz
    exact ⟨0, hempty, le_antisymm (Nat.zero_le _) (variation_le_twice h₀ h₁ hempty)⟩
  obtain ⟨s, t, e, hs, hst, ht, he, hv⟩ := remove_plateau h₀ h₁ hz
  have h₀' : (w - pulse s t e) 0 = 0 := by simp [pulse, h₀, show ¬s ≤ 0 by omega]
  have h₁' : (w - pulse s t e) (n + 1) = 0 := by simp [pulse, h₁, show ¬n + 1 ≤ t by omega]
  obtain ⟨k, ⟨a, b, ε, hab, hw⟩, hk⟩ := attain_variation n (w - pulse s t e) h₀' h₁'
  refine ⟨k + 1, ⟨Fin.cons s a, Fin.cons t b, Fin.cons e ε, ?_, ?_⟩, by omega⟩
  · intro j
    cases j using Fin.cases with
    | zero => exact ⟨hs, hst, ht, he⟩
    | succ j => simpa using hab j
  · intro i hi
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, ← hw i hi, Pi.sub_apply, add_sub_cancel]
termination_by variation n w
decreasing_by omega

/-- **Least number of signed intervals summing to an integer vector.** For any natural `n`, take
integer entries `w 1, …, w n` padded with zeros at `0` and `n + 1`. Each term is the indicator
of a nonempty interval of positions multiplied by `1` or `-1`. Intervals may repeat. The minimum
number of terms is half the sum `V` of the absolute successive differences, with `2 * k = V`
certifying exact division. The zero vector has the empty representation, including when `n = 0`.
Values of `w` outside the padded range do not matter. -/
public theorem minimum_signed_intervals_variation (n : ℕ) (w : ℕ → ℤ)
    (h₀ : w 0 = 0) (h₁ : w (n + 1) = 0) :
    let R := fun k : ℕ => ∃ s t : Fin k → ℕ, ∃ ε : Fin k → ℤ,
      (∀ j, 1 ≤ s j ∧ s j ≤ t j ∧ t j ≤ n ∧ (ε j = 1 ∨ ε j = -1)) ∧
      ∀ i ∈ Icc 1 n, w i = ∑ j, if s j ≤ i ∧ i ≤ t j then ε j else 0
    let V := ∑ i ∈ range (n + 1), (w (i + 1) - w i).natAbs
    ∃ k : ℕ, IsLeast {j | R j} k ∧ k = V / 2 ∧ 2 * k = V ∧ ((∀ i ∈ Icc 1 n, w i = 0) → k = 0) := by
  obtain ⟨k, hrep, hk⟩ := attain_variation n w h₀ h₁
  have lower (j : ℕ) (hj : Represents n w j) : k ≤ j := by
    have := variation_le_twice h₀ h₁ hj
    omega
  refine ⟨k, ⟨hrep, fun j hj => lower j hj⟩, ?_, hk, ?_⟩
  · change k = variation n w / 2
    omega
  · exact fun hz => Nat.eq_zero_of_le_zero (lower 0 (represents_empty hz))

end MathlibExt
