/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Linarith

namespace MetaMathlibExt.NagellLjunggrenStructure.Internal.Pure

public theorem sqrt_bounds {p : ℕ} (hp : p.Prime) (hp29 : 29 ≤ p) :
    let s := Nat.sqrt p - 1
    4 ≤ s ∧ 6 * s ≤ p - 1 ∧ p - 1 ≤ 2 * s ^ 2 ∧ (s + 1) ^ 2 ≤ p := by
  let s := Nat.sqrt p - 1
  have hu := Nat.lt_succ_sqrt' p
  have hs : 4 ≤ s := by
    by_contra! h
    have : (Nat.sqrt p).succ ≤ 5 := by unfold s at h; omega
    have := Nat.pow_le_pow_left this 2
    omega
  have he : Nat.sqrt p = s + 1 := by unfold s at *; omega
  have hlo : (s + 1) ^ 2 ≤ p := by rw [← he, sq]; exact Nat.sqrt_le _
  rw [he] at hu
  change p < (s + 2) ^ 2 at hu
  refine ⟨hs, ?_, ?_, hlo⟩
  · have : 6 * s + 1 ≤ p := by nlinarith
    exact Nat.le_sub_one_of_lt this
  · change p - 1 ≤ 2 * s ^ 2
    by_cases h : s = 4
    · have h34 : p ≠ 34 := by rintro rfl; exact (by decide : ¬Nat.Prime 34) hp
      have h35 : p ≠ 35 := by rintro rfl; exact (by decide : ¬Nat.Prime 35) hp
      rw [h] at hu ⊢
      omega
    · have hs5 : 5 ≤ s := by omega
      have : p ≤ 2 * s ^ 2 := by nlinarith
      omega

public theorem sqrt_power {s l p : ℕ} (hs : 4 ≤ s) (hl : 3 ≤ l) (hd : p - 1 ≤ 2 * s ^ 2) :
    p < 2 * l ^ s := by
  have h : s ^ 2 < 3 ^ s := by
    clear hd
    induction s, hs using Nat.le_induction with
    | base => decide
    | succ s hs ih => rw [pow_succ (3 : ℕ)]; nlinarith
  have := h.trans_le (Nat.pow_le_pow_left hl s)
  omega

private theorem enough_values {l p b f : ℕ} (hp : 29 ≤ p) (hl : l = 3 ∨ l = 5)
    (hb : b = l ^ f) (h : p < 2 * b) : 25 ≤ b := by
  subst b
  rcases hl with rfl | rfl
  · by_cases hf : f ≤ 2
    · have := Nat.pow_le_pow_right (by decide : 0 < 3) hf
      omega
    exact (show 25 ≤ 3 ^ 3 by decide).trans (Nat.pow_le_pow_right (by decide) (by omega))
  · by_cases hf : f ≤ 1
    · have := Nat.pow_le_pow_right (by decide : 0 < 5) hf
      omega
    exact (show 25 ≤ 5 ^ 2 by decide).trans (Nat.pow_le_pow_right (by decide) (by omega))

-- The first branch uses three distinct evaluations at all the places. In
-- the other branch fewer places require more cancellation, so we use the
-- larger supply of distinct evaluations there.
public theorem choose_parameters {p l s a b : ℕ} (hp : 29 ≤ p) (hl : l = 3 ∨ l = 5)
    (hs : 4 ≤ s) (hd : 6 * s ≤ p - 1) (hd' : p - 1 ≤ 2 * s ^ 2)
    (h : (a = p - 1 ∧ 3 ≤ b) ∨ (2 * s ≤ a ∧ ∃ f : ℕ, b = l ^ f ∧ p < 2 * b)) :
    ∃ J M : ℕ, 2 * M ≤ b * (J + 1) ∧ 2 * s ≤ a ∧ 2 * (p - 1) ≤ M ∧
      8 * s * M ≤ 3 * p ^ 2 ∧
      60 * (p - 1) * (l * J + l / 2 * (p - 1)) + l * (p - 1) ^ 2 ≤ 60 * l * a * M := by
  let d := p - 1
  have hp' : p = d + 1 := (Nat.sub_add_cancel (le_trans (by decide : 1 ≤ 29) hp)).symm
  change 6 * s ≤ d at hd
  change d ≤ 2 * s ^ 2 at hd'
  have hdp := Nat.mul_le_mul_left d hd
  rcases h with ⟨rfl, hb⟩ | ⟨ha, f, hb, hb'⟩
  · let J := 4 * d / 3
    have hj : 3 * J ≤ 4 * d := by unfold J; omega
    refine ⟨J, 2 * d, ?_, by omega, le_rfl, ?_, ?_⟩
    · have := Nat.mul_le_mul_right (J + 1) hb
      unfold J at *
      omega
    · rw [hp']; nlinarith
    · change 60 * d * (l * J + l / 2 * d) + l * d ^ 2 ≤ 60 * l * d * (2 * d)
      rcases hl with rfl | rfl <;> norm_num <;> nlinarith [Nat.mul_le_mul_left d hj]
  · let M := 3 * d ^ 2 / (8 * s) + 1
    let J := d / 3
    have hj : 3 * J ≤ d := by unfold J; omega
    have hm : 3 * d ^ 2 < 8 * s * M := Nat.lt_mul_div_succ _ (by omega)
    have hms : 8 * s * M ≤ 3 * p ^ 2 := by
      unfold M
      rw [Nat.mul_add, Nat.mul_one, hp']
      nlinarith [Nat.mul_div_le (3 * d ^ 2) (8 * s)]
    refine ⟨J, M, ?_, ha, ?_, hms, ?_⟩
    · by_cases hs4 : s = 4
      · rw [hs4] at hms hd'
        have hp33 : p ≤ 33 := by omega
        have hbs := enough_values hp hl hb hb'
        have hbj := Nat.mul_le_mul_right (J + 1) hbs
        have hj9 : 9 ≤ J := by unfold J; omega
        have := Nat.pow_le_pow_left hp33 2
        omega
      · have hpj : p ≤ 3 * (J + 1) := by unfold J; omega
        have hb2 : p ≤ 2 * b := by omega
        have hs5 : 5 ≤ s := by omega
        nlinarith only [Nat.mul_le_mul hb2 hpj, Nat.mul_le_mul_right M hs5, hms]
    · change 2 * d ≤ M
      apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < 8 * s)
      nlinarith only [hm, hdp]
    · change 60 * d * (l * J + l / 2 * d) + l * d ^ 2 ≤ 60 * l * a * M
      rcases hl with rfl | rfl <;> norm_num <;>
        nlinarith only [hm, Nat.mul_le_mul_left d hj, Nat.mul_le_mul_right M ha]

end MetaMathlibExt.NagellLjunggrenStructure.Internal.Pure
