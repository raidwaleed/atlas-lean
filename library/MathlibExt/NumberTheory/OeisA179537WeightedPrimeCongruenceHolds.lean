/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
The Meta notice covers only adaptation and integration changes.
Original upstream code retains its original notice and license above.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Range
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import MathlibExt.NumberTheory.OeisA179537Defs

import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.Basic
import Mathlib.Tactic.Ring

/-!
# Weighted prime congruence for OEIS A179537

Proves `MathlibExt.NumberTheory.OeisA179537Wanted.weightedPrimeCongruence_holds`
by finite telescoping, a central-binomial identity, and quadratic reciprocity.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.OeisA179537Wanted

/-- Zhi-Wei Sun, July 17, 2010. Source clause 4: for every prime p, ∑_{k<p} (42k + 37)(−1)^k a(k) ≡
p(21(p/7) + 16) (mod p²), with (p/7) the Legendre symbol (0 at p = 7). -/
def weightedPrimeCongruence : Prop :=
  ∀ (p : ℕ) [Fact p.Prime],
    letI : Fact (Nat.Prime 7) := ⟨by decide⟩
    (∑ k ∈ Finset.range p, ((42 * (k : ℤ) + 37) * (-1 : ℤ) ^ k * a k)) ≡
      (p : ℤ) * (21 * legendreSym 7 p + 16) [ZMOD (p : ℤ) ^ 2]

section Helpers

variable {R : Type*} [CommRing R]

private lemma choose_step (k m : ℕ) :
    (k.choose (m + 1) : R) * (m + 1 : R) =
      (k.choose m : R) * ((k : R) - (m : R)) := by
  by_cases h : m ≤ k
  · simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_sub h] using
      congrArg (fun n : ℕ => (n : R)) (Nat.choose_succ_right_eq k m)
  · rw [Nat.choose_eq_zero_of_lt (by omega : k < m + 1),
      Nat.choose_eq_zero_of_lt (by omega : k < m)]
    simp

private lemma choose_shift (k m : ℕ) :
    ((k + 1).choose m : R) * ((k : R) + 1 - (m : R)) =
      (k.choose m : R) * ((k : R) + 1) := by
  by_cases h : m ≤ k + 1
  · simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_sub h] using
      (congrArg (fun n : ℕ => (n : R)) (Nat.choose_mul_succ_eq k m)).symm
  · rw [Nat.choose_eq_zero_of_lt (by omega : k + 1 < m),
      Nat.choose_eq_zero_of_lt (by omega : k < m)]
    simp

private lemma choose_two_step (k m : ℕ) :
    (k.choose (m + 2) : R) * ((m : R) + 1) * ((m : R) + 2) =
      (k.choose m : R) * ((k : R) - (m : R)) * ((k : R) - (m : R) - 1) := by
  have h₁ := choose_step (R := R) k m
  have h₂ := choose_step (R := R) k (m + 1)
  push_cast at h₂
  linear_combination ((m : R) + 1) * h₂ + ((k : R) - (m : R) - 1) * h₁

private def q (m x : R) : R :=
  (2 * m + 4) * x ^ 2 - (6 * m ^ 2 + 20 * m + 16) * x +
    (5 * m ^ 3 + 23 * m ^ 2 + 34 * m + 16)

private def c (m x : R) : R :=
  4 * x ^ 3 - (14 * m + 20) * x ^ 2 + (16 * m ^ 2 + 44 * m + 28) * x -
    (5 * m ^ 3 + 18 * m ^ 2 + 18 * m + 4)

private lemma certificate_q (m x : R) :
    (x - m) ^ 2 * q m x + (x + 1) ^ 2 * q m (x + 1) =
      4 * (m + 2) * (x - m) ^ 2 * (x - m - 1) ^ 2 +
        (m + 1) ^ 3 * (m + 2) ^ 2 := by
  dsimp [q]
  ring

private lemma certificate_c (m x : R) :
    (x - m) ^ 2 * c m x + (x + 1) ^ 2 * c m (x + 1) =
      4 * (2 * x - m - 1) * (x - m) ^ 2 * (x - m - 1) ^ 2 +
        (m + 1) * (m + 2) ^ 3 * (2 * x - m + 1) := by
  dsimp [c]
  ring

private lemma telescope (f : ℕ → R) (n : ℕ) :
    ∑ k ∈ Finset.range n, (-1 : R) ^ k * (f k + f (k + 1)) =
      f 0 - (-1 : R) ^ n * f n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    ring

private def u (p m : ℕ) : R :=
  ∑ k ∈ Finset.range p, (-1 : R) ^ k * (k.choose m : R) ^ 2

private def w (p m : ℕ) : R :=
  ∑ k ∈ Finset.range p,
    (-1 : R) ^ k * (2 * (k : R) - (m : R) + 1) * (k.choose m : R) ^ 2

private lemma squared_step (k m : ℕ) :
    (k.choose (m + 2) : R) ^ 2 * ((m : R) + 1) ^ 2 * ((m : R) + 2) ^ 2 =
      (k.choose m : R) ^ 2 * ((k : R) - (m : R)) ^ 2 * ((k : R) - (m : R) - 1) ^ 2 := by
  have h := congrArg (fun x : R => x ^ 2) (choose_two_step (R := R) k m)
  simpa only [mul_pow] using h

private lemma squared_shift (k m : ℕ) :
    ((k + 1).choose m : R) ^ 2 * ((k : R) + 1 - (m : R)) ^ 2 =
      (k.choose m : R) ^ 2 * ((k : R) + 1) ^ 2 := by
  have h := congrArg (fun x : R => x ^ 2) (choose_shift (R := R) k m)
  simpa only [mul_pow] using h

private lemma sum_certificate (p m : ℕ) (t : R → R) :
    (∑ k ∈ Finset.range p, (-1 : R) ^ k * (k.choose m : R) ^ 2 *
      (((k : R) - (m : R)) ^ 2 * t (k : R) + ((k : R) + 1) ^ 2 * t ((k : R) + 1))) =
      ((0 : ℕ).choose m : R) ^ 2 * (-(m : R)) ^ 2 * t 0 -
        (-1 : R) ^ p * ((p.choose m : R) ^ 2 * ((p : R) - (m : R)) ^ 2 * t (p : R)) := by
  let f (k : ℕ) : R := (k.choose m : R) ^ 2 * ((k : R) - (m : R)) ^ 2 * t (k : R)
  have he : ∀ (k : ℕ), (k.choose m : R) ^ 2 *
      (((k : R) - (m : R)) ^ 2 * t (k : R) + ((k : R) + 1) ^ 2 * t ((k : R) + 1)) =
      f k + f (k + 1) := by
    intro k
    dsimp [f]
    push_cast
    linear_combination -t ((k : R) + 1) * squared_shift (R := R) k m
  simp_rw [mul_assoc ((-1 : R) ^ _) _, he]
  simpa only [f, Nat.cast_zero, zero_sub] using telescope f p

private lemma square_zero (p b : ℕ) (h : p ∣ b) :
    (b : ZMod (p ^ 2)) ^ 2 = 0 := by
  obtain ⟨d, rfl⟩ := h
  rw [Nat.cast_mul, mul_pow, ← Nat.cast_pow]
  simp

private lemma sum_certificate_zero (p m : ℕ) (hp : p.Prime) (hm : m < p)
    (t : ZMod (p ^ 2) → ZMod (p ^ 2)) :
    (∑ k ∈ Finset.range p, (-1 : ZMod (p ^ 2)) ^ k * (k.choose m : ZMod (p ^ 2)) ^ 2 *
      (((k : ZMod (p ^ 2)) - (m : ZMod (p ^ 2))) ^ 2 * t (k : ZMod (p ^ 2)) +
        ((k : ZMod (p ^ 2)) + 1) ^ 2 * t ((k : ZMod (p ^ 2)) + 1))) = 0 := by
  rw [sum_certificate]
  have h₀ : ((0 : ℕ).choose m : ZMod (p ^ 2)) ^ 2 * (-(m : ZMod (p ^ 2))) ^ 2 = 0 := by
    cases m <;> simp
  rw [h₀, zero_mul, zero_sub]
  by_cases h : m = 0
  · subst m
    simp [square_zero p p (dvd_refl p)]
  · rw [square_zero p (p.choose m) (hp.dvd_choose_self h hm)]
    simp

private lemma u_recurrence (p m : ℕ) (hp : p.Prime) (hm : m + 2 < p) :
    4 * ((m : ZMod (p ^ 2)) + 2) * u p (m + 2) +
      ((m : ZMod (p ^ 2)) + 1) * u p m = 0 := by
  let D : ZMod (p ^ 2) := ((m : ZMod (p ^ 2)) + 1) ^ 2 * ((m : ZMod (p ^ 2)) + 2) ^ 2
  have he (k : ℕ) :
      (k.choose m : ZMod (p ^ 2)) ^ 2 *
        (((k : ZMod (p ^ 2)) - (m : ZMod (p ^ 2))) ^ 2 * q (m : ZMod (p ^ 2)) (k : ZMod (p ^ 2)) +
          ((k : ZMod (p ^ 2)) + 1) ^ 2 * q (m : ZMod (p ^ 2)) ((k : ZMod (p ^ 2)) + 1)) =
      D * (4 * ((m : ZMod (p ^ 2)) + 2) * (k.choose (m + 2) : ZMod (p ^ 2)) ^ 2 +
        ((m : ZMod (p ^ 2)) + 1) * (k.choose m : ZMod (p ^ 2)) ^ 2) := by
    dsimp [D]
    linear_combination (k.choose m : ZMod (p ^ 2)) ^ 2 *
      certificate_q (m : ZMod (p ^ 2)) (k : ZMod (p ^ 2)) -
      4 * ((m : ZMod (p ^ 2)) + 2) * squared_step (R := ZMod (p ^ 2)) k m
  have h := sum_certificate_zero p m hp (by omega) (q (m : ZMod (p ^ 2)))
  simp_rw [mul_assoc ((-1 : ZMod (p ^ 2)) ^ _) _, he] at h
  have hs : D * (4 * ((m : ZMod (p ^ 2)) + 2) * u p (m + 2) +
      ((m : ZMod (p ^ 2)) + 1) * u p m) = 0 := by
    calc
      _ = ∑ k ∈ Finset.range p, (-1 : ZMod (p ^ 2)) ^ k *
          (D * (4 * ((m : ZMod (p ^ 2)) + 2) *
            (k.choose (m + 2) : ZMod (p ^ 2)) ^ 2 +
              ((m : ZMod (p ^ 2)) + 1) * (k.choose m : ZMod (p ^ 2)) ^ 2)) := by
        simp only [u, mul_add, Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro k _
        ring
      _ = 0 := h
  have hu (b : ℕ) (hb : 0 < b) (hb' : b < p) : IsUnit (b : ZMod (p ^ 2)) :=
    (ZMod.isUnit_natCast_iff_not_dvd_pow hp (by decide)).2
      (Nat.not_dvd_of_pos_of_lt hb hb')
  have hd₁ : IsUnit ((m : ZMod (p ^ 2)) + 1) := by
    simpa only [Nat.cast_add, Nat.cast_one] using hu (m + 1) (by omega) (by omega)
  have hd₂ : IsUnit ((m : ZMod (p ^ 2)) + 2) := by
    simpa only [Nat.cast_add, Nat.cast_ofNat] using hu (m + 2) (by omega) hm
  have hd : IsUnit D := hd₁.pow 2 |>.mul (hd₂.pow 2)
  exact hd.mul_left_cancel (by simpa using hs)

private lemma w_recurrence (p m : ℕ) (hp : p.Prime) (hm : m + 2 < p) :
    4 * ((m : ZMod (p ^ 2)) + 1) * w p (m + 2) +
      ((m : ZMod (p ^ 2)) + 2) * w p m = 0 := by
  let D : ZMod (p ^ 2) := ((m : ZMod (p ^ 2)) + 1) * ((m : ZMod (p ^ 2)) + 2) ^ 2
  have he (k : ℕ) :
      (k.choose m : ZMod (p ^ 2)) ^ 2 *
        (((k : ZMod (p ^ 2)) - (m : ZMod (p ^ 2))) ^ 2 *
          c (m : ZMod (p ^ 2)) (k : ZMod (p ^ 2)) +
          ((k : ZMod (p ^ 2)) + 1) ^ 2 * c (m : ZMod (p ^ 2)) ((k : ZMod (p ^ 2)) + 1)) =
      D * (4 * ((m : ZMod (p ^ 2)) + 1) *
          (2 * (k : ZMod (p ^ 2)) - ((m : ZMod (p ^ 2)) + 2) + 1) *
            (k.choose (m + 2) : ZMod (p ^ 2)) ^ 2 +
        ((m : ZMod (p ^ 2)) + 2) * (2 * (k : ZMod (p ^ 2)) - (m : ZMod (p ^ 2)) + 1) *
          (k.choose m : ZMod (p ^ 2)) ^ 2) := by
    dsimp [D]
    linear_combination (k.choose m : ZMod (p ^ 2)) ^ 2 *
      certificate_c (m : ZMod (p ^ 2)) (k : ZMod (p ^ 2)) -
      4 * (2 * (k : ZMod (p ^ 2)) - (m : ZMod (p ^ 2)) - 1) *
        squared_step (R := ZMod (p ^ 2)) k m
  have h := sum_certificate_zero p m hp (by omega) (c (m : ZMod (p ^ 2)))
  simp_rw [mul_assoc ((-1 : ZMod (p ^ 2)) ^ _) _, he] at h
  have hs : D * (4 * ((m : ZMod (p ^ 2)) + 1) * w p (m + 2) +
      ((m : ZMod (p ^ 2)) + 2) * w p m) = 0 := by
    calc
      _ = ∑ k ∈ Finset.range p, (-1 : ZMod (p ^ 2)) ^ k *
          (D * (4 * ((m : ZMod (p ^ 2)) + 1) *
            (2 * (k : ZMod (p ^ 2)) - ((m : ZMod (p ^ 2)) + 2) + 1) *
              (k.choose (m + 2) : ZMod (p ^ 2)) ^ 2 +
            ((m : ZMod (p ^ 2)) + 2) *
              (2 * (k : ZMod (p ^ 2)) - (m : ZMod (p ^ 2)) + 1) *
                (k.choose m : ZMod (p ^ 2)) ^ 2)) := by
        simp only [w, Nat.cast_add, Nat.cast_ofNat, mul_add, Finset.mul_sum,
          ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro k _
        ring
      _ = 0 := h
  have hu (b : ℕ) (hb : 0 < b) (hb' : b < p) : IsUnit (b : ZMod (p ^ 2)) :=
    (ZMod.isUnit_natCast_iff_not_dvd_pow hp (by decide)).2
      (Nat.not_dvd_of_pos_of_lt hb hb')
  have hd₁ : IsUnit ((m : ZMod (p ^ 2)) + 1) := by
    simpa only [Nat.cast_add, Nat.cast_one] using hu (m + 1) (by omega) (by omega)
  have hd₂ : IsUnit ((m : ZMod (p ^ 2)) + 2) := by
    simpa only [Nat.cast_add, Nat.cast_ofNat] using hu (m + 2) (by omega) hm
  have hd : IsUnit D := hd₁.mul (hd₂.pow 2)
  exact hd.mul_left_cancel (by simpa using hs)

private lemma central_step (j : ℕ) :
    ((2 * (j + 1)).choose (j + 1) : R) * ((j : R) + 1) =
      2 * (2 * (j : R) + 1) * ((2 * j).choose j : R) := by
  have h := Nat.add_one_mul_choose_eq (2 * j) j
  have h' := Nat.add_one_mul_choose_eq (2 * j + 1) j
  have hc : (2 * j + 1).choose j = (2 * j + 1).choose (j + 1) := by
    rw [← Nat.choose_symm (by omega : j ≤ 2 * j + 1)]
    congr 1
    omega
  have he : 2 * (j + 1) = 2 * j + 1 + 1 := by omega
  rw [he]
  have h₁ := congrArg (fun n : ℕ => (n : ℤ)) h
  have h₂ := congrArg (fun n : ℕ => (n : ℤ)) h'
  rw [hc] at h₂
  push_cast at h₁ h₂
  have h₃ : (((2 * j + 1 + 1).choose (j + 1) : ℤ) * (j + 1) -
      2 * (2 * j + 1) * ((2 * j).choose j : ℤ)) * (j + 1) = 0 := by
    linear_combination -(j + 1 : ℤ) * h₂ - 2 * (j + 1 : ℤ) * h₁
  have h₄ := (mul_eq_zero.mp h₃).resolve_right (by omega : (j : ℤ) + 1 ≠ 0)
  have hi := sub_eq_zero.mp h₄
  have hh := congrArg (fun z : ℤ => (z : R)) hi
  simpa only [Int.cast_mul, Int.cast_natCast, Int.cast_add, Int.cast_ofNat,
    Int.cast_one, Nat.cast_one] using hh

private lemma alternating_linear (n : ℕ) :
    ∑ k ∈ Finset.range n, (-1 : R) ^ k * (2 * (k : R) + 1) =
      -(-1 : R) ^ n * (n : R) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    push_cast
    ring

private lemma initial_sums (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) :
    u (R := ZMod (p ^ 2)) p 0 = 1 ∧ w (R := ZMod (p ^ 2)) p 0 = p := by
  have ho : Odd p := hp.odd_of_ne_two hp2
  have hs : (-1 : ZMod (p ^ 2)) ^ p = -1 := ho.neg_one_pow
  have hu₂ : IsUnit (2 : ZMod (p ^ 2)) :=
    (ZMod.isUnit_natCast_iff_not_dvd_pow (a := 2) hp (by decide)).2
      (Nat.not_dvd_of_pos_of_lt (by decide) (by have := hp.two_le; omega))
  constructor
  · apply hu₂.mul_left_cancel
    have h := telescope (R := ZMod (p ^ 2)) (fun _ => 1) p
    have hsum : (∑ k ∈ Finset.range p, (-1 : ZMod (p ^ 2)) ^ k * 2) = 2 := by
      norm_num only [hs] at h
      exact h
    simpa only [u, Nat.choose_zero_right, Nat.cast_one, one_pow, mul_one,
      ← Finset.sum_mul, mul_comm (2 : ZMod (p ^ 2)), one_mul] using hsum
  · have h := alternating_linear (R := ZMod (p ^ 2)) p
    rw [hs] at h
    simpa only [w, Nat.cast_zero, sub_zero, Nat.choose_zero_right, Nat.cast_one,
      one_pow, mul_one, neg_neg, one_mul] using h

private lemma normalized_sums (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (j : ℕ)
    (hj : 2 * j < p) :
    (-16 : ZMod (p ^ 2)) ^ j * u p (2 * j) = (2 * j).choose j ∧
      (-1 : ZMod (p ^ 2)) ^ j * ((2 * j).choose j : ZMod (p ^ 2)) *
        w p (2 * j) = p := by
  induction j with
  | zero => simpa using initial_sums p hp hp2
  | succ j ih =>
    obtain ⟨hu, hw⟩ := ih (by omega)
    have hr₁ := u_recurrence p (2 * j) hp (by omega)
    have hr₂ := w_recurrence p (2 * j) hp (by omega)
    have hc := central_step (R := ZMod (p ^ 2)) j
    have he : 2 * (j + 1) = 2 * j + 2 := by omega
    rw [he] at hc ⊢
    push_cast at hr₁ hr₂
    have hunit : IsUnit ((j : ZMod (p ^ 2)) + 1) := by
      simpa only [Nat.cast_add, Nat.cast_one] using
        (ZMod.isUnit_natCast_iff_not_dvd_pow hp (by decide : 0 < 2)).2
          (Nat.not_dvd_of_pos_of_lt (by omega : 0 < j + 1) (by omega : j + 1 < p))
    have h2 : IsUnit (2 : ZMod (p ^ 2)) :=
      (ZMod.isUnit_natCast_iff_not_dvd_pow (a := 2) hp (by decide)).2
        (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
    constructor
    · have hu8 : IsUnit (8 : ZMod (p ^ 2)) := by
        convert h2.pow 3 using 1; norm_num
      apply (hu8.mul hunit).mul_left_cancel
      rw [pow_succ (-16 : ZMod (p ^ 2)) j]
      linear_combination (-16) * (-16 : ZMod (p ^ 2)) ^ j * hr₁ +
        16 * (2 * (j : ZMod (p ^ 2)) + 1) * hu - 8 * hc
    · apply (h2.mul hunit).mul_left_cancel
      rw [pow_succ (-1 : ZMod (p ^ 2)) j]
      linear_combination -(-1 : ZMod (p ^ 2)) ^ j *
          ((2 * j).choose j : ZMod (p ^ 2)) * hr₂ -
        2 * (-1 : ZMod (p ^ 2)) ^ j * w p (2 * j + 2) * hc +
        2 * ((j : ZMod (p ^ 2)) + 1) * hw

private def b (n j : ℕ) : ℤ := ((n - 1 + j).choose j : ℤ) ^ 2

private def bsum (n : ℕ) : ℤ := ∑ j ∈ Finset.range n, b n j

private lemma b_step (n j : ℕ) (hn : 1 ≤ n) :
    b n (j + 1) * ((j : ℤ) + 1) ^ 2 = b n j * ((n : ℤ) + j) ^ 2 ∧
      b (n + 1) j * (n : ℤ) ^ 2 = b n j * ((n : ℤ) + j) ^ 2 := by
  have he : n - 1 + j + 1 = n + j := by omega
  have h₁ := congrArg (fun x : ℕ => (x : ℤ)) (Nat.add_one_mul_choose_eq (n - 1 + j) j)
  have h₂ := choose_shift (R := ℤ) (n - 1 + j) j
  rw [he] at h₁ h₂
  push_cast at h₁ h₂
  rw [Nat.cast_sub hn] at h₂
  have h₂' : ((n + j).choose j : ℤ) * n = ((n - 1 + j).choose j : ℤ) * (n + j) := by
    linear_combination h₂
  constructor
  · have h := congrArg (fun x : ℤ => x ^ 2) h₁
    simpa only [b, ← Nat.add_assoc, he, mul_pow, mul_comm] using h.symm
  · have h := congrArg (fun x : ℤ => x ^ 2) h₂'
    simpa only [b, Nat.add_sub_cancel, mul_pow] using h

private lemma telescope_sub (f : ℕ → ℤ) (n : ℕ) :
    ∑ j ∈ Finset.range n, (f (j + 1) - f j) = f n - f 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; ring

private lemma bsum_recurrence (n : ℕ) (hn : 1 ≤ n) :
    4 * (2 * (2 * (n : ℤ) + 1) * bsum (n + 1) - n * bsum n) =
      (21 * n + 8) * ((2 * n).choose n : ℤ) ^ 2 := by
  let f (j : ℕ) : ℤ := (j : ℤ) ^ 2 * (2 * j + 3 * n) * b n j
  have hf (j : ℕ) : f (j + 1) - f j =
      (n : ℤ) ^ 2 * (2 * (2 * n + 1) * b (n + 1) j - n * b n j) := by
    obtain ⟨h₁, h₂⟩ := b_step n j hn
    dsimp [f]
    linear_combination (2 * (j : ℤ) + 2 + 3 * n) * h₁ - 2 * (2 * (n : ℤ) + 1) * h₂
  have ht := telescope_sub f n
  simp_rw [hf] at ht
  have hb : ∑ j ∈ Finset.range n, b (n + 1) j =
      bsum (n + 1) - ((2 * n).choose n : ℤ) ^ 2 := by
    rw [bsum, Finset.sum_range_succ]
    simp only [b, Nat.add_sub_cancel, ← two_mul]
    ring
  have ht' : (n : ℤ) ^ 2 *
      (2 * (2 * n + 1) * (bsum (n + 1) - ((2 * n).choose n : ℤ) ^ 2) -
        n * bsum n) = 5 * (n : ℤ) ^ 3 * b n n := by
    simp only [f, Nat.cast_zero, zero_pow (by decide : 2 ≠ 0), zero_mul,
      sub_zero, ← Finset.mul_sum, Finset.sum_sub_distrib, hb] at ht
    dsimp only [bsum] at ht ⊢
    linear_combination ht
  have he : n - 1 + n + 1 = 2 * n := by omega
  have hboundary := choose_shift (R := ℤ) (n - 1 + n) n
  rw [he] at hboundary
  push_cast at hboundary
  rw [Nat.cast_sub hn] at hboundary
  have hz : (n : ℤ) * (((2 * n).choose n : ℤ) -
      2 * ((n - 1 + n).choose n : ℤ)) = 0 := by
    linear_combination hboundary
  have hc := sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (by omega : (n : ℤ) ≠ 0))
  have hsq : ((2 * n).choose n : ℤ) ^ 2 = 4 * b n n := by rw [hc]; dsimp [b]; ring
  have hfinal : (n : ℤ) ^ 2 *
      (4 * (2 * (2 * n + 1) * bsum (n + 1) - n * bsum n) -
        (21 * n + 8) * ((2 * n).choose n : ℤ) ^ 2) = 0 := by
    linear_combination 4 * ht' - 5 * (n : ℤ) ^ 3 * hsq
  exact sub_eq_zero.mp ((mul_eq_zero.mp hfinal).resolve_left (by positivity))

private lemma andersen (n : ℕ) (hn : 1 ≤ n) :
    (∑ j ∈ Finset.range n, (21 * (j : ℤ) + 8) * ((2 * j).choose j : ℤ) ^ 3) =
      4 * n * ((2 * n).choose n : ℤ) * bsum n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hn0 : n = 0
    · subst n
      norm_num [bsum, b, Finset.sum_range_succ]
    · have hn' : 1 ≤ n := by omega
      rw [Finset.sum_range_succ, ih hn']
      have hb := bsum_recurrence n hn'
      have hc := central_step (R := ℤ) n
      have hh := congrArg (fun x : ℤ => 4 * x * bsum (n + 1)) hc
      push_cast
      linear_combination -((2 * n).choose n : ℤ) * hb - hh

private lemma scale_lift (p : ℕ) (x y : ZMod (p ^ 2))
    (h : ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p) x =
      ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p) y) :
    (p : ZMod (p ^ 2)) * x = p * y := by
  obtain ⟨a, ha⟩ := ZMod.intCast_surjective (x - y)
  have hz : (p : ℤ) ∣ a := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hh := congrArg (ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p)) ha
    simpa only [map_intCast, map_sub, h, sub_self] using hh
  obtain ⟨d, hd⟩ := hz
  have hh : (p : ZMod (p ^ 2)) * (x - y) = 0 := by
    rw [← ha, hd, Int.cast_mul, Int.cast_natCast, ← mul_assoc, ← pow_two, ← Nat.cast_pow]
    simp
  linear_combination hh

private lemma andersen_mod (p : ℕ) (hp : p.Prime) :
    (∑ j ∈ Finset.range p, (21 * (j : ZMod (p ^ 2)) + 8) *
      ((2 * j).choose j : ZMod (p ^ 2)) ^ 3) = 8 * (p : ZMod (p ^ 2)) := by
  have hb : (bsum p : ZMod (p ^ 2)) = 1 := by
    have he (j : ℕ) (hj : j ∈ Finset.range p) :
        (b p j : ZMod (p ^ 2)) = if j = 0 then 1 else 0 := by
      by_cases h : j = 0
      · simp [b, h]
      · have hd : p ∣ (p - 1 + j).choose j :=
          hp.dvd_choose (Finset.mem_range.mp hj) (by have := hp.one_le; omega)
            (by omega)
        simp only [b, Int.cast_pow, Int.cast_natCast, h, ite_false, square_zero p _ hd]
    simp only [bsum, Int.cast_sum]
    rw [Finset.sum_congr rfl he]
    simp [hp.pos]
  have hc : ((2 * p).choose p : ZMod p) = 2 := by
    let : Fact p.Prime := ⟨hp⟩
    have h := Choose.choose_mul_mul_modEq_choose (p := p) (a := 2) (b := 1)
    rw [← ZMod.intCast_eq_intCast_iff] at h
    simpa only [Nat.mul_comm p 2, Nat.mul_one, Nat.choose_one_right,
      Int.cast_natCast, Int.cast_ofNat, Nat.cast_ofNat] using h
  have hh := scale_lift p ((2 * p).choose p) 2 (by simpa only [map_natCast, map_ofNat] using hc)
  have ha := congrArg (fun z : ℤ => (z : ZMod (p ^ 2))) (andersen p hp.one_le)
  simp only [Int.cast_sum, Int.cast_mul, Int.cast_add, Int.cast_pow, Int.cast_natCast,
    Int.cast_ofNat, hb, mul_one] at ha
  linear_combination ha + 4 * hh

private lemma a_expansion (p k : ℕ) (hk : k < p) :
    (a k : ZMod (p ^ 2)) = ∑ j ∈ Finset.range p,
      (k.choose (2 * j) : ZMod (p ^ 2)) ^ 2 *
        ((2 * j).choose j : ZMod (p ^ 2)) ^ 2 * (-16 : ZMod (p ^ 2)) ^ j := by
  have he (j : ℕ) :
      (k.choose j : ℤ) ^ 2 * ((k - j).choose j : ℤ) ^ 2 * (-16 : ℤ) ^ j =
        (k.choose (2 * j) : ℤ) ^ 2 * ((2 * j).choose j : ℤ) ^ 2 * (-16 : ℤ) ^ j := by
    have hc : (k.choose j : ℤ) * ((k - j).choose j : ℤ) =
        (k.choose (2 * j) : ℤ) * ((2 * j).choose j : ℤ) := by
      have he : 2 * j - j = j := by omega
      have h := (Nat.choose_mul (n := k) (by omega : j ≤ 2 * j)).symm
      rw [he] at h
      exact_mod_cast h
    calc
      _ = ((k.choose j : ℤ) * ((k - j).choose j : ℤ)) ^ 2 * (-16 : ℤ) ^ j := by ring
      _ = _ := by rw [hc]; ring
  simp only [a, he, Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_natCast, Int.cast_neg,
    Int.cast_ofNat]
  apply Finset.sum_subset (Finset.range_mono (by omega : k + 1 ≤ p))
  intro j _ hj
  have hz : k < 2 * j := by have := Finset.mem_range.not.mp hj; omega
  rw [Nat.choose_eq_zero_of_lt hz]
  simp

private lemma weighted_reduction (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) :
    (∑ k ∈ Finset.range p, (42 * (k : ZMod (p ^ 2)) + 37) * (-1 : ZMod (p ^ 2)) ^ k *
      (a k : ZMod (p ^ 2))) =
    ∑ j ∈ Finset.range p, ((42 * (j : ZMod (p ^ 2)) + 16) *
      ((2 * j).choose j : ZMod (p ^ 2)) ^ 3 +
        21 * (p : ZMod (p ^ 2)) * ((2 * j).choose j : ZMod (p ^ 2)) * 16 ^ j) := by
  have he : (∑ k ∈ Finset.range p,
      (42 * (k : ZMod (p ^ 2)) + 37) * (-1 : ZMod (p ^ 2)) ^ k * (a k : ZMod (p ^ 2))) =
      ∑ j ∈ Finset.range p, ((2 * j).choose j : ZMod (p ^ 2)) ^ 2 * (-16 : ZMod (p ^ 2)) ^ j *
        (21 * w p (2 * j) + (42 * (j : ZMod (p ^ 2)) + 16) * u p (2 * j)) := by
    calc
      _ = ∑ k ∈ Finset.range p, ∑ j ∈ Finset.range p,
          ((2 * j).choose j : ZMod (p ^ 2)) ^ 2 * (-16 : ZMod (p ^ 2)) ^ j *
            ((42 * (k : ZMod (p ^ 2)) + 37) * (-1 : ZMod (p ^ 2)) ^ k *
              (k.choose (2 * j) : ZMod (p ^ 2)) ^ 2) := by
        apply Finset.sum_congr rfl
        intro k hk
        rw [a_expansion p k (Finset.mem_range.mp hk), Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = _ := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro j _
        simp only [w, u, Nat.cast_mul, Nat.cast_ofNat, mul_add, Finset.mul_sum,
          ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro k _
        ring
  rw [he]
  apply Finset.sum_congr rfl
  intro j hj
  by_cases h : 2 * j < p
  · obtain ⟨hu, hw⟩ := normalized_sums p hp hp2 j h
    have hpow : (-16 : ZMod (p ^ 2)) ^ j = (-1 : ZMod (p ^ 2)) ^ j * 16 ^ j := by
      rw [← mul_pow]
      norm_num
    rw [hpow] at hu ⊢
    linear_combination ((2 * j).choose j : ZMod (p ^ 2)) ^ 2 *
        (42 * (j : ZMod (p ^ 2)) + 16) * hu +
      21 * ((2 * j).choose j : ZMod (p ^ 2)) * 16 ^ j * hw
  · have hjp := Finset.mem_range.mp hj
    have hd : p ∣ (2 * j).choose j := hp.dvd_choose hjp (by omega) (by omega)
    have hz := square_zero p ((2 * j).choose j) hd
    have hz' : (p : ZMod (p ^ 2)) * ((2 * j).choose j : ZMod (p ^ 2)) = 0 := by
      obtain ⟨d, hd⟩ := hd
      rw [hd, Nat.cast_mul, ← mul_assoc, ← pow_two, ← Nat.cast_pow]
      simp
    rw [hz, pow_succ _ 2, hz]
    simp [hz', mul_assoc]

private lemma half_choose (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (j : ℕ)
    (hj : j ≤ p / 2) :
    (-4 : ZMod p) ^ j * ((p / 2).choose j : ZMod p) = (2 * j).choose j := by
  let : Fact p.Prime := ⟨hp⟩
  have hodd : p % 2 = 1 := (hp.mod_two_eq_one_iff_ne_two).mpr hp2
  have he : 2 * (p / 2) + 1 = p := by omega
  have hhalf : 2 * ((p / 2 : ℕ) : ZMod p) + 1 = 0 := by
    have h := congrArg (fun n : ℕ => (n : ZMod p)) he
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, ZMod.natCast_self] using h
  induction j with
  | zero => simp
  | succ j ih =>
    have hi := ih (by omega)
    have hc := central_step (R := ZMod p) j
    have hs := choose_step (R := ZMod p) (p / 2) j
    have hz : ((j : ZMod p) + 1) ≠ 0 := by
      rw [← Nat.cast_add_one, ne_eq, ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
    apply mul_right_cancel₀ hz
    rw [pow_succ (-4 : ZMod p) j]
    linear_combination (-4) * (-4 : ZMod p) ^ j * hs -
      4 * (((p / 2 : ℕ) : ZMod p) - (j : ZMod p)) * hi - hc -
        2 * ((2 * j).choose j : ZMod p) * hhalf

private lemma character_sum (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) :
    (∑ j ∈ Finset.range p, ((2 * j).choose j : ZMod p) * 16 ^ j) =
      (-63 : ZMod p) ^ (p / 2) := by
  have hodd : p % 2 = 1 := (hp.mod_two_eq_one_iff_ne_two).mpr hp2
  have he : 2 * (p / 2) + 1 = p := by omega
  calc
    _ = ∑ j ∈ Finset.range (p / 2 + 1), ((2 * j).choose j : ZMod p) * 16 ^ j := by
      symm
      apply Finset.sum_subset (Finset.range_mono (by omega : p / 2 + 1 ≤ p))
      intro j hj hj'
      have hjp := Finset.mem_range.mp hj
      have hjh : p / 2 < j := by have := Finset.mem_range.not.mp hj'; omega
      have hd : p ∣ (2 * j).choose j := hp.dvd_choose hjp (by omega) (by omega)
      rw [show ((2 * j).choose j : ZMod p) = 0 from (ZMod.natCast_eq_zero_iff _ _).mpr hd]
      simp
    _ = ∑ j ∈ Finset.range (p / 2 + 1), ((p / 2).choose j : ZMod p) * (-64 : ZMod p) ^ j := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [← half_choose p hp hp2 j (by have := Finset.mem_range.mp hj; omega)]
      rw [mul_right_comm, ← mul_pow]
      norm_num [mul_comm]
    _ = _ := by
      have h := (add_pow (-64 : ZMod p) 1 (p / 2)).symm
      norm_num only [one_pow, mul_one] at h
      simpa only [mul_comm] using h

private lemma character_reciprocity (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p ≠ 3) :
    letI : Fact (Nat.Prime 7) := ⟨by decide⟩
    letI : Fact p.Prime := ⟨hp⟩
    legendreSym p (-63) = legendreSym 7 p := by
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  let : Fact p.Prime := ⟨hp⟩
  have hn : ((3 : ℤ) : ZMod p) ≠ 0 := by
    intro h
    have hh : (p : ℤ) ∣ 3 := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact h
    have hd : p ∣ 3 := by exact_mod_cast hh
    exact hp3 ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp hd)
  rw [show (-63 : ℤ) = 3 ^ 2 * (-7) by norm_num, legendreSym.mul,
    legendreSym.sq_one' p hn, one_mul, legendreSym.at_neg hp2,
    legendreSym.quadratic_reciprocity' hp2 (by decide),
    ZMod.χ₄_eq_neg_one_pow ((hp.mod_two_eq_one_iff_ne_two).mpr hp2)]
  norm_num only [Nat.reduceDiv]
  rw [Nat.mul_comm (p / 2) 3, pow_mul]
  norm_num

private lemma prime_congruence (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p ≠ 3) :
    letI : Fact (Nat.Prime 7) := ⟨by decide⟩
    (∑ k ∈ Finset.range p, (42 * (k : ZMod (p ^ 2)) + 37) * (-1 : ZMod (p ^ 2)) ^ k *
      (a k : ZMod (p ^ 2))) = (p : ZMod (p ^ 2)) * (21 * legendreSym 7 p + 16) := by
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  let : Fact p.Prime := ⟨hp⟩
  have hc : (∑ j ∈ Finset.range p, ((2 * j).choose j : ZMod p) * 16 ^ j) =
      (legendreSym 7 p : ZMod p) := by
    rw [character_sum p hp hp2]
    simpa only [Int.cast_neg, Int.cast_ofNat, character_reciprocity p hp hp2 hp3] using
      (legendreSym.eq_pow p (-63)).symm
  have hl := scale_lift p
    (∑ j ∈ Finset.range p, ((2 * j).choose j : ZMod (p ^ 2)) * 16 ^ j)
    (legendreSym 7 p) (by simpa only [map_sum, map_mul, map_natCast, map_pow,
      map_ofNat, map_intCast] using hc)
  rw [weighted_reduction p hp hp2, Finset.sum_add_distrib]
  have ha := andersen_mod p hp
  have ha' : (∑ j ∈ Finset.range p, (42 * (j : ZMod (p ^ 2)) + 16) *
      ((2 * j).choose j : ZMod (p ^ 2)) ^ 3) = 16 * (p : ZMod (p ^ 2)) := by
    calc
      _ = 2 * ∑ j ∈ Finset.range p, (21 * (j : ZMod (p ^ 2)) + 8) *
          ((2 * j).choose j : ZMod (p ^ 2)) ^ 3 := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = _ := by rw [ha]; ring
  rw [ha']
  have hs : (∑ j ∈ Finset.range p, 21 * (p : ZMod (p ^ 2)) *
      ((2 * j).choose j : ZMod (p ^ 2)) * 16 ^ j) =
      21 * (p : ZMod (p ^ 2)) * ∑ j ∈ Finset.range p,
        ((2 * j).choose j : ZMod (p ^ 2)) * 16 ^ j := by
    simp only [Finset.mul_sum, mul_assoc]
  rw [hs]
  linear_combination 21 * hl

private lemma small_symbols :
    letI : Fact (Nat.Prime 7) := ⟨by decide⟩
    legendreSym 7 2 = 1 ∧ legendreSym 7 3 = -1 := by
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  constructor
  · rcases legendreSym.eq_one_or_neg_one 7 (a := 2) (by decide) with h | h
    · exact h
    · have he := legendreSym.eq_pow 7 2
      rw [h] at he
      exact False.elim ((by decide : (-1 : ZMod 7) ≠ 2 ^ (7 / 2)) he)
  · rcases legendreSym.eq_one_or_neg_one 7 (a := 3) (by decide) with h | h
    · have he := legendreSym.eq_pow 7 3
      rw [h] at he
      exact False.elim ((by decide : (1 : ZMod 7) ≠ 3 ^ (7 / 2)) he)
    · exact h

end Helpers

/-- Zhi-Wei Sun, July 17, 2010. Source clause 4: for every prime p, ∑_{k<p} (42k + 37)(−1)^k a(k) ≡
p(21(p/7) + 16) (mod p²), with (p/7) the Legendre symbol (0 at p = 7).

Earlier claimed proofs, neither refereed: a Lean proof listed as solved on 26 November 2026 at
https://glimmerindex.com/proofs/oeis-a179537-conjecture4 (not read; unverified), and the preprint
"The prime congruence in Sun's A179537 conjecture", December 2026,
https://hexagonmath.org/2612.04000 (not read; unverified). This file makes no claim to be first.

Moved from `OpenConjectures/NumberTheory/OeisA179537`. -/
public theorem weightedPrimeCongruence_holds : weightedPrimeCongruence
    := by
  intro p hp
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  by_cases hp2 : p = 2
  · subst p
    norm_num only [Nat.cast_ofNat]
    rw [small_symbols.1]
    decide
  · by_cases hp3 : p = 3
    · subst p
      norm_num only [Nat.cast_ofNat]
      rw [small_symbols.2]
      decide
    · have h := prime_congruence p hp.out hp2 hp3
      rw [← Int.natCast_pow, ← ZMod.intCast_eq_intCast_iff]
      simpa only [Int.cast_sum, Int.cast_mul, Int.cast_add, Int.cast_pow, Int.cast_natCast,
        Int.cast_neg, Int.cast_ofNat, Int.cast_one] using h

end MathlibExt.NumberTheory.OeisA179537Wanted
