/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Polynomial Set
noncomputable section
namespace MetaMathlibExt.NagellLjunggrenStructure.Internal

private def err (A B : ℝ[X]) (l : ℕ) (u : ℝ) := 1 - (B.eval u / A.eval u) ^ l / (1 + u)
private def err' (A B : ℝ[X]) (l n : ℕ) (c u : ℝ) :=
  (B.eval u / A.eval u) ^ (l - 1) * c * u ^ (2 * n) / ((1 + u) ^ 2 * A.eval u ^ 2)

private theorem error_deriv {l n : ℕ} (hl : 1 ≤ l) (A B : ℝ[X]) {c u : ℝ} (hu : 0 ≤ u)
    (ha : 1 ≤ A.eval u) (hd : A.eval u * B.eval u + (l : ℝ) * (1 + u) *
      ((derivative A).eval u * B.eval u - A.eval u * (derivative B).eval u) = c * u ^ (2 * n)) :
    HasDerivAt (err A B l) (err' A B l n c u) u := by
  have ha0 : A.eval u ≠ 0 := ne_of_gt (by linarith)
  have hu0 : 1 + u ≠ 0 := ne_of_gt (by linarith)
  have h₁ := (B.hasDerivAt u).div (A.hasDerivAt u) ha0
  have h₂ := ((h₁.pow l).div ((hasDerivAt_id' u).const_add 1) hu0).const_sub 1
  convert h₂ using 1
  · rfl
  simp only [err', Pi.pow_apply, Pi.div_apply]
  rw [show (B.eval u / A.eval u) ^ l = (B.eval u / A.eval u) ^ (l - 1) *
      (B.eval u / A.eval u) by rw [← pow_succ, Nat.sub_add_cancel hl], mul_assoc _ c,
    ← hd]
  field_simp
  ring

private theorem error_lower {l n : ℕ} (A B : ℝ[X]) {c u z : ℝ} (hz : 0 < z)
    (hz' : z ≤ 1 / 4) (hc : (1 / 2 : ℝ) ^ n ≤ c) (hu : u ∈ Ioo (z / 2) z)
    (ha : 1 ≤ A.eval u) (ha' : A.eval u ≤ 5 ^ n) (hab : A.eval u ≤ B.eval u) :
    z ^ (2 * n) / (4 * 200 ^ n) ≤ err' A B l n c u := by
  have hu0 : 0 ≤ u := by linarith [hu.1]
  have ha0 : 0 < A.eval u := by linarith
  have hc0 : 0 < c := lt_of_lt_of_le (by positivity) hc
  have hr := (one_le_div ha0).mpr hab
  have hnum : (1 / 2 : ℝ) ^ n * (z / 2) ^ (2 * n) ≤
      (B.eval u / A.eval u) ^ (l - 1) * c * u ^ (2 * n) := by
    have hle : (1 / 2 : ℝ) ^ n ≤ (B.eval u / A.eval u) ^ (l - 1) * c :=
      hc.trans (le_mul_of_one_le_left hc0.le (one_le_pow₀ hr))
    gcongr
    exact hu.1.le
  have hden : (1 + u) ^ 2 * A.eval u ^ 2 ≤ (2 : ℝ) ^ 2 * (5 ^ n) ^ 2 := by
    gcongr
    linarith [hu.2]
  unfold err'
  calc
    _ = (1 / 2 : ℝ) ^ n * (z / 2) ^ (2 * n) / (2 ^ 2 * (5 ^ n) ^ 2) := by
      rw [div_pow, div_pow, pow_mul (2 : ℝ) 2 n, ← pow_mul (5 : ℝ) n 2,
        mul_comm n 2, pow_mul (5 : ℝ) 2 n, show (200 : ℝ) = 2 * 2 ^ 2 * 5 ^ 2 by norm_num,
        mul_pow, mul_pow, one_pow]
      field_simp
      ring
    _ ≤ _ := by gcongr

public theorem pade_error {n l : ℕ} (hl : 29 ≤ l) (A B : ℝ[X]) {c z : ℝ} (hz : 0 < z)
    (hz' : z ≤ 1 / 4) (hc : (1 / 2 : ℝ) ^ n ≤ c) (hc' : c ≤ 1)
    (h0 : A.eval 0 = B.eval 0)
    (hA : ∀ u ∈ Set.Icc 0 z, 1 ≤ A.eval u ∧ A.eval u ≤ 5 ^ n ∧ A.eval u ≤ B.eval u)
    (hD : ∀ u : ℝ, A.eval u * B.eval u + (l : ℝ) * (1 + u) *
      ((derivative A).eval u * B.eval u - A.eval u * (derivative B).eval u) = c * u ^ (2 * n)) :
    z ^ (2 * n + 1) / (8 * 200 ^ n) ≤ 1 + z - (B.eval z / A.eval z) ^ l ∧
      1 + z - (B.eval z / A.eval z) ^ l ≤ 2 * z ^ (2 * n + 1) := by
  have hder (u : ℝ) (hu : u ∈ Icc 0 z) : HasDerivAt (err A B l) (err' A B l n c u) u :=
    error_deriv (by omega) A B hu.1 (hA u hu).1 (hD u)
  have hC : ContinuousOn (err A B l) (Icc 0 z) :=
    fun u hu => (hder u hu).continuousAt.continuousWithinAt
  have hc0 : 0 < c := lt_of_lt_of_le (by positivity) hc
  have hE : err A B l 0 = 0 := by
    have h := (hA 0 (left_mem_Icc.mpr hz.le)).1
    rw [err, ← h0, div_self (by linarith : A.eval 0 ≠ 0), one_pow]
    norm_num
  have hpos (u : ℝ) (hu : u ∈ Icc 0 z) : 0 ≤ err A B l u := by
    rcases hu.1.eq_or_lt with he | h
    · rw [← he, hE]
    have hs := Icc_subset_Icc_right hu.2 (b := (0 : ℝ))
    obtain ⟨v, hv, hv'⟩ := exists_hasDerivAt_eq_slope _ (err' A B l n c) h (hC.mono hs)
      (fun v hv => hder v (hs (Ioo_subset_Icc_self hv)))
    rw [hE, sub_zero, sub_zero, eq_div_iff h.ne'] at hv'
    have h₁ := hA v (hs (Ioo_subset_Icc_self hv))
    have hava : 0 < A.eval v := by linarith [h₁.1]
    have havb := hava.trans_le h₁.2.2
    have hv0 := hv.1
    rw [← hv']
    unfold err'
    positivity
  have hs : 1 + z - (B.eval z / A.eval z) ^ l = err A B l z * (1 + z) := by
    rw [err, sub_mul, div_mul_cancel₀ _ (by linarith : 1 + z ≠ 0), one_mul]
  rw [hs]
  constructor
  · have hz2 : z / 2 < z := by linarith
    have hi : Icc (z / 2) z ⊆ Icc (0 : ℝ) z := Icc_subset_Icc (by linarith) le_rfl
    obtain ⟨u, hu, he⟩ := exists_hasDerivAt_eq_slope _ (err' A B l n c) hz2 (hC.mono hi)
      (fun u hu => hder u (hi (Ioo_subset_Icc_self hu)))
    obtain ⟨ha, ha', hab⟩ := hA u (hi (Ioo_subset_Icc_self hu))
    have hle := error_lower (l := l) A B hz hz' hc hu ha ha' hab
    rw [he, le_div_iff₀ (by linarith : 0 < z - z / 2)] at hle
    refine le_trans ?_ (le_mul_of_one_le_right (hpos z (right_mem_Icc.mpr hz.le)) (by linarith))
    have hmid := hpos (z / 2) ⟨by linarith, hz2.le⟩
    rw [show z ^ (2 * n + 1) / (8 * 200 ^ n) = z ^ (2 * n) / (4 * 200 ^ n) * (z - z / 2) by
      rw [pow_succ]; ring]
    exact hle.trans (sub_le_self _ hmid)
  · obtain ⟨u, hu, he⟩ := exists_hasDerivAt_eq_slope _ (err' A B l n c) hz hC
      (fun u hu => hder u (Ioo_subset_Icc_self hu))
    rw [hE, sub_zero, sub_zero, eq_div_iff hz.ne'] at he
    obtain ⟨ha, _, hab⟩ := hA u (Ioo_subset_Icc_self hu)
    have hU := hu.1
    have hR := (one_le_div (by linarith : 0 < A.eval u)).mpr hab
    have h₁ : (B.eval u / A.eval u) ^ l ≤ 1 + u := by
      have hv := hpos u (Ioo_subset_Icc_self hu)
      rwa [err, sub_nonneg, div_le_one (by linarith : 0 < 1 + u)] at hv
    have h₂ : (B.eval u / A.eval u) ^ (l - 1) ≤ (1 + u) ^ 2 * A.eval u ^ 2 := by
      apply (pow_le_pow_right₀ hR (Nat.sub_le l 1)).trans
      refine h₁.trans ?_
      have hs : 1 ≤ A.eval u ^ 2 := one_le_pow₀ ha
      nlinarith [mul_le_mul_of_nonneg_left hs (sq_nonneg (1 + u))]
    have hd : err' A B l n c u ≤ z ^ (2 * n) := by
      have ha0 : 0 < A.eval u := by linarith
      rw [err', div_le_iff₀ (by positivity), mul_comm (z ^ (2 * n))]
      have hp : 0 ≤ B.eval u / A.eval u := by linarith
      exact mul_le_mul ((mul_le_of_le_one_right (pow_nonneg hp _) hc').trans h₂)
        (pow_le_pow_left₀ hu.1.le hu.2.le _) (by positivity) (by positivity)
    rw [← he, pow_succ, mul_comm (2 : ℝ)]
    exact mul_le_mul (mul_le_mul_of_nonneg_right hd hz.le) (by linarith) (by positivity)
      (by positivity)

end MetaMathlibExt.NagellLjunggrenStructure.Internal
