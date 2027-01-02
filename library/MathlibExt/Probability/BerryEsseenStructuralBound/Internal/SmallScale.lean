/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.BerryEsseenConstantXiaoLi2026UnverifiedUpperBoundHolds
import MathlibExt.Probability.BerryEsseen.VanBeek.Frequency
import MathlibExt.Probability.BerryEsseenStructuralBound.Internal.CharFun
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The structural Berry–Esseen bound for small `(β + 1) / √n`

For a standardized law with third absolute moment `β ≥ 1.772` and a positive integer `n` such that
`(β + 1) / √n ≤ 1 / 10`, the distribution function of the normalized sum differs from that of the
standard normal law by at most `0.34445 * (β + 0.489) / √n` (`cdf_error_le_of_small`). The
hypotheses on the cosine and on the table of rows are checked in the module `Certificate`.
-/

public section

open Real Set MeasureTheory ProbabilityTheory BerryEsseenModel
open BerryEsseenWanted.UpperBound4395.Internal

namespace BerryEsseenWanted.StructuralBound.Internal

variable {μ : Measure ℝ}

private lemma exp_neg_eleven_le : exp (-11) ≤ 1 / 10000 := by
  have h : (2.7 : ℝ) ^ 11 ≤ exp 1 ^ 11 :=
    pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9]) 11
  rw [← exp_nat_mul] at h
  rw [exp_neg, inv_eq_one_div]
  refine one_div_le_one_div_of_le (by norm_num) ?_
  norm_num at h ⊢; linarith

-- The rows `75, …, 754` of the table cover the arguments `29 / 5 * t / (β + 1)`, `1 / 10 < t < 1`.
private lemma remote_modulus {ws : List Row} (hW : RowsOK 800 ws)
    (h0 : ∀ i < 800, (rw' ws i).2.1 = 0)
    (hV : ∀ i, 75 ≤ i → i < 755 → 110000000000 ≤ (rw' ws i).2.2.1) (h : IsStandardizedLaw μ)
    (m : ℕ) {t : ℝ} (ht : t ∈ Ioo (1 / 10 : ℝ) 1) :
    ‖charFun μ (29 / 5 * t / (thirdMoment μ + 1))‖ ^ m ≤
      exp (-(11 / 100 * (m / (thirdMoment μ + 1) ^ 2))) := by
  have hS := S0R_pos
  have hH0 : 0 < thirdMoment μ + 1 := by linarith [thirdMoment_nonnegative μ]
  obtain ⟨ht0, ht1⟩ := ht
  obtain ⟨u, hu⟩ : ∃ u, u = 116 / 123 * t := ⟨_, rfl⟩
  have h1 := Nat.floor_le (by rw [hu]; positivity : 0 ≤ u * 800)
  have h2 := Nat.lt_floor_add_one (u * 800)
  generalize ⌊u * 800⌋₊ = i at h1 h2
  have i1 : 75 ≤ i := by
    have : (75 : ℝ) < i + 1 := by linarith
    have : 75 < i + 1 := by exact_mod_cast this
    omega
  have i2 : i < 755 := by
    have : (i : ℝ) < 755 := by linarith
    exact_mod_cast this
  have h3 := hW.m i (by omega) μ h u (by push_cast; rw [div_le_iff₀ (by norm_num)]; exact h1)
    (by push_cast; rw [le_div_iff₀ (by norm_num)]; exact h2.le)
  rw [h0 i (by omega), Nat.cast_zero, zero_div, add_zero,
    show 123 / 20 * u = 29 / 5 * t by rw [hu]; ring] at h3
  have h4 : (11 / 100 : ℝ) ≤ ((rw' ws i).2.2.1 : ℝ) / S0 := by
    rw [le_div_iff₀ hS, S0_real]
    have : ((110000000000 : ℕ) : ℝ) ≤ ((rw' ws i).2.2.1 : ℝ) := Nat.cast_le.2 (hV i i1 i2)
    push_cast at this; linarith
  refine (pow_le_exp_neg (norm_nonneg _) (v := 11 / 100 / (thirdMoment μ + 1) ^ 2) (by positivity)
    (h3.trans ?_) m).trans (exp_le_exp.2 (neg_le_neg ?_))
  · have := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ 2 / (thirdMoment μ + 1) ^ 2)
    refine le_trans (sub_le_sub_left this _) (le_of_eq (by ring))
  · rw [mul_add]
    have : 0 ≤ (m : ℝ) * (11 / 100 / (thirdMoment μ + 1) ^ 2) ^ 2 := by positivity
    exact le_trans (le_of_eq (by ring)) (le_add_of_nonneg_right this)

lemma cdf_error_le_of_small
    (hκ : ∀ y : ℝ, 0 ≤ y → cos y ≤ 1 - 1 / 2 * y ^ 2 + 992 / 10000 * y ^ 3)
    {ws : List Row} (hW : RowsOK 800 ws) (h0 : ∀ i < 800, (rw' ws i).2.1 = 0)
    (hV : ∀ i, 75 ≤ i → i < 755 → 110000000000 ≤ (rw' ws i).2.2.1) (h : IsStandardizedLaw μ)
    (hβ : 443 / 250 ≤ thirdMoment μ) (n : ℕ+) (ha1 : (thirdMoment μ + 1) / √(n.1 : ℝ) ≤ 1 / 10)
    (x : ℝ) : |cdf (normalizedLaw μ n) x - normalCDF x| ≤
      34445 / 100000 * (thirdMoment μ + 489 / 1000) / √(n.1 : ℝ) := by
  have hPn := normalizedLaw_probability h n
  have hn' : (0 : ℝ) < n.1 := by exact_mod_cast n.2
  obtain ⟨r, hrd⟩ : ∃ r, r = √(n.1 : ℝ) := ⟨_, rfl⟩
  have hr : 0 < r := by rw [hrd]; exact Real.sqrt_pos.2 hn'
  have hr2 : r ^ 2 = n.1 := by rw [hrd]; exact Real.sq_sqrt hn'.le
  rw [← hrd] at ha1 ⊢
  obtain ⟨a, ha⟩ : ∃ a, a = (thirdMoment μ + 1) / r := ⟨_, rfl⟩
  have ha0 : 0 < a := by rw [ha]; positivity
  have ha1' : a ≤ 1 / 10 := by rw [ha]; exact ha1
  -- the frequencies up to `T` are used
  obtain ⟨T, hT⟩ : ∃ T, T = 29 / 5 / a := ⟨_, rfl⟩
  have hT0 : 0 < T := by rw [hT]; positivity
  have haT : a * T = 29 / 5 := by rw [hT]; field_simp
  have harg : ∀ t : ℝ, T * t / r = 29 / 5 * t / (thirdMoment μ + 1) := fun t => by
    rw [hT, ha]; field_simp
  have hcf : ∀ t, charFun (normalizedLaw μ n) (T * t) = charFun μ (T * t / r) ^ n.1 := fun t => by
    rw [hrd]; exact BerryEsseen.VanBeek.char_sum h n _
  -- the exponentially small terms
  obtain ⟨E, hE⟩ : ∃ E, E = exp (-(11 / 100 / a ^ 2)) := ⟨_, rfl⟩
  have hE0 : 0 < E := by rw [hE]; exact exp_pos _
  have hE1 : E ≤ a * (1 / 1000) := by
    have h1 := exp_scale (V := 11 / 100) ha0 ha1' (by norm_num)
    rw [← hE, show -(11 / 100 / (1 / 10 : ℝ) ^ 2) = -11 by norm_num] at h1
    have h2 := mul_le_mul_of_nonneg_left exp_neg_eleven_le (by positivity : 0 ≤ a / (1 / 10))
    linarith
  have key : ∀ σ : ℝ, σ = 1 ∨ σ = -1 → σ * (cdf (normalizedLaw μ n) x - normalCDF x) ≤
      1 / r * (thirdMoment μ / 2 * (17067 / 100000) + 1 / (4 * n.1) * (3517 / 10000)) +
        a * (2198 / 10000) := by
    intro σ hσ
    obtain ⟨φ₁, φ₂, φ₃, i1, i2, i3, b1, b2, b3, hbd⟩ := smoothing_sided (normalizedLaw μ n)
      (integrable_normalized h n) hT0 x (t0 := 1 / 10) (by norm_num) (by norm_num) hT0 le_rfl hσ
    rw [normalCDF, cdf_eq_real, cdf_eq_real]
    refine hbd.trans ?_
    have hsub : uIcc (0 : ℝ) (1 / 10) ⊆ uIcc 0 1 := by
      rw [uIcc_of_le (by norm_num), uIcc_of_le zero_le_one]
      exact Icc_subset_Icc le_rfl (by norm_num)
    have hsub' : uIcc (1 / 10 : ℝ) 1 ⊆ uIcc 0 1 := by
      rw [uIcc_of_le (by norm_num), uIcc_of_le zero_le_one]
      exact Icc_subset_Icc (by norm_num) le_rfl
    -- the difference with the Gaussian characteristic function
    have g1 : ∫ t in (0 : ℝ)..1 / 10, φ₁ t ≤ 105 / 100 / (π * r) *
        (thirdMoment μ / 2 * (15315 / 30000) + 1 / (4 * n.1) * (526 / 500)) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (scaled_moment hT0 (t0 := 1 / 10)
        (α := thirdMoment μ / 2) (γ := 1 / (4 * n.1)) (by norm_num) (by positivity) (by positivity))
        (by positivity))
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on_of_le_Ioo (by norm_num) (i1.mono_set hsub)
        (Continuous.intervalIntegrable (by fun_prop) _ _) fun t ht => ?_
      have ht0 : 0 < t := ht.1
      refine (le_abs_self _).trans ((b1 t ⟨ht0, by linarith [ht.2]⟩).trans ?_)
      rw [hcf, charFun_gauss]
      have hd := diff_decay h n.2 hr hr2 (α := thirdMoment μ / 2) (γ := 1 / (4 * n.1))
        (by positivity : 0 ≤ T * t) (exp_pos ((T * t) ^ 2 / 16)).le (by positivity) (by positivity)
        (fun u hu => weighted_modulus hκ h n.2 hr hr2 (by rw [← ha]; exact ha1') hu.1 hu.2.le (by
          rw [← ha, ← mul_assoc, haT]; linarith [ht.2]))
        (fun u hu => (norm_Qf_le h (div_pos hu.1 hr)).trans (le_of_eq (by
          rw [div_pow, hr2]; field_simp)))
      refine (mul_le_mul (k1_le_tenth ht0 ht.2.le) hd (norm_nonneg _) (by positivity)).trans
        (le_of_eq ?_)
      rw [show exp (-(7 / 16) * (T * t) ^ 2) = exp (-(T * t) ^ 2 / 2) * exp ((T * t) ^ 2 / 16) by
        rw [← exp_add]; congr 1; ring]
      field_simp
    -- the Gaussian characteristic function
    have g2 : ∫ t in (0 : ℝ)..1 / 10, φ₂ t ≤ a * (2161 / 10000) := by
      have h1 : ∫ t in (0 : ℝ)..1 / 10, φ₂ t ≤ ∫ t in (0 : ℝ)..1 / 10, exp (-(T * t) ^ 2 / 2) := by
        refine intervalIntegral.integral_mono_on_of_le_Ioo (by norm_num) (i2.mono_set hsub)
          (Continuous.intervalIntegrable (by fun_prop) _ _) fun t ht => ?_
        have ht2 : t ≤ 1 / 2 := by linarith [ht.2]
        refine (le_abs_self _).trans ((b2 t ⟨ht.1, by linarith⟩).trans ?_)
        exact mul_le_of_le_one_left (exp_pos _).le
          ((k2_le_pU ht.1 ht2).trans (pU_le_one ht.1.le ht2))
      refine (h1.trans (gauss_total hT0 (by norm_num))).trans ?_
      rw [div_le_iff₀ hT0, mul_right_comm, haT]; norm_num
    -- the remote range
    have g3 : ∫ t in (1 / 10 : ℝ)..1, φ₃ t ≤ 63 / 20 * E := by
      have h1 : ∫ t in (1 / 10 : ℝ)..1, φ₃ t ≤ ∫ _ in (1 / 10 : ℝ)..1, 7 / 2 * E := by
        refine intervalIntegral.integral_mono_on_of_le_Ioo (by norm_num) (i3.mono_set hsub')
          (by simp) fun t ht => ?_
        refine (le_abs_self _).trans ((b3 t ⟨by linarith [ht.1], ht.2⟩).trans ?_)
        have h2 : k1 t ≤ 7 / 2 := by
          refine (k1_antitone (by norm_num) ht.1.le ht.2).trans
            ((k1_le_tenth (t := 1 / 10) (by norm_num) le_rfl).trans ?_)
          rw [div_le_iff₀ (by positivity)]; linarith [pi_gt_three]
        refine mul_le_mul h2 ?_ (norm_nonneg _) (by norm_num)
        rw [hcf, norm_pow, harg]
        refine (remote_modulus hW h0 hV h n.1 ht).trans (le_of_eq ?_)
        rw [hE, ha, div_pow, hr2]; congr 2; field_simp
      refine h1.trans (le_of_eq ?_)
      rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    -- the Gaussian tail
    have g4 : 1 / π * (exp (-(T * (1 / 10)) ^ 2 / 2) * rT ((T * (1 / 10)) ^ 2 / 2) / 2) ≤
        E / 2 := by
      have hz : (T * (1 / 10)) ^ 2 / 2 = 841 / 5000 / a ^ 2 := by rw [hT]; field_simp; norm_num
      have h1 : exp (-(T * (1 / 10)) ^ 2 / 2) ≤ E := by
        rw [hE, neg_div, hz]
        exact exp_le_exp.2 (neg_le_neg (div_le_div_of_nonneg_right (by norm_num) (sq_nonneg a)))
      have h2 : 1 ≤ 841 / 5000 / a ^ 2 := by rw [le_div_iff₀ (by positivity)]; nlinarith
      rw [← hz] at h2
      generalize (T * (1 / 10)) ^ 2 / 2 = z at h2 ⊢
      have h3 : 0 ≤ rT z := by unfold rT; positivity
      have h4 : rT z ≤ 1 := by
        unfold rT; rw [div_le_one (by positivity)]; nlinarith [sq_nonneg z]
      have h5 : 1 / π ≤ 1 := by rw [div_le_one pi_pos]; linarith [pi_gt_three]
      calc 1 / π * (exp (-(T * (1 / 10)) ^ 2 / 2) * rT z / 2) ≤ 1 * (E * 1 / 2) := by gcongr
        _ = E / 2 := by ring
    -- the sum of the four parts
    have g5 : 105 / 100 / (π * r) ≤ 1 / r * (3343 / 10000) := by
      rw [div_le_iff₀ (by positivity),
        show 1 / r * (3343 / 10000) * (π * r) = 3343 / 10000 * π by field_simp]
      linarith [pi_gt_d4]
    have g6 := mul_le_mul_of_nonneg_right g5 (by positivity : 0 ≤
      thirdMoment μ / 2 * (15315 / 30000) + 1 / (4 * (n.1 : ℝ)) * (526 / 500))
    have g7 : 1 / r * (3343 / 10000) *
        (thirdMoment μ / 2 * (15315 / 30000) + 1 / (4 * (n.1 : ℝ)) * (526 / 500)) ≤
        1 / r * (thirdMoment μ / 2 * (17067 / 100000) + 1 / (4 * n.1) * (3517 / 10000)) := by
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have : 0 ≤ 1 / (4 * (n.1 : ℝ)) := by positivity
      linarith
    linarith
  have hD : |cdf (normalizedLaw μ n) x - normalCDF x| ≤
      1 / r * (thirdMoment μ / 2 * (17067 / 100000) + 1 / (4 * n.1) * (3517 / 10000)) +
        a * (2198 / 10000) :=
    abs_le.2 ⟨by linarith [key (-1) (Or.inr rfl)], by linarith [key 1 (Or.inl rfl)]⟩
  refine hD.trans ?_
  rw [le_div_iff₀ hr]
  have hn4 : 1 / (4 * (n.1 : ℝ)) ≤ 1 / 400 := by
    refine one_div_le_one_div_of_le (by norm_num) ?_
    rw [div_le_iff₀ hr] at ha1
    rw [← hr2]; nlinarith
  have e : (1 / r * (thirdMoment μ / 2 * (17067 / 100000) + 1 / (4 * n.1) * (3517 / 10000)) +
      a * (2198 / 10000)) * r = thirdMoment μ / 2 * (17067 / 100000) +
        1 / (4 * n.1) * (3517 / 10000) + (thirdMoment μ + 1) * (2198 / 10000) := by
    rw [ha]; field_simp
  rw [e]
  linarith

end BerryEsseenWanted.StructuralBound.Internal
