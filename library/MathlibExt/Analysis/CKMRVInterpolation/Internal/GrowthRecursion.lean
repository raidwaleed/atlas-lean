/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.CKMRVInterpolation.Internal.System

/-!
# Moderate growth from the fundamental domain

Let the right-hand side `g` of the functional equations be of moderate growth. A solution `F` which
is bounded, together with its two companions `F(z + 1)` and `third k F`, by a power of the size on
the fundamental domain is bounded by a power of the size everywhere, uniformly in families. For
`|Re z| ≤ 1 / 2` and `Im z ≥ 1 / 2`, at most one inversion and at most one translation by `±1` lead
to the fundamental domain. For `|Re z| ≤ 1 / 2` and `Im z < 1 / 2`, the inversion at least doubles
the imaginary part, so the bound is propagated downwards. In particular the measurable solutions of
`System` can be chosen of moderate growth.
-/

open UpperHalfPlane ModularGroup
open scoped MatrixGroups Modular

namespace MathlibExt.Analysis.CKMRVInterpolation.Internal

public section

private lemma exists_T_zpow_mem_strip (z : ℍ) :
    ∃ n : ℤ, |(T ^ (-n) • z).re| ≤ 1 / 2 ∧ |(n : ℝ)| ≤ |z.re| + 1 / 2 := by
  have h := abs_sub_round z.re
  refine ⟨round z.re, ?_, ?_⟩
  · rw [re_T_zpow_smul]; push_cast; simpa [sub_eq_add_neg] using h
  · have h1 : (round z.re : ℝ) = z.re - (z.re - round z.re) := by ring
    calc |((round z.re : ℤ) : ℝ)| = |z.re - (z.re - round z.re)| := by rw [← h1]
      _ ≤ |z.re| + |z.re - round z.re| := abs_sub _ _
      _ ≤ _ := by gcongr

private lemma T_zpow_neg_smul (z : ℍ) (n : ℤ) : T ^ n • T ^ (-n) • z = z := by
  rw [smul_smul, ← zpow_add, add_neg_cancel, zpow_zero, one_smul]

private lemma im_S_smul (z : ℍ) : (S • z).im = z.im / ‖(z : ℂ)‖ ^ 2 := by
  have : (S • z).im = ((S • z : ℍ) : ℂ).im := rfl
  rw [this, coe_S_smul, Complex.neg_im, Complex.inv_im, ← Complex.normSq_eq_norm_sq]
  simp [neg_div]

private lemma abs_re_S_smul_le (z : ℍ) : |(S • z).re| ≤ ‖(z : ℂ)‖⁻¹ := by
  have : (S • z).re = ((S • z : ℍ) : ℂ).re := rfl
  rw [this]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [coe_S_smul, norm_neg, norm_inv]

private lemma im_le_norm (z : ℍ) : z.im ≤ ‖(z : ℂ)‖ :=
  (le_abs_self _).trans (Complex.abs_im_le_norm _)

section Abstract

variable {ι : Type*} {Ω : Set ℍ} {N : ι → ℍ → ℝ} {κ b m : ℕ} {C : ℝ}

-- From a point with `|Re z| ≤ 1 / 2` and `Im z ≥ 1 / 2`, at most one inversion and at most one
-- translation by `±1` lead to the fundamental domain. So the bound there gives one at these points.
private lemma bound_of_half_le_im (hΩ : ∀ z ∈ Ω, ∀ γ : SL(2, ℤ), γ • z ∈ Ω) (hC : 0 ≤ C)
    (hS : ∀ i, ∀ z ∈ Ω, N i z ≤ ‖(z : ℂ)‖⁻¹ ^ κ * (N i (S • z) + C * size z ^ m))
    (hT : ∀ i, ∀ z ∈ Ω, ∀ n : ℤ,
      N i (T ^ n • z) ≤ C * (1 + |(n : ℝ)|) ^ b * (N i z + size z ^ m))
    (hD : ∀ i, ∀ z ∈ Ω, z ∈ 𝒟 → N i z ≤ C * size z ^ m) :
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ i, ∀ z ∈ Ω, |z.re| ≤ 1 / 2 → 1 / 2 ≤ z.im → N i z ≤ C₁ * size z ^ m := by
  refine ⟨C + 2 ^ κ * (C * 2 ^ b * ((C + 1) * 4 ^ m) + C), by positivity, fun i z hz hre him ↦ ?_⟩
  have hsz := size_pos z
  by_cases h1 : 1 ≤ Complex.normSq z
  · refine (hD i z hz ⟨h1, hre⟩).trans ?_
    gcongr
    have : 0 ≤ 2 ^ κ * (C * 2 ^ b * ((C + 1) * 4 ^ m) + C) := by positivity
    linarith
  push Not at h1
  have hn1 : 1 / 2 ≤ ‖(z : ℂ)‖ := him.trans (im_le_norm z)
  have hn0 : 0 < ‖(z : ℂ)‖ := by linarith
  have hinv : ‖(z : ℂ)‖⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ hn0 two_pos]; linarith
  -- a shift by at most one brings `-1/z` into the fundamental domain
  have key : ∃ n : ℤ, |(n : ℝ)| ≤ 1 ∧ T ^ n • S • z ∈ 𝒟 := by
    have hns : Complex.normSq (z : ℂ) = z.re ^ 2 + z.im ^ 2 := normSq_eq z
    have hpos : 0 < Complex.normSq (z : ℂ) := by rw [hns]; positivity
    have hre' : (S • z).re = -z.re / Complex.normSq z := by
      have : (S • z).re = ((S • z : ℍ) : ℂ).re := rfl
      rw [this, coe_S_smul, Complex.neg_re, Complex.inv_re]
      simp [neg_div]
    have him' : (S • z).im = z.im / Complex.normSq z := by
      rw [im_S_smul, Complex.normSq_eq_norm_sq]
    have hre2 : z.re ^ 2 ≤ 1 / 4 := by nlinarith [abs_le.mp hre]
    obtain ⟨hr1, hr2⟩ := abs_le.mp hre
    by_cases h2 : |(S • z).re| ≤ 1 / 2
    · refine ⟨0, by simp, ?_, by simpa using h2⟩
      rw [zpow_zero, one_smul, normSq_eq, hre', him', div_pow, div_pow, ← add_div,
        le_div_iff₀ (by positivity), one_mul, neg_sq, ← hns]
      nlinarith
    · push Not at h2
      rcases le_or_gt 0 z.re with h3 | h3
      · have h4 : (S • z).re < -(1 / 2) := by
          have h5 : (S • z).re ≤ 0 := by
            rw [hre']; exact div_nonpos_of_nonpos_of_nonneg (by linarith) hpos.le
          rw [abs_of_nonpos h5] at h2; linarith
        refine ⟨1, by simp, ?_, ?_⟩
        · rw [normSq_T_zpow_smul, hre', him', Int.cast_one]
          rw [show -z.re / Complex.normSq (z : ℂ) + 1 =
            (Complex.normSq (z : ℂ) - z.re) / Complex.normSq (z : ℂ) by field_simp; ring,
            div_pow, div_pow, ← add_div, le_div_iff₀ (by positivity), one_mul]
          nlinarith
        · rw [re_T_zpow_smul, Int.cast_one, abs_le]
          constructor
          · rw [hre', show -z.re / Complex.normSq (z : ℂ) + 1 =
              (Complex.normSq (z : ℂ) - z.re) / Complex.normSq (z : ℂ) by field_simp; ring,
              le_div_iff₀ hpos]
            nlinarith
          · linarith
      · have h4 : 1 / 2 < (S • z).re := by
          have h5 : 0 ≤ (S • z).re := by
            rw [hre']; exact div_nonneg (by linarith) hpos.le
          rwa [abs_of_nonneg h5] at h2
        refine ⟨-1, by simp, ?_, ?_⟩
        · rw [normSq_T_zpow_smul, hre', him', Int.cast_neg, Int.cast_one]
          rw [show -z.re / Complex.normSq (z : ℂ) + -1 =
            (-Complex.normSq (z : ℂ) - z.re) / Complex.normSq (z : ℂ) by field_simp; ring,
            div_pow, div_pow, ← add_div, le_div_iff₀ (by positivity), one_mul]
          nlinarith
        · rw [re_T_zpow_smul, Int.cast_neg, Int.cast_one, abs_le]
          constructor
          · linarith
          · rw [hre', show -z.re / Complex.normSq (z : ℂ) + -1 =
              (-Complex.normSq (z : ℂ) - z.re) / Complex.normSq (z : ℂ) by field_simp; ring,
              div_le_iff₀ hpos]
            nlinarith
  obtain ⟨n, hn, hmem⟩ := key
  have hzS : S • z ∈ Ω := hΩ z hz S
  have hzT : T ^ n • S • z ∈ Ω := hΩ _ hzS _
  have hsize : size (T ^ n • S • z) ≤ 4 * size z := by
    refine (size_T_zpow_smul_le _ n).trans ?_
    rw [size_S_smul, mul_comm]
    gcongr
    nlinarith [abs_le.mp hn, sq_abs (n : ℝ), abs_nonneg (n : ℝ)]
  have h5 : N i (S • z) ≤ C * 2 ^ b * ((C + 1) * 4 ^ m) * size z ^ m := by
    have h6 := hT i _ hzT (-n)
    rw [smul_smul, ← zpow_add, neg_add_cancel, zpow_zero, one_smul] at h6
    refine h6.trans ?_
    have h7 := hD i _ hzT hmem
    calc C * (1 + |((-n : ℤ) : ℝ)|) ^ b * (N i (T ^ n • S • z) + size (T ^ n • S • z) ^ m)
        ≤ C * 2 ^ b * (C * (4 * size z) ^ m + (4 * size z) ^ m) := by
          have h8 : size (T ^ n • S • z) ^ m ≤ (4 * size z) ^ m :=
            pow_le_pow_left₀ (size_nonneg _) hsize m
          have h9 : 1 + |((-n : ℤ) : ℝ)| ≤ 2 := by push_cast; rw [abs_neg]; linarith
          have h10 : 0 ≤ size (T ^ n • S • z) ^ m := pow_nonneg (size_nonneg _) m
          have h11 : N i (T ^ n • S • z) + size (T ^ n • S • z) ^ m ≤
              C * (4 * size z) ^ m + (4 * size z) ^ m :=
            add_le_add (h7.trans (by gcongr)) h8
          have h12 : C * (1 + |((-n : ℤ) : ℝ)|) ^ b ≤ C * 2 ^ b := by gcongr
          have h13 : 0 ≤ C * (4 * size z) ^ m + (4 * size z) ^ m := by positivity
          calc _ ≤ C * (1 + |((-n : ℤ) : ℝ)|) ^ b *
                (C * (4 * size z) ^ m + (4 * size z) ^ m) := by gcongr
            _ ≤ _ := by gcongr
      _ = _ := by rw [mul_pow]; ring
  calc N i z ≤ ‖(z : ℂ)‖⁻¹ ^ κ * (N i (S • z) + C * size z ^ m) := hS i z hz
    _ ≤ ‖(z : ℂ)‖⁻¹ ^ κ * (C * 2 ^ b * ((C + 1) * 4 ^ m) * size z ^ m + C * size z ^ m) := by
        gcongr
    _ ≤ 2 ^ κ * (C * 2 ^ b * ((C + 1) * 4 ^ m) * size z ^ m + C * size z ^ m) := by
        gcongr
    _ ≤ _ := by
        have : 0 ≤ C * size z ^ m := by positivity
        nlinarith

-- For `|Re z| ≤ 1 / 2` and `Im z < 1 / 2`, the inversion and an integer translation lead to a point
-- `w` with `|Re w| ≤ 1 / 2` and `Im w = Im z / |z| ^ 2`, which is more than `2 Im z` because
-- `|z| ^ 2 < 1 / 2`. The values at `z` are bounded in terms of those at `w`.
private lemma step_of_im_lt_half (hΩ : ∀ z ∈ Ω, ∀ γ : SL(2, ℤ), γ • z ∈ Ω) (hC : 0 ≤ C)
    (hN : ∀ i z, 0 ≤ N i z)
    (hS : ∀ i, ∀ z ∈ Ω, N i z ≤ ‖(z : ℂ)‖⁻¹ ^ κ * (N i (S • z) + C * size z ^ m))
    (hT : ∀ i, ∀ z ∈ Ω, ∀ n : ℤ,
      N i (T ^ n • z) ≤ C * (1 + |(n : ℝ)|) ^ b * (N i z + size z ^ m)) :
    ∃ C₂ : ℝ, 0 ≤ C₂ ∧ ∀ i, ∀ z ∈ Ω, |z.re| ≤ 1 / 2 → z.im < 1 / 2 →
      ∃ w ∈ Ω, |w.re| ≤ 1 / 2 ∧ w.im = z.im / ‖(z : ℂ)‖ ^ 2 ∧ size w ≤ 2 * z.im⁻¹ ∧
        N i z ≤ C * 3 ^ b * ‖(z : ℂ)‖⁻¹ ^ (κ + b) * N i w + C₂ * z.im⁻¹ ^ (κ + b + m) := by
  refine ⟨C * 3 ^ b * 2 ^ m + C * 2 ^ m, by positivity, fun i z hz hre him ↦ ?_⟩
  set y := z.im with hy
  set r := ‖(z : ℂ)‖ with hr
  have hy0 : 0 < y := z.im_pos
  have hyr : y ≤ r := im_le_norm z
  have hr0 : 0 < r := hy0.trans_le hyr
  have hr2 : r ^ 2 ≤ 1 / 2 := by
    rw [hr, ← Complex.normSq_eq_norm_sq, normSq_eq]
    nlinarith [abs_le.mp hre]
  have hr1 : r ≤ 1 := by nlinarith
  have hyinv : 2 ≤ y⁻¹ := by
    rw [le_inv_comm₀ two_pos hy0]; linarith
  have hrinv : r⁻¹ ≤ y⁻¹ := inv_anti₀ hy0 hyr
  have hrinv1 : 1 ≤ r⁻¹ := (one_le_inv₀ hr0).mpr hr1
  obtain ⟨n, hn1, hn2⟩ := exists_T_zpow_mem_strip (S • z)
  set w := T ^ (-n) • S • z with hw
  have hwim : w.im = y / r ^ 2 := by rw [hw, im_T_zpow_smul, im_S_smul]
  have hwΩ : w ∈ Ω := hΩ _ (hΩ z hz S) _
  have hsw : size w ≤ 2 * y⁻¹ := by
    refine (size_le_of_re hn1).trans ?_
    rw [hwim]
    have h1 : (y / r ^ 2)⁻¹ ≤ 1 / 2 * y⁻¹ := by
      rw [inv_div, div_eq_mul_inv]; gcongr
    have h2 : y / r ^ 2 ≤ y⁻¹ := by
      rw [div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ hy0]
      nlinarith
    nlinarith
  have hsz : size z ≤ 2 * y⁻¹ := by
    refine (size_le_of_re hre).trans ?_
    rw [← hy]; nlinarith
  refine ⟨w, hwΩ, hn1, hwim, hsw, ?_⟩
  have hn3 : 1 + |(n : ℝ)| ≤ 3 * r⁻¹ := by
    have := abs_re_S_smul_le z
    linarith
  have h3 : N i (S • z) ≤ C * (3 * r⁻¹) ^ b * (N i w + (2 * y⁻¹) ^ m) := by
    have h4 := hT i w hwΩ n
    rw [hw, T_zpow_neg_smul] at h4
    refine h4.trans ?_
    have h5 : size w ^ m ≤ (2 * y⁻¹) ^ m := pow_le_pow_left₀ (size_nonneg _) hsw m
    have h6 : 0 ≤ N i w + size w ^ m := add_nonneg (hN i w) (pow_nonneg (size_nonneg _) m)
    calc _ ≤ C * (3 * r⁻¹) ^ b * (N i w + size w ^ m) := by gcongr
      _ ≤ _ := by gcongr
  have h7 : N i z ≤ r⁻¹ ^ κ * (N i (S • z) + C * (2 * y⁻¹) ^ m) := by
    refine (hS i z hz).trans ?_
    have h5 : size z ^ m ≤ (2 * y⁻¹) ^ m := pow_le_pow_left₀ (size_nonneg _) hsz m
    gcongr
  have h8 : r⁻¹ ^ (κ + b) ≤ y⁻¹ ^ (κ + b) := pow_le_pow_left₀ (by positivity) hrinv _
  have h9 : r⁻¹ ^ κ ≤ y⁻¹ ^ (κ + b) := by
    calc r⁻¹ ^ κ ≤ r⁻¹ ^ (κ + b) := pow_le_pow_right₀ hrinv1 (Nat.le_add_right _ _)
      _ ≤ _ := h8
  calc N i z ≤ r⁻¹ ^ κ * (C * (3 * r⁻¹) ^ b * (N i w + (2 * y⁻¹) ^ m) + C * (2 * y⁻¹) ^ m) := by
        refine h7.trans ?_
        gcongr
    _ = C * 3 ^ b * r⁻¹ ^ (κ + b) * N i w + C * 3 ^ b * 2 ^ m * (r⁻¹ ^ (κ + b) * y⁻¹ ^ m) +
        C * 2 ^ m * (r⁻¹ ^ κ * y⁻¹ ^ m) := by
        simp only [mul_pow, pow_add]; ring
    _ ≤ C * 3 ^ b * r⁻¹ ^ (κ + b) * N i w +
        C * 3 ^ b * 2 ^ m * (y⁻¹ ^ (κ + b) * y⁻¹ ^ m) +
        C * 2 ^ m * (y⁻¹ ^ (κ + b) * y⁻¹ ^ m) := by gcongr
    _ = _ := by rw [pow_add y⁻¹ (κ + b) m]; ring

-- Let `Ω` be invariant under the modular group. If a family of nonnegative functions on `Ω` is
-- bounded by a power of the size on the fundamental domain and if, in the way stated, its values at
-- `z` are controlled by those at `-1/z` and its values at `z + n` by those at `z`, then it is
-- bounded by a power of the size on `Ω`, uniformly in the family.
theorem growth_of_steps (hΩ : ∀ z ∈ Ω, ∀ γ : SL(2, ℤ), γ • z ∈ Ω) (hC : 0 ≤ C)
    (hN : ∀ i z, 0 ≤ N i z)
    (hS : ∀ i, ∀ z ∈ Ω, N i z ≤ ‖(z : ℂ)‖⁻¹ ^ κ * (N i (S • z) + C * size z ^ m))
    (hT : ∀ i, ∀ z ∈ Ω, ∀ n : ℤ,
      N i (T ^ n • z) ≤ C * (1 + |(n : ℝ)|) ^ b * (N i z + size z ^ m))
    (hD : ∀ i, ∀ z ∈ Ω, z ∈ 𝒟 → N i z ≤ C * size z ^ m) :
    ∃ C' : ℝ, ∃ m' : ℕ, ∀ i, ∀ z ∈ Ω, N i z ≤ C' * size z ^ m' := by
  obtain ⟨C₁, hC₁, h1⟩ := bound_of_half_le_im hΩ hC hS hT hD
  obtain ⟨C₂, hC₂, h2⟩ := step_of_im_lt_half hΩ hC hN hS hT
  -- the exponent for small imaginary part
  obtain ⟨A₂, hA₂⟩ : ∃ A₂ : ℕ, C * 3 ^ b * (1 / 2) ^ A₂ ≤ 1 / 2 := by
    obtain ⟨A₂, h⟩ := exists_nat_gt (2 * (C * 3 ^ b))
    refine ⟨A₂, ?_⟩
    have h3 : (A₂ : ℝ) ≤ 2 ^ A₂ := by exact_mod_cast Nat.lt_two_pow_self.le
    have h4 : (0 : ℝ) < 2 ^ A₂ := by positivity
    rw [one_div, inv_pow, ← div_eq_mul_inv, div_le_iff₀ h4]
    linarith
  set A := κ + b + A₂ + m with hA
  set M := 2 * (C₂ + C * 3 ^ b * C₁ * 2 ^ m) with hM
  have hM0 : 0 ≤ M := by positivity
  have h3 : ∀ j : ℕ, ∀ i, ∀ z ∈ Ω, |z.re| ≤ 1 / 2 → z.im < 1 / 2 → (1 / 2) ^ (j + 1) ≤ z.im →
      N i z ≤ M * z.im⁻¹ ^ A := by
    intro j
    induction j with
    | zero => intro i z _ _ h4 h5; norm_num at h5; linarith
    | succ j ih =>
      intro i z hz hre him hj
      obtain ⟨w, hwΩ, hwre, hwim, hws, hwN⟩ := h2 i z hz hre him
      set y := z.im with hy
      set r := ‖(z : ℂ)‖ with hr
      have hy0 : 0 < y := z.im_pos
      have hyr : y ≤ r := im_le_norm z
      have hr0 : 0 < r := hy0.trans_le hyr
      have hr2 : r ^ 2 ≤ 1 / 2 := by
        rw [hr, ← Complex.normSq_eq_norm_sq, normSq_eq]
        nlinarith [abs_le.mp hre]
      have hr1 : r ≤ 1 := by nlinarith
      have hyinv : 1 ≤ y⁻¹ := (one_le_inv₀ hy0).mpr (by linarith)
      have hrinv : r⁻¹ ≤ y⁻¹ := inv_anti₀ hy0 hyr
      have h6 : y⁻¹ ^ (κ + b + m) ≤ y⁻¹ ^ A := pow_le_pow_right₀ hyinv (by omega)
      rcases lt_or_ge w.im (1 / 2) with h5 | h5
      · have h7 : (1 / 2) ^ (j + 1) ≤ w.im := by
          rw [hwim, le_div_iff₀ (by positivity)]
          rw [pow_succ] at hj
          have : (0 : ℝ) < (1 / 2) ^ (j + 1) := by positivity
          nlinarith
        have h8 := ih i w hwΩ hwre h5 h7
        have h9 : C * 3 ^ b * r⁻¹ ^ (κ + b) * N i w ≤ 1 / 2 * M * y⁻¹ ^ A := by
          have h10 : w.im⁻¹ ^ A = (r ^ (κ + b) * r ^ (κ + b)) * (r ^ 2) ^ (A₂ + m) * y⁻¹ ^ A := by
            rw [hwim, inv_div, div_eq_mul_inv, mul_pow, hA]
            congr 1
            simp only [← pow_mul, ← pow_add]
            congr 1; ring
          have h11 : r⁻¹ ^ (κ + b) * (r ^ (κ + b) * r ^ (κ + b)) ≤ 1 := by
            rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hr0.ne', one_pow, one_mul]
            exact pow_le_one₀ hr0.le hr1
          have h12 : (r ^ 2) ^ (A₂ + m) ≤ (1 / 2) ^ A₂ := by
            calc (r ^ 2) ^ (A₂ + m) ≤ (1 / 2) ^ (A₂ + m) := pow_le_pow_left₀ (by positivity) hr2 _
              _ ≤ _ := pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_add_right _ _)
          calc C * 3 ^ b * r⁻¹ ^ (κ + b) * N i w
              ≤ C * 3 ^ b * r⁻¹ ^ (κ + b) * (M * w.im⁻¹ ^ A) := by gcongr
            _ = C * 3 ^ b * ((r⁻¹ ^ (κ + b) * (r ^ (κ + b) * r ^ (κ + b))) *
                (r ^ 2) ^ (A₂ + m)) * (M * y⁻¹ ^ A) := by rw [h10]; ring
            _ ≤ C * 3 ^ b * (1 * (1 / 2) ^ A₂) * (M * y⁻¹ ^ A) := by gcongr
            _ ≤ 1 / 2 * (M * y⁻¹ ^ A) := by rw [one_mul]; gcongr
            _ = _ := by ring
        have h13 : C₂ * y⁻¹ ^ (κ + b + m) ≤ 1 / 2 * M * y⁻¹ ^ A := by
          have : C₂ ≤ 1 / 2 * M := by
            rw [hM]
            have : 0 ≤ C * 3 ^ b * C₁ * 2 ^ m := by positivity
            linarith
          gcongr
        linarith
      · have h8 := h1 i w hwΩ hwre h5
        have h9 : C * 3 ^ b * r⁻¹ ^ (κ + b) * N i w ≤
            C * 3 ^ b * C₁ * 2 ^ m * y⁻¹ ^ (κ + b + m) := by
          have h10 : size w ^ m ≤ (2 * y⁻¹) ^ m := pow_le_pow_left₀ (size_nonneg _) hws m
          calc C * 3 ^ b * r⁻¹ ^ (κ + b) * N i w
              ≤ C * 3 ^ b * y⁻¹ ^ (κ + b) * (C₁ * (2 * y⁻¹) ^ m) := by
                have : N i w ≤ C₁ * (2 * y⁻¹) ^ m := h8.trans (by gcongr)
                have h0 := hN i w
                gcongr
            _ = _ := by rw [mul_pow, pow_add y⁻¹ (κ + b) m]; ring
        have h11 : (C₂ + C * 3 ^ b * C₁ * 2 ^ m) * y⁻¹ ^ (κ + b + m) ≤ M * y⁻¹ ^ A := by
          have : C₂ + C * 3 ^ b * C₁ * 2 ^ m ≤ M := by
            rw [hM]
            have : 0 ≤ C₂ + C * 3 ^ b * C₁ * 2 ^ m := by positivity
            linarith
          gcongr
        linarith
  -- the strip
  have h4 : ∀ i, ∀ z ∈ Ω, |z.re| ≤ 1 / 2 → N i z ≤ (C₁ + M) * size z ^ (m + A) := by
    intro i z hz hre
    have hs1 := one_le_size z
    rcases lt_or_ge z.im (1 / 2) with h5 | h5
    · obtain ⟨j, hj⟩ : ∃ j : ℕ, (1 / 2 : ℝ) ^ j ≤ z.im := by
        obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one z.im_pos (by norm_num : (1 / 2 : ℝ) < 1)
        exact ⟨j, hj.le⟩
      have hj' : (1 / 2 : ℝ) ^ (j + 1) ≤ z.im :=
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ j)).trans hj
      refine (h3 j i z hz hre h5 hj').trans ?_
      calc M * z.im⁻¹ ^ A ≤ M * size z ^ A := by
            gcongr
            exact inv_im_le_size z
        _ ≤ (C₁ + M) * size z ^ (m + A) := by
            have h6 : size z ^ A ≤ size z ^ (m + A) := size_pow_le_size_pow z (by omega)
            have h7 : 0 ≤ size z ^ (m + A) := pow_nonneg (size_nonneg z) _
            nlinarith
    · refine (h1 i z hz hre h5).trans ?_
      have h6 : size z ^ m ≤ size z ^ (m + A) := size_pow_le_size_pow z (by omega)
      have h7 : 0 ≤ size z ^ (m + A) := pow_nonneg (size_nonneg z) _
      nlinarith
  refine ⟨C * 2 ^ b * ((C₁ + M) * 3 ^ (m + A) + 3 ^ m), b + (m + A), fun i z hz ↦ ?_⟩
  obtain ⟨n, hn1, hn2⟩ := exists_T_zpow_mem_strip z
  set w := T ^ (-n) • z with hw
  have hwΩ : w ∈ Ω := hΩ z hz _
  have hsz := two_le_size z
  have hsw : size w ≤ 3 * size z := by
    refine (size_le_of_re hn1).trans ?_
    rw [hw, im_T_zpow_smul]
    linarith [inv_im_le_size z, im_le_size z]
  have hn3 : 1 + |(n : ℝ)| ≤ 2 * size z := by linarith [abs_re_le_size z]
  have h5 := hT i w hwΩ n
  rw [hw, T_zpow_neg_smul] at h5
  refine h5.trans ?_
  rw [← hw]
  have h6 : size w ^ m ≤ (3 * size z) ^ m := pow_le_pow_left₀ (size_nonneg _) hsw m
  have h7 : size w ^ (m + A) ≤ (3 * size z) ^ (m + A) := pow_le_pow_left₀ (size_nonneg _) hsw _
  have h8 : size z ^ m ≤ size z ^ (m + A) := size_pow_le_size_pow z (by omega)
  calc C * (1 + |(n : ℝ)|) ^ b * (N i w + size w ^ m)
      ≤ C * (2 * size z) ^ b * ((C₁ + M) * (3 * size z) ^ (m + A) + (3 * size z) ^ m) := by
        have h9 : N i w ≤ (C₁ + M) * (3 * size z) ^ (m + A) :=
          (h4 i w hwΩ hn1).trans (by gcongr)
        have h10 := hN i w
        have h11 : 0 ≤ size w ^ m := pow_nonneg (size_nonneg w) m
        have h12 := size_nonneg z
        gcongr
    _ = C * 2 ^ b * size z ^ b * ((C₁ + M) * 3 ^ (m + A) * size z ^ (m + A) +
        3 ^ m * size z ^ m) := by simp only [mul_pow]; ring
    _ ≤ C * 2 ^ b * size z ^ b * ((C₁ + M) * 3 ^ (m + A) * size z ^ (m + A) +
        3 ^ m * size z ^ (m + A)) := by
        have h12 := size_nonneg z
        gcongr
    _ = _ := by rw [pow_add (size z) b]; ring

end Abstract

section Solutions

variable {ι : Type*} {Ω : Set ℍ} {k : ℕ} {ε : ℂ} {g F : ι → ℍ → ℂ}

private lemma norm_eq_one (hε : ε ^ 2 = 1) : ‖ε‖ = 1 := by
  have h : ‖ε‖ ^ 2 = 1 := by rw [← norm_pow, hε, norm_one]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg ε) two_ne_zero).mp h

-- If the family `g` is moderate, then so is the term `thirdDefect` attached to it.
lemma UMod.thirdDefect (hg : UMod g) (k : ℕ) (ε : ℂ) :
    UMod fun i ↦ Internal.thirdDefect k ε (g i) := by
  have h1 : UMod fun i z ↦ g i (T⁻¹ • S • z) := by
    have := (hg.comp_T_zpow (-1)).comp_S
    simpa only [zpow_neg, zpow_one] using this
  exact ((UMod.inv_coe_pow k).mul h1).sub (hg.const_mul (2 * ε))

-- The values of a solution along the integer translates of a point.
private lemma sol_T_zpow (hΩ : ∀ z ∈ Ω, ∀ γ : SL(2, ℤ), γ • z ∈ Ω) {F g : ℍ → ℂ}
    (hF : ∀ z ∈ Ω, SolAt k ε g F z) {z : ℍ} (hz : z ∈ Ω) (n : ℤ) :
    F (T ^ n • z) = F z + n * (F (T • z) - F z) ∧
      F (T • T ^ n • z) = F z + (n + 1) * (F (T • z) - F z) := by
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih =>
    have h1 : T ^ ((n : ℤ) + 1) • z = T • T ^ (n : ℤ) • z := by
      rw [add_comm, zpow_add, zpow_one, mul_smul]
    have h2 := (hF _ (hΩ z hz (T ^ (n : ℤ)))).shift
    rw [h1]
    refine ⟨by rw [ih.2]; push_cast; ring, ?_⟩
    rw [ih.1, ih.2] at h2
    push_cast at h2 ⊢
    linear_combination h2
  | pred n ih =>
    have h1 : T • T ^ (-(n : ℤ) - 1) • z = T ^ (-(n : ℤ)) • z := by
      rw [smul_smul, ← zpow_one_add]; congr 2; ring
    have h2 := (hF _ (hΩ z hz (T ^ (-(n : ℤ) - 1)))).shift
    rw [h1] at h2 ⊢
    rw [ih.1, ih.2] at h2
    refine ⟨?_, by rw [ih.1]; push_cast; ring⟩
    push_cast at h2 ⊢
    linear_combination h2

private lemma norm_third_T_zpow_le (hΩ : ∀ z ∈ Ω, ∀ γ : SL(2, ℤ), γ • z ∈ Ω) (hk : Even k)
    (hε : ε ^ 2 = 1) {F g : ℍ → ℂ} (hF : ∀ z ∈ Ω, SolAt k ε g F z) {z : ℍ} (hz : z ∈ Ω)
    {L : ℕ} {B : ℝ}
    (hB : ∀ n : ℤ, |n| ≤ L → 2 * ‖F (T ^ n • z)‖ + ‖thirdDefect k ε g (T ^ n • z)‖ ≤ B) (n : ℤ)
    (hn : |n| ≤ L) : ‖third k F (T ^ n • z)‖ ≤ ‖third k F z‖ + |(n : ℝ)| * B := by
  have hrel : ∀ n : ℤ, third k F (T ^ (n + 1) • z) = 2 * F (T ^ n • z) +
      ε * third k F (T ^ n • z) + thirdDefect k ε g (T ^ n • z) := by
    intro n
    have h1 : T ^ (n + 1) • z = T • T ^ n • z := by
      rw [add_comm, zpow_add, zpow_one, mul_smul]
    rw [h1]
    exact third_T_smul hk hε _ (hF _ (hΩ _ (hΩ _ (hΩ z hz _) _) _)) (hF _ (hΩ z hz _))
  have hε1 := norm_eq_one hε
  have hstep : ∀ n : ℤ, |n| ≤ L → ‖third k F (T ^ (n + 1) • z)‖ ≤ ‖third k F (T ^ n • z)‖ + B ∧
      ‖third k F (T ^ n • z)‖ ≤ ‖third k F (T ^ (n + 1) • z)‖ + B := by
    intro n hn
    have h1 := hB n hn
    have h2 := hrel n
    constructor
    · rw [h2]
      calc _ ≤ ‖2 * F (T ^ n • z)‖ + ‖ε * third k F (T ^ n • z)‖ +
            ‖thirdDefect k ε g (T ^ n • z)‖ := norm_add₃_le
        _ ≤ _ := by rw [norm_mul, norm_mul, hε1, one_mul, Complex.norm_ofNat]; linarith
    · have h3 : ε * third k F (T ^ n • z) = third k F (T ^ (n + 1) • z) - 2 * F (T ^ n • z) -
          thirdDefect k ε g (T ^ n • z) := by rw [h2]; ring
      calc ‖third k F (T ^ n • z)‖ = ‖ε * third k F (T ^ n • z)‖ := by
            rw [norm_mul, hε1, one_mul]
        _ ≤ ‖third k F (T ^ (n + 1) • z)‖ + ‖2 * F (T ^ n • z)‖ +
            ‖thirdDefect k ε g (T ^ n • z)‖ := by
            rw [h3]
            exact (norm_sub_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)
        _ ≤ _ := by rw [norm_mul, Complex.norm_ofNat]; linarith
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih =>
    have h1 : |(n : ℤ)| ≤ L := by
      rw [abs_of_nonneg (by positivity)] at hn ⊢; omega
    have h2 := (hstep n h1).1
    have h3 := ih h1
    push_cast at h3 ⊢
    rw [abs_of_nonneg (by positivity)] at h3 ⊢
    linarith
  | pred n ih =>
    have h0 : |(-(n : ℤ) - 1)| = n + 1 := by rw [abs_of_nonpos (by omega)]; ring
    have h1 : |(-(n : ℤ))| ≤ L := by rw [abs_neg, abs_of_nonneg (by positivity)]; omega
    have h2 := (hstep (-(n : ℤ) - 1) hn).2
    rw [sub_add_cancel] at h2
    have h3 := ih h1
    have h4 : |((-(n : ℤ) - 1 : ℤ) : ℝ)| = n + 1 := by
      exact_mod_cast congrArg (Int.cast (R := ℝ)) h0
    have h5 : |((-(n : ℤ) : ℤ) : ℝ)| = n := by push_cast; rw [abs_neg]; simp
    rw [h4]
    rw [h5] at h3
    linarith

-- Let `Ω` be invariant under the modular group, `k` even and `ε ^ 2 = 1`, and let the `F i` solve
-- the functional equations at the points of `Ω`, with a moderate family `g` of right-hand sides.
-- If, at the points of `Ω` in the fundamental domain, the `F i` and their companions `F i (z + 1)`
-- and `third k (F i)` are bounded by one constant times one power of the size, then so are the
-- `F i` on all of `Ω`, with another constant and another power.
theorem exists_bound_of_solAt (hΩ : ∀ z ∈ Ω, ∀ γ : SL(2, ℤ), γ • z ∈ Ω) (hk : Even k)
    (hε : ε ^ 2 = 1) (hg : UMod g) (hF : ∀ i, ∀ z ∈ Ω, SolAt k ε (g i) (F i) z) {C : ℝ} {m : ℕ}
    (hD : ∀ i, ∀ z ∈ Ω, z ∈ 𝒟 → ‖F i z‖ ≤ C * size z ^ m ∧ ‖F i (T • z)‖ ≤ C * size z ^ m ∧
      ‖third k (F i) z‖ ≤ C * size z ^ m) :
    ∃ C' : ℝ, ∃ m' : ℕ, ∀ i, ∀ z ∈ Ω, ‖F i z‖ ≤ C' * size z ^ m' := by
  obtain ⟨Cg, hCg, mg, hgb⟩ := hg.exists_nonneg
  obtain ⟨Cd, hCd, md, hdb⟩ := (hg.thirdDefect k ε).exists_nonneg
  have hε1 := norm_eq_one hε
  set N : ι → ℍ → ℝ := fun i z ↦ ‖F i z‖ + ‖F i (T • z)‖ + ‖third k (F i) z‖ with hN
  have hN0 : ∀ i z, 0 ≤ N i z := fun i z ↦ by positivity
  set m₀ := mg + md + m with hm₀
  set C₀ := 3 * |C| + Cg + (6 + Cd * 2 ^ md) with hC₀
  have hC₀0 : 0 ≤ C₀ := by positivity
  have hle : ∀ (z : ℍ) {n : ℕ} {c : ℝ}, 0 ≤ c → n ≤ m₀ → c ≤ C₀ →
      c * size z ^ n ≤ C₀ * size z ^ m₀ := by
    intro z n c hc hn hcC
    have h1 := size_pow_le_size_pow z hn
    have h2 := pow_nonneg (size_nonneg z) n
    exact mul_le_mul hcC h1 h2 hC₀0
  have key := growth_of_steps (N := N) (κ := k) (b := 2 * md + 2) (m := m₀) (C := C₀) hΩ hC₀0 hN0
    ?_ ?_ ?_
  · obtain ⟨C', m', h⟩ := key
    refine ⟨C', m', fun i z hz ↦ le_trans ?_ (h i z hz)⟩
    simp only [hN]
    have h1 := norm_nonneg (F i (T • z))
    have h2 := norm_nonneg (third k (F i) z)
    linarith
  · -- the inversion
    intro i z hz
    have hz0 : (z : ℂ) ≠ 0 := ne_zero z
    have h1 : F i z = ((z : ℂ) ^ k)⁻¹ * (g i (S • z) - ε * F i (S • z)) := by
      have := (hF i _ (hΩ z hz S)).inv
      rwa [S_smul_S_smul, coe_pow_S hk] at this
    have h2 : F i (T • z) = ((z : ℂ) ^ k)⁻¹ * third k (F i) (S • z) := by
      rw [third_S_smul hk, inv_mul_cancel_left₀ (pow_ne_zero k hz0)]
    have h3 : third k (F i) z = ((z : ℂ) ^ k)⁻¹ * F i (T • S • z) := rfl
    have hr : ‖((z : ℂ) ^ k)⁻¹‖ = ‖(z : ℂ)‖⁻¹ ^ k := by rw [norm_inv, norm_pow, inv_pow]
    have h4 : ‖F i z‖ ≤ ‖(z : ℂ)‖⁻¹ ^ k * (C₀ * size z ^ m₀ + ‖F i (S • z)‖) := by
      rw [h1, norm_mul, hr]
      gcongr
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, hε1, one_mul]
      gcongr
      refine (hgb i _).trans ?_
      rw [size_S_smul]
      exact hle z hCg (by omega) (by rw [hC₀]; have : 0 ≤ Cd * 2 ^ md := by positivity
                                     linarith [abs_nonneg C])
    have h5 : ‖F i (T • z)‖ = ‖(z : ℂ)‖⁻¹ ^ k * ‖third k (F i) (S • z)‖ := by rw [h2, norm_mul, hr]
    have h6 : ‖third k (F i) z‖ = ‖(z : ℂ)‖⁻¹ ^ k * ‖F i (T • S • z)‖ := by rw [h3, norm_mul, hr]
    simp only [hN]
    rw [h5, h6]
    linarith
  · -- the shifts
    intro i z hz n
    set a := |(n : ℝ)| with ha
    have ha0 : 0 ≤ a := abs_nonneg _
    have hv : ∀ j : ℤ, |j| ≤ n.natAbs → ‖F i (T ^ j • z)‖ ≤ (1 + a) * N i z ∧
        ‖F i (T • T ^ j • z)‖ ≤ (2 + a) * N i z := by
      intro j hj
      obtain ⟨h1, h2⟩ := sol_T_zpow hΩ (hF i) hz j
      have h3 : |(j : ℝ)| ≤ a := by
        rw [ha]
        have : |j| ≤ |n| := by rwa [Int.natCast_natAbs] at hj
        exact_mod_cast this
      have h4 : ‖(j : ℂ)‖ ≤ a := by rwa [Complex.norm_intCast]
      have h5 := norm_nonneg (F i z)
      have h6 := norm_nonneg (F i (T • z))
      have h7 := norm_nonneg (third k (F i) z)
      constructor
      · rw [h1]
        calc _ ≤ ‖F i z‖ + ‖(j : ℂ)‖ * (‖F i (T • z)‖ + ‖F i z‖) := by
              refine (norm_add_le _ _).trans ?_
              rw [norm_mul]
              gcongr
              exact norm_sub_le _ _
          _ ≤ ‖F i z‖ + a * (‖F i (T • z)‖ + ‖F i z‖) := by gcongr
          _ ≤ _ := by simp only [hN]; nlinarith
      · rw [h2]
        have h8 : ‖(j : ℂ) + 1‖ ≤ a + 1 :=
          (norm_add_le _ _).trans (by rw [norm_one]; gcongr)
        calc _ ≤ ‖F i z‖ + ‖(j : ℂ) + 1‖ * (‖F i (T • z)‖ + ‖F i z‖) := by
              refine (norm_add_le _ _).trans ?_
              rw [norm_mul]
              gcongr
              exact norm_sub_le _ _
          _ ≤ ‖F i z‖ + (a + 1) * (‖F i (T • z)‖ + ‖F i z‖) := by gcongr
          _ ≤ _ := by simp only [hN]; nlinarith
    have hsz := size_nonneg z
    have hd : ∀ j : ℤ, |j| ≤ n.natAbs → ‖thirdDefect k ε (g i) (T ^ j • z)‖ ≤
        Cd * 2 ^ md * (1 + a) ^ (2 * md) * size z ^ md := by
      intro j hj
      have h3 : |(j : ℝ)| ≤ a := by
        rw [ha]
        have : |j| ≤ |n| := by rwa [Int.natCast_natAbs] at hj
        exact_mod_cast this
      have h4 : size (T ^ j • z) ≤ size z * (2 * (1 + a) ^ 2) := by
        refine (size_T_zpow_smul_le z j).trans ?_
        gcongr
        nlinarith [sq_abs (j : ℝ), abs_nonneg (j : ℝ)]
      calc _ ≤ Cd * size (T ^ j • z) ^ md := hdb i _
        _ ≤ Cd * (size z * (2 * (1 + a) ^ 2)) ^ md := by
            gcongr
            exact size_nonneg _
        _ = _ := by rw [mul_pow, mul_pow, ← pow_mul]; ring
    set B := 2 * ((1 + a) * N i z) + Cd * 2 ^ md * (1 + a) ^ (2 * md) * size z ^ md with hB
    have hthird : ‖third k (F i) (T ^ n • z)‖ ≤ ‖third k (F i) z‖ + a * B := by
      refine norm_third_T_zpow_le hΩ hk hε (hF i) hz (L := n.natAbs) (fun j hj ↦ ?_) n
        (by rw [Int.natCast_natAbs])
      have h1 := (hv j hj).1
      have h2 := hd j hj
      rw [hB]; linarith
    have h1 := hv n (by rw [Int.natCast_natAbs])
    have hNz := hN0 i z
    have h2 : ‖third k (F i) z‖ ≤ N i z := by
      simp only [hN]
      have h5 := norm_nonneg (F i z)
      have h6 := norm_nonneg (F i (T • z))
      linarith
    have hp : (1 + a) ^ 2 ≤ (1 + a) ^ (2 * md + 2) := pow_le_pow_right₀ (by linarith) (by omega)
    have hp1 : 1 + a ≤ (1 + a) ^ 2 := by nlinarith
    have hp2 : a * (1 + a) ^ (2 * md) ≤ (1 + a) ^ (2 * md + 2) := by
      rw [pow_add]
      have : 0 ≤ (1 + a) ^ (2 * md) := by positivity
      nlinarith
    have hs : size z ^ md ≤ size z ^ m₀ := size_pow_le_size_pow z (by omega)
    have hs0 : 0 ≤ size z ^ md := pow_nonneg hsz _
    calc N i (T ^ n • z) = ‖F i (T ^ n • z)‖ + ‖F i (T • T ^ n • z)‖ +
          ‖third k (F i) (T ^ n • z)‖ := rfl
      _ ≤ (1 + a) * N i z + (2 + a) * N i z + (N i z + a * B) := by linarith [h1.1, h1.2]
      _ ≤ 6 * (1 + a) ^ (2 * md + 2) * N i z +
          Cd * 2 ^ md * (1 + a) ^ (2 * md + 2) * size z ^ md := by
          rw [hB]
          have h7 : (4 + 2 * a + 2 * (a * (1 + a))) * N i z ≤
              6 * (1 + a) ^ (2 * md + 2) * N i z := by
            gcongr
            nlinarith
          have h8 : Cd * 2 ^ md * (a * (1 + a) ^ (2 * md)) * size z ^ md ≤
              Cd * 2 ^ md * (1 + a) ^ (2 * md + 2) * size z ^ md := by gcongr
          linarith
      _ ≤ C₀ * (1 + a) ^ (2 * md + 2) * N i z +
          C₀ * (1 + a) ^ (2 * md + 2) * size z ^ m₀ := by
          have h9 : 0 ≤ Cd * 2 ^ md := by positivity
          have h10 : 6 ≤ C₀ := by rw [hC₀]; linarith [abs_nonneg C]
          have h11 : Cd * 2 ^ md ≤ C₀ := by rw [hC₀]; linarith [abs_nonneg C]
          gcongr
      _ = _ := by ring
  · -- the fundamental domain
    intro i z hz hzD
    obtain ⟨h1, h2, h3⟩ := hD i z hz hzD
    have h4 : C * size z ^ m ≤ |C| * size z ^ m := by
      gcongr
      · exact pow_nonneg (size_nonneg z) m
      · exact le_abs_self C
    have h5 : N i z ≤ 3 * |C| * size z ^ m := by simp only [hN]; linarith
    refine h5.trans (hle z (by positivity) (by omega) ?_)
    rw [hC₀]
    have : 0 ≤ Cd * 2 ^ md := by positivity
    linarith

end Solutions

-- Let `k` be even and `ε ^ 2 = 1`, and let the right-hand sides `g i` form a moderate family of
-- measurable functions compatible with the inversion. Then there is a moderate family of measurable
-- functions `F i` which satisfy the functional equations at almost every point.
theorem exists_umod_measurable_solution {ι : Type*} {k : ℕ} {ε : ℂ} (hk : Even k)
    (hε : ε ^ 2 = 1) {g : ι → ℍ → ℂ} (hm : ∀ i, Measurable (g i)) (hc : ∀ i, Compat k ε (g i))
    (hg : UMod g) :
    ∃ F : ι → ℍ → ℂ, (∀ i, Measurable (F i)) ∧ UMod F ∧ ∀ i, ∀ᵐ z, SolAt k ε (g i) (F i) z := by
  choose F hF hsol hzero using fun i ↦ exists_measurable_solution hk hε (hm i) (hc i)
  have hΩ : ∀ z ∈ generic, ∀ γ : SL(2, ℤ), γ • z ∈ generic := fun z hz γ ↦ smul_mem_generic hz γ
  obtain ⟨C, m, h⟩ := exists_bound_of_solAt (C := 0) (m := 0) hΩ hk hε hg hsol (by
    intro i z hz hzD
    obtain ⟨h1, h2, h3⟩ := hzero i z (mem_fdo_of_mem_generic hz hzD)
    rw [h1, h2, third, h3]; simp)
  refine ⟨fun i ↦ generic.indicator (F i), fun i ↦ (hF i).indicator measurableSet_generic,
    ⟨|C|, m, fun i z ↦ ?_⟩, fun i ↦ ?_⟩
  · change ‖generic.indicator (F i) z‖ ≤ _
    by_cases hz : z ∈ generic
    · rw [Set.indicator_of_mem hz]
      refine (h i z hz).trans ?_
      gcongr
      · exact pow_nonneg (size_nonneg z) m
      · exact le_abs_self C
    · rw [Set.indicator_of_notMem hz, norm_zero]
      exact mul_nonneg (abs_nonneg C) (pow_nonneg (size_nonneg z) m)
  · filter_upwards [ae_mem_generic] with z hz
    have h1 := hsol i z hz
    constructor
    · rw [Set.indicator_of_mem (hΩ _ (hΩ z hz T) T), Set.indicator_of_mem (hΩ z hz T),
        Set.indicator_of_mem hz]
      exact h1.shift
    · rw [Set.indicator_of_mem (hΩ z hz S), Set.indicator_of_mem hz]
      exact h1.inv

end

end MathlibExt.Analysis.CKMRVInterpolation.Internal
