/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.InnerProductSpace.NumericalRadius
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Numerical radius of a rank-one operator and its maximizing vectors

Let `a b : H` in a complex inner product space and `T = InnerProductSpace.rankOne ℂ a b`, so that
`T x = ⟪b, x⟫ • a`. With `w` the numerical radius of
`MathlibExt.Analysis.InnerProductSpace.NumericalRadius`, `u = ‖a‖⁻¹ • a`, `v = ‖b‖⁻¹ • b` and
`c = ‖⟪u, v⟫‖`:

* `numericalRadius_rankOne` : `w(T) = (‖a‖ * ‖b‖ + ‖⟪a, b⟫‖) / 2`.
* `existsUnique_phase` : for `c > 0` there is exactly one unimodular `ζ` with `⟪u, ζ • v⟫ = c`.
* `maximizers_rankOne_of_pos` : for `c > 0` the unit vectors attaining `w(T)` are exactly the
  unimodular multiples of `(u + ζ • v) / √(2(1 + c))`.
* `maximizers_rankOne_of_eq_zero` : for `a, b ≠ 0` and `c = 0` they are exactly
  `(η • u + θ • v) / √2` with `η, θ` unimodular.
* `norm_rankOne_eq_two_mul_numericalRadius_iff` : `‖T‖ = 2 * w(T) ↔ T * T = 0`.
* `exists_rankOne_norm_eq_two_mul_numericalRadius` : a nonzero example on `ℂ²`.

The key estimate, for unit vectors `u`, `v` with `⟪u, v⟫ = c ≥ 0` real (applied with `ζ • v` in
place of `v`) and a unit vector `x`,
applies the Cauchy–Schwarz inequality to `u - v` and the residual
`(2 + 2c) • x - ⟪u + v, x⟫ • (u + v)`, which is orthogonal to `u + v`.
-/

public section

open scoped InnerProductSpace ComplexConjugate
open MathlibExt.Analysis.InnerProductSpace.NumericalRadius InnerProductSpace

namespace MathlibExt.Analysis.InnerProductSpace.RankOneNumericalRadius

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private lemma inner_self_c (u : H) : ⟪u, u⟫_ℂ = ((‖u‖ ^ 2 : ℝ) : ℂ) := by
  rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl

private lemma re_ofReal (c : ℝ) : RCLike.re (c : ℂ) = c := Complex.ofReal_re c

section core

variable {u v : H} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) {c : ℝ} (huv : ⟪u, v⟫_ℂ = (c : ℂ))
include hu hv huv

omit hu hv in
private lemma inner_vu : ⟪v, u⟫_ℂ = (c : ℂ) := by
  rw [← inner_conj_symm, huv, Complex.conj_ofReal]

private lemma norm_w_sq : ‖u + v‖ ^ 2 = 2 + 2 * c := by
  rw [norm_add_sq (𝕜 := ℂ), huv, re_ofReal, hu, hv]; ring

private lemma norm_z_sq : ‖u - v‖ ^ 2 = 2 - 2 * c := by
  rw [norm_sub_sq (𝕜 := ℂ), huv, re_ofReal, hu, hv]; ring

private lemma inner_z_w : ⟪u - v, u + v⟫_ℂ = 0 := by
  rw [inner_sub_left, inner_add_right, inner_add_right, huv, inner_vu huv,
    inner_self_c, inner_self_c, hu, hv]; ring

/-- The residual `(2 + 2c) x - ⟪u + v, x⟫ (u + v)` of a unit vector `x`. -/
private lemma norm_residual_sq (hc : 0 ≤ c) {x : H} (hx : ‖x‖ = 1) :
    ‖((2 + 2 * c : ℝ) : ℂ) • x - ⟪u + v, x⟫_ℂ • (u + v)‖ ^ 2
      = (2 + 2 * c) * ((2 + 2 * c) - ‖⟪u + v, x⟫_ℂ‖ ^ 2) := by
  set W := ⟪u + v, x⟫_ℂ
  have hxw : ⟪x, u + v⟫_ℂ = conj W := (inner_conj_symm _ _).symm
  rw [norm_sub_sq (𝕜 := ℂ), inner_smul_left, inner_smul_right, Complex.conj_ofReal, hxw,
    norm_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by linarith), hx,
    mul_pow, mul_pow, norm_w_sq hu hv huv]
  have : ((2 + 2 * c : ℝ) : ℂ) * (W * conj W) = (((2 + 2 * c) * ‖W‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj']; push_cast; ring
  rw [this, re_ofReal]; ring

/-- The basic estimate behind the numerical radius of a rank-one map, for unit `u`, `v` with
`⟪u, v⟫ = c ≥ 0`. -/
private lemma core (hc : 0 ≤ c) {x : H} (hx : ‖x‖ = 1) :
    ‖⟪u + v, x⟫_ℂ‖ ^ 2 ≤ 2 + 2 * c ∧
      4 * (‖⟪u, x⟫_ℂ‖ * ‖⟪v, x⟫_ℂ‖) * (2 + 2 * c)
        ≤ (2 - 2 * c) * (2 + 2 * c) + 4 * c * ‖⟪u + v, x⟫_ℂ‖ ^ 2 := by
  set p := ⟪u, x⟫_ℂ
  set q := ⟪v, x⟫_ℂ
  set k : ℝ := 2 + 2 * c with hk
  have hk0 : 0 < k := by linarith
  have hW : ⟪u + v, x⟫_ℂ = p + q := inner_add_left _ _ _
  set r := (k : ℂ) • x - ⟪u + v, x⟫_ℂ • (u + v)
  have hr := norm_residual_sq hu hv huv hc hx
  have hzr : ⟪u - v, r⟫_ℂ = (k : ℂ) * (p - q) := by
    simp only [r, inner_sub_right, inner_smul_right, inner_z_w hu hv huv, mul_zero, sub_zero,
      inner_sub_left, p, q]
  have cs := norm_inner_le_norm (𝕜 := ℂ) (u - v) r
  rw [hzr, norm_mul, Complex.norm_real, Real.norm_of_nonneg hk0.le] at cs
  have cs2 : (k * ‖p - q‖) ^ 2 ≤ (‖u - v‖ * ‖r‖) ^ 2 :=
    pow_le_pow_left₀ (by positivity) cs 2
  rw [mul_pow, mul_pow, norm_z_sq hu hv huv, hr, hW] at cs2
  have par := parallelogram_law_with_norm ℂ p q
  have amgm : 2 * (‖p‖ * ‖q‖) ≤ ‖p‖ ^ 2 + ‖q‖ ^ 2 := by nlinarith [sq_nonneg (‖p‖ - ‖q‖)]
  have hrn : 0 ≤ k * (k - ‖p + q‖ ^ 2) := by rw [← hW, ← hr]; positivity
  have hA : ‖p + q‖ ^ 2 ≤ k := by
    by_contra h; push Not at h; nlinarith
  rw [hW]
  refine ⟨hA, ?_⟩
  -- k * ‖p - q‖^2 ≤ (2 - 2c) (k - A)
  have cs3 : k * ‖p - q‖ ^ 2 ≤ (2 - 2 * c) * (k - ‖p + q‖ ^ 2) := by
    have : k * (k * ‖p - q‖ ^ 2) ≤ k * ((2 - 2 * c) * (k - ‖p + q‖ ^ 2)) := by nlinarith
    exact le_of_mul_le_mul_left this hk0
  nlinarith

private lemma norm_w : ‖u + v‖ = Real.sqrt (2 * (1 + c)) := by
  rw [← Real.sqrt_sq (norm_nonneg (u + v)), norm_w_sq hu hv huv]; ring_nf

private lemma bound_unit (hc : 0 ≤ c) {x : H} (hx : ‖x‖ = 1) :
    ‖⟪u, x⟫_ℂ‖ * ‖⟪v, x⟫_ℂ‖ ≤ (1 + c) / 2 := by
  obtain ⟨hA, h⟩ := core hu hv huv hc hx
  have : 4 * (‖⟪u, x⟫_ℂ‖ * ‖⟪v, x⟫_ℂ‖) * (2 + 2 * c) ≤ (2 + 2 * c) * (2 + 2 * c) := by
    nlinarith
  have := le_of_mul_le_mul_right this (by linarith : (0 : ℝ) < 2 + 2 * c)
  linarith

private lemma attain_unit (hc : 0 ≤ c) {μ : ℂ} (hμ : ‖μ‖ = 1) :
    ‖μ • ((Real.sqrt (2 * (1 + c)) : ℂ)⁻¹ • (u + v))‖ = 1 ∧
      ‖⟪u, μ • ((Real.sqrt (2 * (1 + c)) : ℂ)⁻¹ • (u + v))⟫_ℂ‖ *
        ‖⟪v, μ • ((Real.sqrt (2 * (1 + c)) : ℂ)⁻¹ • (u + v))⟫_ℂ‖ = (1 + c) / 2 := by
  set s := Real.sqrt (2 * (1 + c))
  have hs : 0 < s := Real.sqrt_pos.mpr (by linarith)
  have hss : s ^ 2 = 2 * (1 + c) := Real.sq_sqrt (by linarith)
  have hsu : ‖(s : ℂ)⁻¹‖ = s⁻¹ := by
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg hs.le]
  refine ⟨?_, ?_⟩
  · rw [norm_smul, norm_smul, hμ, hsu, norm_w hu hv huv]
    change 1 * (s⁻¹ * s) = 1; field_simp
  · have h1 : ⟪u, u + v⟫_ℂ = ((1 + c : ℝ) : ℂ) := by
      rw [inner_add_right, inner_self_c, hu, huv]; push_cast; ring
    have h2 : ⟪v, u + v⟫_ℂ = ((1 + c : ℝ) : ℂ) := by
      rw [inner_add_right, inner_self_c, hv, inner_vu huv]; push_cast; ring
    simp only [inner_smul_right, h1, h2, norm_mul, hμ, hsu, Complex.norm_real,
      Real.norm_of_nonneg (by linarith : (0 : ℝ) ≤ 1 + c)]
    field_simp
    nlinarith [hss]

private lemma max_unit_pos (hc : 0 < c) (x : H) :
    (‖x‖ = 1 ∧ ‖⟪u, x⟫_ℂ‖ * ‖⟪v, x⟫_ℂ‖ = (1 + c) / 2) ↔
      ∃ μ : ℂ, ‖μ‖ = 1 ∧ x = μ • ((Real.sqrt (2 * (1 + c)) : ℂ)⁻¹ • (u + v)) := by
  constructor
  · rintro ⟨hx, heq⟩
    obtain ⟨hA, h⟩ := core hu hv huv hc.le hx
    set W := ⟪u + v, x⟫_ℂ
    set s := Real.sqrt (2 * (1 + c))
    have hs : 0 < s := Real.sqrt_pos.mpr (by linarith)
    have hss : s ^ 2 = 2 * (1 + c) := Real.sq_sqrt (by linarith)
    have hAeq : ‖W‖ ^ 2 = 2 + 2 * c := by
      rw [heq] at h
      have : 4 * c * (2 + 2 * c) ≤ 4 * c * ‖W‖ ^ 2 := by nlinarith
      have := le_of_mul_le_mul_left this (by linarith : (0 : ℝ) < 4 * c)
      linarith
    have hr := norm_residual_sq hu hv huv hc.le hx
    rw [hAeq, sub_self, mul_zero] at hr
    have hkx : ((2 + 2 * c : ℝ) : ℂ) • x = W • (u + v) :=
      sub_eq_zero.mp (norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp hr))
    have hk0 : ((2 + 2 * c : ℝ) : ℂ) ≠ 0 := by
      rw [Complex.ofReal_ne_zero]; linarith
    have key : x = ((2 + 2 * c : ℝ) : ℂ)⁻¹ • (W • (u + v)) := (eq_inv_smul_iff₀ hk0).mpr hkx
    have hW : ‖W‖ = s := (sq_eq_sq₀ (norm_nonneg _) hs.le).mp (by rw [hAeq, hss]; ring)
    have hsC : (s : ℂ) * s = ((2 + 2 * c : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul]; congr 1; nlinarith
    have hs0 : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
    refine ⟨W / s, ?_, ?_⟩
    · rw [norm_div, hW, Complex.norm_real, Real.norm_of_nonneg hs.le, div_self hs.ne']
    · rw [key, smul_smul, smul_smul, ← hsC]
      congr 1
      field_simp
  · rintro ⟨μ, hμ, rfl⟩
    exact attain_unit hu hv huv hc.le hμ

end core

section orth

variable {u v : H} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (h0 : ⟪u, v⟫_ℂ = 0)
include hu hv h0

private lemma norm_comb_sq (η θ : ℂ) : ‖η • u + θ • v‖ ^ 2 = ‖η‖ ^ 2 + ‖θ‖ ^ 2 := by
  rw [norm_add_sq (𝕜 := ℂ), inner_smul_left, inner_smul_right, h0, norm_smul, norm_smul, hu,
    hv]
  simp

private lemma max_unit_zero (x : H) :
    (‖x‖ = 1 ∧ ‖⟪u, x⟫_ℂ‖ * ‖⟪v, x⟫_ℂ‖ = 1 / 2) ↔
      ∃ η θ : ℂ, ‖η‖ = 1 ∧ ‖θ‖ = 1 ∧ x = (Real.sqrt 2 : ℂ)⁻¹ • (η • u + θ • v) := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs : 0 < Real.sqrt 2 := by positivity
  have hs0 : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  have hvu : ⟪v, u⟫_ℂ = 0 := inner_eq_zero_symm.mp h0
  constructor
  · rintro ⟨hx, heq⟩
    set p := ⟪u, x⟫_ℂ
    set q := ⟪v, x⟫_ℂ
    have hres : ‖x - (p • u + q • v)‖ ^ 2 = 1 - (‖p‖ ^ 2 + ‖q‖ ^ 2) := by
      have hxp : ⟪x, p • u + q • v⟫_ℂ = (((‖p‖ ^ 2 + ‖q‖ ^ 2 : ℝ)) : ℂ) := by
        rw [inner_add_right, inner_smul_right, inner_smul_right,
          ← inner_conj_symm x u, ← inner_conj_symm x v, Complex.mul_conj', Complex.mul_conj']
        push_cast; ring
      rw [norm_sub_sq (𝕜 := ℂ), hxp, re_ofReal, norm_comb_sq hu hv h0, hx]; ring
    have hle : ‖p‖ ^ 2 + ‖q‖ ^ 2 ≤ 1 := by nlinarith [sq_nonneg ‖x - (p • u + q • v)‖]
    have hpq : ‖p‖ = ‖q‖ := by nlinarith [sq_nonneg (‖p‖ - ‖q‖), norm_nonneg p, norm_nonneg q]
    have hsum : ‖p‖ ^ 2 + ‖q‖ ^ 2 = 1 := by nlinarith
    have hx' : x = p • u + q • v := by
      rw [hsum, sub_self] at hres
      exact sub_eq_zero.mp (norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp hres))
    have hp2 : ‖p‖ ^ 2 = 1 / 2 := by rw [← hpq] at hsum; linarith
    have hunit : ∀ z : ℂ, ‖z‖ ^ 2 = 1 / 2 → ‖(Real.sqrt 2 : ℂ) * z‖ = 1 := by
      intro z hz
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.le]
      have : (Real.sqrt 2 * ‖z‖) ^ 2 = 1 := by rw [mul_pow, h2, hz]; norm_num
      nlinarith [norm_nonneg z, sq_nonneg (Real.sqrt 2 * ‖z‖ - 1),
        mul_nonneg hs.le (norm_nonneg z)]
    refine ⟨(Real.sqrt 2 : ℂ) * p, (Real.sqrt 2 : ℂ) * q, hunit p hp2,
      hunit q (by rw [← hpq]; exact hp2), ?_⟩
    rw [hx', smul_add, smul_smul, smul_smul, inv_mul_cancel_left₀ hs0,
      inv_mul_cancel_left₀ hs0]
  · rintro ⟨η, θ, hη, hθ, rfl⟩
    have hsu : ‖(Real.sqrt 2 : ℂ)⁻¹‖ = (Real.sqrt 2)⁻¹ := by
      rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg hs.le]
    refine ⟨?_, ?_⟩
    · rw [norm_smul, hsu, ← Real.sqrt_sq (norm_nonneg (η • u + θ • v)),
        norm_comb_sq hu hv h0, hη, hθ]
      norm_num
    · simp only [inner_smul_right, inner_add_right, inner_self_c, hu, hv, h0, hvu, norm_mul,
        hsu]
      simp [hη, hθ]
      field_simp
      nlinarith [h2]

end orth

private lemma norm_unit {a : H} (ha : a ≠ 0) : ‖(‖a‖ : ℂ)⁻¹ • a‖ = 1 := by
  rw [norm_smul, norm_inv, Complex.norm_real, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr ha)]

private lemma exists_phase (s : ℂ) : ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ ζ * s = (‖s‖ : ℂ) := by
  by_cases hs : s = 0
  · exact ⟨1, by simp, by simp [hs]⟩
  · have hn : (‖s‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hs)
    refine ⟨conj s / ‖s‖, ?_, ?_⟩
    · rw [norm_div, Complex.norm_conj, Complex.norm_real, norm_norm,
        div_self (norm_ne_zero_iff.mpr hs)]
    · rw [div_mul_eq_mul_div, Complex.conj_mul', pow_two, mul_div_assoc, div_self hn, mul_one]

private lemma quad_eq {a b : H} (ha : a ≠ 0) (hb : b ≠ 0) {ζ : ℂ} (hζ : ‖ζ‖ = 1) (x : H) :
    ‖⟪rankOne ℂ a b x, x⟫_ℂ‖
      = ‖a‖ * ‖b‖ * (‖⟪(‖a‖ : ℂ)⁻¹ • a, x⟫_ℂ‖ * ‖⟪ζ • (‖b‖ : ℂ)⁻¹ • b, x⟫_ℂ‖) := by
  have ha' := norm_ne_zero_iff.mpr ha
  have hb' := norm_ne_zero_iff.mpr hb
  simp only [rankOne_apply, inner_smul_left, norm_mul, Complex.norm_conj, norm_inv,
    Complex.norm_real, norm_norm, hζ]
  field_simp

private lemma norm_inner_units {a b : H} (ha : a ≠ 0) (hb : b ≠ 0) :
    ‖a‖ * ‖b‖ * ‖⟪(‖a‖ : ℂ)⁻¹ • a, (‖b‖ : ℂ)⁻¹ • b⟫_ℂ‖ = ‖⟪a, b⟫_ℂ‖ := by
  have ha' := norm_ne_zero_iff.mpr ha
  have hb' := norm_ne_zero_iff.mpr hb
  simp only [inner_smul_left, inner_smul_right, norm_mul, Complex.norm_conj, norm_inv,
    Complex.norm_real, norm_norm]
  field_simp

private lemma radius_eq {a b : H} (ha : a ≠ 0) (hb : b ≠ 0) {ζ : ℂ}
    (hζ : ‖ζ‖ = 1)
    (hζc : ⟪(‖a‖ : ℂ)⁻¹ • a, ζ • (‖b‖ : ℂ)⁻¹ • b⟫_ℂ
      = (‖⟪(‖a‖ : ℂ)⁻¹ • a, (‖b‖ : ℂ)⁻¹ • b⟫_ℂ‖ : ℂ)) :
    numericalRadius (rankOne ℂ a b)
      = ‖a‖ * ‖b‖ * ((1 + ‖⟪(‖a‖ : ℂ)⁻¹ • a, (‖b‖ : ℂ)⁻¹ • b⟫_ℂ‖) / 2) := by
  have hu := norm_unit ha
  have hv : ‖ζ • (‖b‖ : ℂ)⁻¹ • b‖ = 1 := by rw [norm_smul, hζ, norm_unit hb, one_mul]
  have hc := norm_nonneg ⟪(‖a‖ : ℂ)⁻¹ • a, (‖b‖ : ℂ)⁻¹ • b⟫_ℂ
  apply le_antisymm
  · refine numericalRadius_le (by positivity) fun x hx => ?_
    rw [quad_eq ha hb hζ]
    exact mul_le_mul_of_nonneg_left (bound_unit hu hv hζc hc hx) (by positivity)
  · obtain ⟨hx, hval⟩ := attain_unit hu hv hζc hc (μ := 1) (by simp)
    have := le_numericalRadius (T := rankOne ℂ a b) hx
    rwa [quad_eq ha hb hζ, hval] at this

/-- **Numerical radius of a rank-one operator.** Let $a, b$ be vectors in a complex inner product
space $H$ (inner product conjugate-linear in the first argument), and let $T x = \langle b, x
\rangle\, a$, i.e. `rankOne ℂ a b`. Then its numerical radius is
$w(T) = (\|a\|\,\|b\| + |\langle a, b\rangle|)/2$.

Neither $a, b \neq 0$ nor completeness of $H$ is needed. If $a = 0$ or $b = 0$ then $T = 0$ and
both sides vanish.

For $a \neq 0$ and $b \neq 0$, the proof writes $|\langle T x, x\rangle| = \|a\|\,\|b\|\,|\langle u,
x\rangle|\,|\langle \zeta v, x\rangle|$ with $u = a/\|a\|$, $v = b/\|b\|$ and a unimodular $\zeta$
making $c = \langle u, \zeta v\rangle \ge 0$. For a unit vector $x$ it applies the Cauchy–Schwarz
inequality to $u - \zeta v$ and the residual $(2 + 2c)x - \langle u + \zeta v, x\rangle (u + \zeta
v)$, which is orthogonal to $u + \zeta v$, to bound the product by $(1 + c)/2$; the bound is
attained at $(u + \zeta v)/\|u + \zeta v\|$.

Source: [G. Teschl, *Mathematical Methods in Quantum Mechanics*, 2nd ed. (§0.3, Problem 0.23,
p. 26; §5.2, (5.15)–(5.16), p. 151)][teschl2014mathematical] (not read; unverified). -/
theorem numericalRadius_rankOne (a b : H) :
    numericalRadius (rankOne ℂ a b) = (‖a‖ * ‖b‖ + ‖⟪a, b⟫_ℂ‖) / 2 := by
  have h0 : numericalRadius (0 : H →L[ℂ] H) = 0 :=
    le_antisymm (numericalRadius_le le_rfl fun x _ => by simp) (numericalRadius_nonneg _)
  by_cases ha : a = 0
  · subst ha; simp [h0]
  by_cases hb : b = 0
  · subst hb; simp [h0]
  obtain ⟨ζ, hζ, hζs⟩ := exists_phase ⟪(‖a‖ : ℂ)⁻¹ • a, (‖b‖ : ℂ)⁻¹ • b⟫_ℂ
  rw [radius_eq ha hb hζ (by rw [inner_smul_right, hζs]), ← norm_inner_units ha hb]
  ring

/-- **Uniqueness of the aligning phase.** Let $u, v$ be vectors in a complex inner product space
(inner product conjugate-linear in the first argument) with $c = |\langle u, v\rangle| > 0$.
There is exactly one $\zeta \in \mathbb{C}$ with $|\zeta| = 1$ and
$\langle u, \zeta v\rangle = c$, namely $\zeta = c / \langle u, v\rangle$.

It is used with $u = a/\|a\|$ and $v = b/\|b\|$, but holds for any $u, v$. -/
theorem existsUnique_phase {u v : H} (hc : 0 < ‖⟪u, v⟫_ℂ‖) :
    ∃! ζ : ℂ, ‖ζ‖ = 1 ∧ ⟪u, ζ • v⟫_ℂ = (‖⟪u, v⟫_ℂ‖ : ℂ) := by
  obtain ⟨ζ, hζ, hζs⟩ := exists_phase ⟪u, v⟫_ℂ
  refine ⟨ζ, ⟨hζ, by rw [inner_smul_right, hζs]⟩, fun y ⟨_, hy⟩ => ?_⟩
  rw [inner_smul_right, ← hζs] at hy
  exact mul_right_cancel₀ (norm_pos_iff.mp hc) hy

/-- **Maximizing vectors of a rank-one operator when $c > 0$.** Let $a, b$ be vectors in a
complex inner product space $H$ (inner product conjugate-linear in the first argument), let
$T x = \langle b, x\rangle\, a$ (`rankOne ℂ a b`), $u = \|a\|^{-1} a$, $v = \|b\|^{-1} b$ and
$c = |\langle u, v\rangle|$. Assume $c > 0$ and let $\zeta$ be a unimodular number with
$\langle u, \zeta v\rangle = c$ (it exists and is unique by `existsUnique_phase`). Then a vector
$x$ is a unit vector with $|\langle T x, x\rangle| = w(T)$ if and only if
$x = \mu\,(u + \zeta v)/\sqrt{2(1 + c)}$ for some $\mu \in \mathbb{C}$ with $|\mu| = 1$.

The hypothesis $c > 0$ forces $a \neq 0$ and $b \neq 0$: in Lean $\|0\|^{-1} = 0$, so a zero
vector would give $c = 0$. Here $\langle T x, x\rangle$ is the complex conjugate of
$\langle x, T x\rangle$, so the two have the same modulus. Completeness of $H$ is not needed.

The argument amounts to the bound, for unit $x$,
$4\,|\langle u, x\rangle|\,|\langle \zeta v, x\rangle| \le 2 + 2c - 4c\,\|r\|^2/(2 + 2c)^2$, where
$r = (2 + 2c) x - \langle u + \zeta v, x\rangle (u + \zeta v)$. Since $c > 0$, attaining the
maximum $(1 + c)/2$ of $|\langle u, x\rangle|\,|\langle \zeta v, x\rangle|$ forces $r = 0$.

Source: [G. Teschl, *Mathematical Methods in Quantum Mechanics*, 2nd ed. (§0.3, Problem 0.23,
p. 26; §5.2, (5.15)–(5.16), p. 151)][teschl2014mathematical] (not read; unverified). -/
theorem maximizers_rankOne_of_pos {a b : H}
    (hc : 0 < ‖⟪(‖a‖ : ℂ)⁻¹ • a, (‖b‖ : ℂ)⁻¹ • b⟫_ℂ‖) {ζ : ℂ} (hζ : ‖ζ‖ = 1)
    (hζc : ⟪(‖a‖ : ℂ)⁻¹ • a, ζ • (‖b‖ : ℂ)⁻¹ • b⟫_ℂ
      = (‖⟪(‖a‖ : ℂ)⁻¹ • a, (‖b‖ : ℂ)⁻¹ • b⟫_ℂ‖ : ℂ)) (x : H) :
    (‖x‖ = 1 ∧ ‖⟪rankOne ℂ a b x, x⟫_ℂ‖ = numericalRadius (rankOne ℂ a b)) ↔
      ∃ μ : ℂ, ‖μ‖ = 1 ∧ x = μ • ((Real.sqrt (2 * (1 +
        ‖⟪(‖a‖ : ℂ)⁻¹ • a, (‖b‖ : ℂ)⁻¹ • b⟫_ℂ‖)) : ℂ)⁻¹ •
          ((‖a‖ : ℂ)⁻¹ • a + ζ • (‖b‖ : ℂ)⁻¹ • b)) := by
  have ha : a ≠ 0 := by rintro rfl; simp at hc
  have hb : b ≠ 0 := by rintro rfl; simp at hc
  have hab : ‖a‖ * ‖b‖ ≠ 0 := mul_ne_zero (norm_ne_zero_iff.mpr ha) (norm_ne_zero_iff.mpr hb)
  have hv : ‖ζ • (‖b‖ : ℂ)⁻¹ • b‖ = 1 := by rw [norm_smul, hζ, norm_unit hb, one_mul]
  rw [radius_eq ha hb hζ hζc, quad_eq ha hb hζ, mul_right_inj' hab]
  exact max_unit_pos (norm_unit ha) hv hζc hc x

/-- **Maximizing vectors of a rank-one operator when $c = 0$.** Let $a, b$ be nonzero vectors in
a complex inner product space $H$ (inner product conjugate-linear in the first argument), let
$T x = \langle b, x\rangle\, a$ (`rankOne ℂ a b`), $u = \|a\|^{-1} a$, $v = \|b\|^{-1} b$, and
assume $c = |\langle u, v\rangle| = 0$ (equivalently $\langle a, b\rangle = 0$). Then a vector
$x$ is a unit vector with $|\langle T x, x\rangle| = w(T)$ if and only if
$x = (\eta u + \theta v)/\sqrt 2$ for some $\eta, \theta \in \mathbb{C}$ with
$|\eta| = |\theta| = 1$.

The hypotheses $a \neq 0$ and $b \neq 0$ cannot be dropped: if $a = 0$ (or symmetrically $b = 0$)
then $T = 0$ and every unit vector is maximizing, while the stated vectors then have norm at most
$1/\sqrt 2$.
Completeness of $H$ is not needed.

The proof uses, for unit $x$, the identity
$\|x - \langle u, x\rangle u - \langle v, x\rangle v\|^2 = 1 - |\langle u, x\rangle|^2
- |\langle v, x\rangle|^2$, which forces both moduli to be $1/\sqrt 2$ at a maximum.

Source: [G. Teschl, *Mathematical Methods in Quantum Mechanics*, 2nd ed. (§0.3, Problem 0.23,
p. 26; §5.2, (5.15)–(5.16), p. 151)][teschl2014mathematical] (not read; unverified). -/
theorem maximizers_rankOne_of_eq_zero {a b : H} (ha : a ≠ 0) (hb : b ≠ 0)
    (hc : ‖⟪(‖a‖ : ℂ)⁻¹ • a, (‖b‖ : ℂ)⁻¹ • b⟫_ℂ‖ = 0) (x : H) :
    (‖x‖ = 1 ∧ ‖⟪rankOne ℂ a b x, x⟫_ℂ‖ = numericalRadius (rankOne ℂ a b)) ↔
      ∃ η θ : ℂ, ‖η‖ = 1 ∧ ‖θ‖ = 1 ∧
        x = (Real.sqrt 2 : ℂ)⁻¹ • (η • (‖a‖ : ℂ)⁻¹ • a + θ • (‖b‖ : ℂ)⁻¹ • b) := by
  have hab : ‖a‖ * ‖b‖ ≠ 0 := mul_ne_zero (norm_ne_zero_iff.mpr ha) (norm_ne_zero_iff.mpr hb)
  have h0 := norm_eq_zero.mp hc
  have hζc : ⟪(‖a‖ : ℂ)⁻¹ • a, (1 : ℂ) • (‖b‖ : ℂ)⁻¹ • b⟫_ℂ
      = (‖⟪(‖a‖ : ℂ)⁻¹ • a, (‖b‖ : ℂ)⁻¹ • b⟫_ℂ‖ : ℂ) := by rw [one_smul, h0]; simp
  rw [radius_eq ha hb (by simp) hζc, quad_eq ha hb (ζ := 1) (by simp), mul_right_inj' hab,
    one_smul, hc, add_zero]
  exact max_unit_zero (norm_unit ha) (norm_unit hb) h0 x

/-- **When a rank-one operator has norm twice its numerical radius.** Let $a, b$ be vectors in a
complex inner product space and $T x = \langle b, x\rangle\, a$ (`rankOne ℂ a b`). Then
$\|T\| = 2\,w(T)$ if and only if $T^2 = 0$.

The equivalence holds for all $a, b$: if either vector is zero, then $T = 0$ and both sides hold.
The proof combines $\|T\| = \|a\|\,\|b\|$, `numericalRadius_rankOne` and $T^2 = \langle b, a\rangle
T$: both sides say $\langle a, b\rangle = 0$ when $T \neq 0$. -/
theorem norm_rankOne_eq_two_mul_numericalRadius_iff (a b : H) :
    ‖rankOne ℂ a b‖ = 2 * numericalRadius (rankOne ℂ a b) ↔
      rankOne ℂ a b * rankOne ℂ a b = 0 := by
  rw [norm_rankOne, numericalRadius_rankOne, ContinuousLinearMap.mul_def, rankOne_comp_rankOne]
  by_cases ha : a = 0
  · subst ha; simp
  by_cases hb : b = 0
  · subst hb; simp
  have hT : rankOne ℂ a b ≠ 0 := by
    rw [← norm_ne_zero_iff, norm_rankOne]
    exact mul_ne_zero (norm_ne_zero_iff.mpr ha) (norm_ne_zero_iff.mpr hb)
  rw [smul_eq_zero, or_iff_left hT, ← inner_eq_zero_symm, ← norm_eq_zero]
  constructor <;> intro h <;> linarith

/-- **The factor two is attained on $\mathbb{C}^2$.** There are nonzero vectors $a, b$ in
$\mathbb{C}^2$ (`EuclideanSpace ℂ (Fin 2)`) such that the operator $T x = \langle b, x\rangle\, a$
(`rankOne ℂ a b`) is nonzero and $\|T\| = 2\,w(T)$. Take $a = e_0$ and $b = e_1$, so $T^2 = 0$. -/
theorem exists_rankOne_norm_eq_two_mul_numericalRadius :
    ∃ a b : EuclideanSpace ℂ (Fin 2), a ≠ 0 ∧ b ≠ 0 ∧ rankOne ℂ a b ≠ 0 ∧
      ‖rankOne ℂ a b‖ = 2 * numericalRadius (rankOne ℂ a b) := by
  refine ⟨EuclideanSpace.single 0 1, EuclideanSpace.single 1 1, ?_, ?_, ?_, ?_⟩
  · rw [← norm_ne_zero_iff, PiLp.norm_single]; simp
  · rw [← norm_ne_zero_iff, PiLp.norm_single]; simp
  · rw [← norm_ne_zero_iff, norm_rankOne, PiLp.norm_single,
      PiLp.norm_single]; simp
  · rw [norm_rankOne_eq_two_mul_numericalRadius_iff, ContinuousLinearMap.mul_def,
      rankOne_comp_rankOne, EuclideanSpace.inner_single_left]
    simp

end MathlibExt.Analysis.InnerProductSpace.RankOneNumericalRadius
