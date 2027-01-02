/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ClassicalZeroFreeRegionConstantUpperBoundDlVP1899Holds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.Fin.VecNotation
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.NumberTheory.LSeries.Nonvanishing
import MathlibExt.NumberTheory.PrimeCounting.KadiriCost
import MathlibExt.NumberTheory.PrimeCounting.KadiriZeroFreeRegionRefined

/-!
# The classical zero-free region with constant `5.558691`

The Riemann zeta function has no zero `σ + i t` with `|t| ≥ 2` and
`σ > 1 - 1 / (5.558691 log |t|)`. Hence the classical zero-free-region constant `C₈` of
Optimization Problem 8a, the infimum of the admissible constants, is at most `5.558691`.

Zeros with `Re s > 0` and `|t| ≤ 6.4` are excluded by a bound on the entire completed zeta
function `Λ₀`.
Above that height, the region `σ ≥ 1 - 1 / (5.69693 log |t|)` of
`MetaMathlibExt.kadiri_zero_free_region_refined` locates every zero a priori, and a zero
`β + i γ` with `1 - β = δ` between the two regions is excluded by the weighted Stechkin
inequality with the trigonometric polynomial `P` and the weights `weights d` and offsets
`offsets d` of the `5.69693` argument, taken at `d = 1.1 δ` when `δ < 0.001`, at `d = δ` when
`0.001 ≤ δ ≤ 0.08`, and at `d = 0.9 δ` when `δ > 0.08`.

## Main result

* `upperBound_MTY2022_holds`: `classicalZeroFreeRegionConstant ≤ 5.558691`.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.ClassicalZeroFreeRegionConstantWanted

/-- The statement that `C₈ ≤ 5.558691`. -/
@[nolint defsWithUnderscore] -- Preserve the existing registered target name.
def upperBound_MTY2022 : Prop :=
  classicalZeroFreeRegionConstant ≤ 5.558691

namespace MTY2022Region

open Complex MetaMathlibExt MetaMathlibExt.KadiriZeroFreeRegionRefined RiemannXi

/-! ### Zeros of small height -/

section LowHeight

open HurwitzZeta MeasureTheory Set

/-- On `(0, ∞)` the modified theta kernel of the Riemann zeta function equals its real part, and
that real part is nonnegative. -/
private theorem thetaModif_real_nonneg {x : ℝ} (hx : 0 < x) :
    (hurwitzEvenFEPair 0).f_modif x = ((hurwitzEvenFEPair 0).f_modif x).re ∧
      0 ≤ ((hurwitzEvenFEPair 0).f_modif x).re := by
  have hcos : ∀ u : ℝ, 0 < u → 0 ≤ cosKernel 0 u - 1 := fun u hu =>
    (hasSum_nat_cosKernel₀ 0 hu).nonneg fun n => by
      simp only [mul_zero, zero_mul, Real.cos_zero, mul_one]
      positivity
  rcases lt_trichotomy x 1 with hlt | rfl | hgt
  · have h : (hurwitzEvenFEPair 0).f_modif x =
        ((x ^ (-(1 / 2 : ℝ)) * (cosKernel 0 (1 / x) - 1) : ℝ) : ℂ) := by
      rw [WeakFEPair.f_modif, Pi.add_apply, indicator_of_notMem (notMem_Ioi.mpr hlt.le),
        indicator_of_mem (mem_Ioo.mpr ⟨hx, hlt⟩), zero_add]
      simp [hurwitzEvenFEPair, evenKernel_functional_equation, Real.rpow_neg hx.le, mul_sub,
        one_div]
    rw [h, ofReal_re]
    exact ⟨rfl, mul_nonneg (Real.rpow_nonneg hx.le _) (hcos _ (one_div_pos.mpr hx))⟩
  · simp [WeakFEPair.f_modif]
  · have h : (hurwitzEvenFEPair 0).f_modif x = ((cosKernel 0 x - 1 : ℝ) : ℂ) := by
      rw [WeakFEPair.f_modif, Pi.add_apply, indicator_of_mem (mem_Ioi.mpr hgt),
        indicator_of_notMem (notMem_Ioo_of_ge hgt.le), add_zero]
      simp [hurwitzEvenFEPair, evenKernel_eq_cosKernel_of_zero]
    rw [h, ofReal_re]
    exact ⟨rfl, hcos x hx⟩

/-- For `x > 0` and exponents `a, b ≤ 0`, the product `(1 - x ^ a) (1 - x ^ b)` is nonnegative. -/
private theorem one_sub_rpow_mul_nonneg {x a b : ℝ} (hx : 0 < x) (ha : a ≤ 0) (hb : b ≤ 0) :
    0 ≤ (1 - x ^ a) * (1 - x ^ b) := by
  rcases le_total 1 x with h | h
  · exact mul_nonneg (sub_nonneg.mpr (Real.rpow_le_one_of_one_le_of_nonpos h ha))
      (sub_nonneg.mpr (Real.rpow_le_one_of_one_le_of_nonpos h hb))
  · exact mul_nonneg_of_nonpos_of_nonpos
      (sub_nonpos.mpr (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hx h ha))
      (sub_nonpos.mpr (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hx h hb))

/-- `Λ₀(2)` is the real number `π / 6 - 1 / 2`. -/
private theorem completedZeta₀_two_eq_ofReal :
    completedRiemannZeta₀ 2 = ((Real.pi / 6 - 1 / 2 : ℝ) : ℂ) := by
  have h := riemannZeta_eq_completedRiemannZeta₀ (s := 2) two_ne_zero
  have e : (Real.pi : ℂ) ^ (-(2 : ℂ) / 2) * Gamma (2 / 2) = (Real.pi : ℂ)⁻¹ := by
    norm_num [cpow_neg_one]
  have e' : (1 : ℂ) / (1 - 2) = -1 := by norm_num
  rw [riemannZeta_two, e, div_inv_eq_mul, e'] at h
  have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  apply mul_right_cancel₀ hπ
  push_cast
  linear_combination -h

/-- For `0 ≤ Re s ≤ 1`, `‖Λ₀(s)‖ ≤ π / 6 - 1 / 2`. -/
private theorem norm_completedZeta₀_le {s : ℂ} (h0 : 0 ≤ s.re) (h1 : s.re ≤ 1) :
    ‖completedRiemannZeta₀ s‖ ≤ Real.pi / 6 - 1 / 2 := by
  let G : ℂ → ℝ → ℂ := fun z x => (x : ℂ) ^ (z / 2 - 1) • (hurwitzEvenFEPair 0).f_modif x
  have hG : ∀ z, IntegrableOn (G z) (Ioi 0) := fun z =>
    ((hurwitzEvenFEPair 0).isStrongFEPair_toStrongFEPair.hasMellin (z / 2)).1
  have hGi : ∀ z, ∫ x in Ioi (0 : ℝ), G z x = 2 * completedRiemannZeta₀ z := by
    intro z
    change _ = 2 * ((∫ x in Ioi (0 : ℝ), G z x) / 2)
    ring
  have hnorm : ∀ z, 2 * ‖completedRiemannZeta₀ z‖ ≤ ∫ x in Ioi (0 : ℝ), ‖G z x‖ := by
    intro z
    have h := norm_integral_le_integral_norm (μ := volume.restrict (Ioi (0 : ℝ))) (G z)
    rwa [hGi, norm_mul, Complex.norm_ofNat] at h
  have hre : ∀ z, ∫ x in Ioi (0 : ℝ), (G z x).re = (2 * completedRiemannZeta₀ z).re := by
    intro z
    rw [← hGi]
    exact integral_re (hG z)
  have hpt : ∀ x ∈ Ioi (0 : ℝ), ‖G s x‖ + ‖G (1 - s) x‖ ≤ (G 2 x).re + (G (-1) x).re := by
    intro x hx
    have hx' : (0 : ℝ) < x := hx
    obtain ⟨hxy, hy⟩ := thetaModif_real_nonneg hx'
    generalize ((hurwitzEvenFEPair 0).f_modif x).re = y at hxy hy
    have e2 : (x : ℂ) ^ ((2 : ℂ) / 2 - 1) = 1 := by norm_num
    have e3 : (x : ℂ) ^ ((-1 : ℂ) / 2 - 1) = ((x ^ (-(3 / 2) : ℝ) : ℝ) : ℂ) := by
      rw [ofReal_cpow hx'.le]
      congr 1
      push_cast
      ring
    simp only [G, hxy, smul_eq_mul, norm_mul, norm_cpow_eq_rpow_re_of_pos hx',
      Complex.norm_of_nonneg hy]
    rw [e2, e3, one_mul, ← ofReal_mul, ofReal_re, ofReal_re]
    have ha : (s / 2 - 1).re = s.re / 2 - 1 := by simp
    have hb : ((1 - s) / 2 - 1).re = (1 - s.re) / 2 - 1 := by simp
    rw [ha, hb]
    have hprod := one_sub_rpow_mul_nonneg hx' (a := s.re / 2 - 1) (b := (1 - s.re) / 2 - 1)
      (by linarith) (by linarith)
    have hmul : x ^ (s.re / 2 - 1) * x ^ ((1 - s.re) / 2 - 1) = x ^ (-(3 / 2) : ℝ) := by
      rw [← Real.rpow_add hx']
      congr 1
      ring
    have hpair : x ^ (s.re / 2 - 1) + x ^ ((1 - s.re) / 2 - 1) ≤ 1 + x ^ (-(3 / 2) : ℝ) := by
      nlinarith [hprod, hmul]
    nlinarith [mul_le_mul_of_nonneg_right hpair hy]
  have hmono := setIntegral_mono_on ((hG s).norm.add (hG (1 - s)).norm)
    ((hG 2).re.add (hG (-1)).re) measurableSet_Ioi hpt
  simp only [Pi.add_apply] at hmono
  rw [integral_add (hG s).norm (hG (1 - s)).norm, integral_add (hG 2).re (hG (-1)).re] at hmono
  simp only [RCLike.re_to_complex] at hmono
  rw [hre, hre, show (-1 : ℂ) = 1 - 2 by norm_num, completedRiemannZeta₀_one_sub,
    completedZeta₀_two_eq_ofReal] at hmono
  have h2 := hnorm s
  have h3 := hnorm (1 - s)
  rw [completedRiemannZeta₀_one_sub] at h3
  have hval : ((2 : ℂ) * ((Real.pi / 6 - 1 / 2 : ℝ) : ℂ)).re = 2 * (Real.pi / 6 - 1 / 2) := by
    rw [← ofReal_ofNat, ← ofReal_mul, ofReal_re]
  rw [hval] at hmono
  linarith

/-- The Riemann zeta function has no zero `s` with `Re s > 0` and `|Im s| ≤ 6.4`. -/
private theorem zeta_ne_zero_low {s : ℂ} (h0 : 0 < s.re) (ht : |s.im| ≤ 6.4) :
    riemannZeta s ≠ 0 := by
  intro hs
  have h1 : s.re < 1 := lt_of_not_ge fun h => riemannZeta_ne_zero_of_one_le_re h hs
  have hs0 : s ≠ 0 := by rintro rfl; simp at h0
  have hs1 : (1 : ℂ) - s ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith
  have hπ : (Real.pi : ℂ) ^ (-s / 2) ≠ 0 :=
    cpow_ne_zero_iff.mpr (.inl (ofReal_ne_zero.mpr Real.pi_ne_zero))
  have hΓ : Gamma (s / 2) ≠ 0 := Gamma_ne_zero_of_re_pos (by simp; linarith)
  rw [riemannZeta_eq_completedRiemannZeta₀ hs0, div_eq_zero_iff,
    or_iff_left (mul_ne_zero hπ hΓ)] at hs
  have hΛ : completedRiemannZeta₀ s = 1 / s + 1 / (1 - s) := by linear_combination hs
  have heq : completedRiemannZeta₀ s * (s * (1 - s)) = 1 := by
    rw [hΛ, div_add_div _ _ hs0 hs1, div_mul_eq_mul_div,
      div_eq_one_iff_eq (mul_ne_zero hs0 hs1)]
    ring
  have hb := norm_completedZeta₀_le h0.le h1.le
  have him : s.im ^ 2 ≤ 40.96 := by
    have := sq_abs s.im
    nlinarith [abs_nonneg s.im]
  have hn2 : ‖s‖ ^ 2 + ‖1 - s‖ ^ 2 ≤ 83 := by
    rw [Complex.sq_norm, Complex.sq_norm, normSq_apply, normSq_apply]
    simp only [sub_re, one_re, sub_im, one_im, zero_sub]
    nlinarith
  have hprod : ‖s‖ * ‖1 - s‖ ≤ 41.5 := by nlinarith [sq_nonneg (‖s‖ - ‖1 - s‖)]
  have hnorm := congrArg norm heq
  rw [norm_mul, norm_mul, norm_one] at hnorm
  have hc : 0 ≤ Real.pi / 6 - 1 / 2 := by linarith [Real.pi_gt_three]
  have := mul_le_mul hb hprod (by positivity) hc
  nlinarith [Real.pi_lt_d4]

end LowHeight

/-! ### Location of the zeros of `ξ` -/

/-- A zero of `ξ` is a zero of `ζ`. -/
private theorem zeta_eq_zero_of_xi {z : ℂ} (hz : riemannXi z = 0) : riemannZeta z = 0 := by
  obtain ⟨h0, h1⟩ := riemannXi_mem_strip hz
  have hne : z ≠ 1 := by rintro rfl; simp at h1
  rw [xi_eq_product h0 hne] at hz
  have hπ : (Real.pi : ℂ) ^ (-z / 2) ≠ 0 :=
    cpow_ne_zero_iff.mpr (.inl (ofReal_ne_zero.mpr Real.pi_ne_zero))
  have hΓ : Gamma (z / 2 + 1) ≠ 0 := Gamma_ne_zero_of_re_pos (by simp; linarith)
  exact (mul_eq_zero.mp hz).resolve_left
    (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hne) hπ) hΓ)

/-- Every zero of `ξ` has `|Im| > 6.4` and lies strictly between the curves
`Re = 1 / (5.69693 log |Im|)` and `Re = 1 - 1 / (5.69693 log |Im|)`. -/
private theorem xi_zero_window {z : ℂ} (hz : riemannXi z = 0) :
    6.4 < |z.im| ∧ 1 / (5.69693 * Real.log |z.im|) < z.re ∧
      z.re < 1 - 1 / (5.69693 * Real.log |z.im|) := by
  obtain ⟨h0, -⟩ := riemannXi_mem_strip hz
  have hζ := zeta_eq_zero_of_xi hz
  have hζ' := zeta_eq_zero_of_xi (by rwa [riemannXi_one_sub] : riemannXi (1 - z) = 0)
  have ht : 6.4 < |z.im| := lt_of_not_ge fun h => zeta_ne_zero_low h0 h hζ
  have him : |(1 - z).im| = |z.im| := by simp [abs_neg]
  have hre : (1 - z).re = 1 - z.re := by simp
  refine ⟨ht, ?_, ?_⟩
  · have h := (kadiri_zero_free_region_refined (1 - z) (by rw [him]; linarith)).mt
      (not_not.mpr hζ')
    rw [him, hre, not_le] at h
    linarith
  · have h := (kadiri_zero_free_region_refined z (by linarith)).mt (not_not.mpr hζ)
    rwa [not_le] at h

/-! ### Elementary estimates -/

private theorem log_gt_of_gt {γ : ℝ} (hγ : 6.4 < γ) : 1.848 < Real.log γ := by
  have h : (2 : ℝ) ^ 8 < γ ^ 3 :=
    lt_of_lt_of_le (by norm_num) (pow_le_pow_left₀ (by norm_num) hγ.le 3)
  have h' := Real.log_lt_log (by norm_num) h
  rw [Real.log_pow, Real.log_pow] at h'
  push_cast at h'
  linarith [Real.log_two_gt_d9]

private theorem log_four_mul_add_le {γ : ℝ} (hγ : 6.4 < γ) :
    Real.log (4 * γ + 10) ≤ Real.log γ + 1.74 := by
  have hγ0 : 0 < γ := by linarith
  have h1 : Real.log (4 * γ + 10) ≤ Real.log (5.5625 * γ) :=
    Real.log_le_log (by linarith) (by linarith)
  rw [Real.log_mul (by norm_num) hγ0.ne'] at h1
  have h2 : Real.log ((5.5625 : ℝ) ^ 2) ≤ Real.log ((2 : ℝ) ^ 5) :=
    Real.log_le_log (by norm_num) (by norm_num)
  rw [Real.log_pow, Real.log_pow] at h2
  push_cast at h2
  linarith [Real.log_two_lt_d9]

/-- For `γ > 0` and `δ ≥ 0`, if `δ log γ > 1 / 5.69693` and `δ n log 2 ≤ 1 / 5.69693` (with `log 2`
rounded up to `0.6931471808`), then `γ ≥ 2 ^ n`. -/
private theorem two_pow_le_of_gap {γ δ : ℝ} (n : ℕ) (hγ : 0 < γ) (hδ : 0 ≤ δ)
    (hl : 1 / 5.69693 < δ * Real.log γ) (hn : δ * (n * 0.6931471808) ≤ 1 / 5.69693) :
    (2 : ℝ) ^ n ≤ γ := by
  by_contra! h
  have h1 := Real.log_lt_log hγ h
  rw [Real.log_pow] at h1
  have h2 : Real.log γ * δ ≤ n * 0.6931471808 * δ :=
    mul_le_mul_of_nonneg_right (h1.le.trans
      (mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le (Nat.cast_nonneg n))) hδ
  nlinarith

private theorem exp_neg_nat_mul (n : ℕ) (y : ℝ) :
    Real.exp (-(n * y)) = Real.exp (-y) ^ n := by
  rw [← Real.exp_nat_mul]
  ring_nf

/-! ### Positivity of the Dirichlet-series side -/

/-- Kadiri's trigonometric polynomial `∑ₖ Pₖ cos (kθ)` equals
`((cos θ + 0.9) (cos θ + 0.18)) ^ 2`. -/
private theorem P_cos_sum_eq_sq (θ : ℝ) :
    ∑ k ∈ Finset.range 5, P k * Real.cos (k * θ) =
      ((Real.cos θ + 0.9) * (Real.cos θ + 0.18)) ^ 2 := by
  have h2 : Real.cos (2 * θ) = 2 * Real.cos θ ^ 2 - 1 := Real.cos_two_mul θ
  have h3 : Real.cos (3 * θ) = 4 * Real.cos θ ^ 3 - 3 * Real.cos θ := Real.cos_three_mul θ
  have h4 : Real.cos (4 * θ) = 8 * Real.cos θ ^ 4 - 8 * Real.cos θ ^ 2 + 1 := by
    rw [show 4 * θ = 2 * (2 * θ) by ring, Real.cos_two_mul, h2]
    ring
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, P]
  norm_num
  linear_combination 1.2452 * h2 + 0.54 * h3 + 0.125 * h4

private theorem band₁_poly {q r : ℝ} (hq : 0 ≤ q) (hq1 : q ≤ 1) (hr : 0 ≤ r)
    (hrq : r ≤ q ^ 6) :
    0 ≤ 41.002391 * q ^ 6 - 134.019572 * q ^ 9 + 190.681127 * q ^ 12 - 131.231049 * q ^ 15 +
      35.5574 * q ^ 18 - 1.959647 * r + 1.707417 * r ^ 2 - 1.017335 * r ^ 3 +
        0.279268 * r ^ 4 := by
  have hq3 : q ^ 3 ≤ 1 := pow_le_one₀ hq hq1
  have hr1 : r ≤ 1 := hrq.trans (pow_le_one₀ hq hq1)
  obtain ⟨v, hv⟩ : ∃ v, v = 1 - q ^ 3 := ⟨_, rfl⟩
  have hv0 : 0 ≤ v := by rw [hv]; linarith
  have hin : 0 ≤ 10.33238 - 10.998551 * v + 35.5574 * v ^ 2 := by
    nlinarith [sq_nonneg (v - 0.155)]
  have hh : 0 ≤ 0.03065 + 4.120865 * v + v ^ 2 * (10.33238 - 10.998551 * v + 35.5574 * v ^ 2) :=
    by positivity
  have e : 41.002391 * q ^ 6 - 134.019572 * q ^ 9 + 190.681127 * q ^ 12 -
      131.231049 * q ^ 15 + 35.5574 * q ^ 18 - 1.959647 * r + 1.707417 * r ^ 2 -
        1.017335 * r ^ 3 + 0.279268 * r ^ 4 =
      q ^ 6 * (0.03065 + 4.120865 * v + v ^ 2 * (10.33238 - 10.998551 * v + 35.5574 * v ^ 2)) +
        1.959647 * (q ^ 6 - r) + r ^ 2 * (1.707417 - 1.017335 * r) + 0.279268 * r ^ 4 := by
    rw [hv]
    ring
  rw [e]
  have := mul_nonneg (pow_nonneg hq 6) hh
  have := mul_nonneg (sq_nonneg r) (show 0 ≤ 1.707417 - 1.017335 * r by linarith)
  have := pow_nonneg hr 4
  linarith

private theorem band₂_poly {q r : ℝ} (hq : 0 ≤ q) (hq1 : q ≤ 1) (hrq : r ≤ q ^ 5) :
    0 ≤ 8.851131 * q ^ 5 - 11.729207 * q ^ 9 + 4.880879 * q ^ 13 - 1.854639 * r +
      1.220812 * r ^ 2 - 0.368977 * r ^ 3 := by
  have hq4 : q ^ 4 ≤ 1 := pow_le_one₀ hq hq1
  have hr1 : r ≤ 1 := hrq.trans (pow_le_one₀ hq hq1)
  have e : 8.851131 * q ^ 5 - 11.729207 * q ^ 9 + 4.880879 * q ^ 13 - 1.854639 * r +
      1.220812 * r ^ 2 - 0.368977 * r ^ 3 =
      q ^ 5 * (0.148164 + (1 - q ^ 4) * (6.848328 - 4.880879 * q ^ 4)) +
        1.854639 * (q ^ 5 - r) + r ^ 2 * (1.220812 - 0.368977 * r) := by ring
  rw [e]
  have h1 : 0 ≤ (1 - q ^ 4) * (6.848328 - 4.880879 * q ^ 4) :=
    mul_nonneg (by linarith) (by linarith)
  have := mul_nonneg (pow_nonneg hq 5) (show 0 ≤ 0.148164 + (1 - q ^ 4) *
    (6.848328 - 4.880879 * q ^ 4) by linarith)
  have := mul_nonneg (sq_nonneg r) (show 0 ≤ 1.220812 - 0.368977 * r by linarith)
  linarith

private theorem band₃_poly {q r : ℝ} (hq : 0 ≤ q) (hq1 : q ≤ 1) (hrq : r ≤ q ^ 4) :
    0 ≤ 4.30002 * q ^ 4 - 2.53443 * q ^ 8 - 1.427455 * r + 0.661866 * r ^ 2 := by
  have hq4 : q ^ 4 ≤ 1 := pow_le_one₀ hq hq1
  have e : 4.30002 * q ^ 4 - 2.53443 * q ^ 8 - 1.427455 * r + 0.661866 * r ^ 2 =
      q ^ 4 * (0.338135 + 2.53443 * (1 - q ^ 4)) + 1.427455 * (q ^ 4 - r) +
        0.661866 * r ^ 2 := by ring
  rw [e]
  have := mul_nonneg (pow_nonneg hq 4) (show 0 ≤ 0.338135 + 2.53443 * (1 - q ^ 4) by linarith)
  have := sq_nonneg r
  linarith

/-- For `0 < d ≤ 0.095` and `x ≥ 0`, `∑ i, weights d i * exp (-(offsets d i * x))` is
nonnegative. -/
private theorem weight_exp_sum_nonneg {d x : ℝ} (hd : 0 < d) (hd' : d ≤ 0.095) (hx : 0 ≤ x) :
    0 ≤ ∑ i, weights d i * Real.exp (-(offsets d i * x)) := by
  have hanti : ∀ {p p' : ℝ}, p ≤ p' → Real.exp (-p') ≤ Real.exp (-p) :=
    fun h => Real.exp_le_exp.mpr (neg_le_neg h)
  obtain ⟨q, hq⟩ : ∃ q, q = Real.exp (-(d * x)) := ⟨_, rfl⟩
  have hq0 : 0 ≤ q := by rw [hq]; exact (Real.exp_pos _).le
  have hq1 : q ≤ 1 := by rw [hq, Real.exp_le_one_iff]; nlinarith [mul_nonneg hd.le hx]
  have hr0 : 0 ≤ Real.exp (-(1 * x)) := (Real.exp_pos _).le
  have hrq : ∀ n : ℕ, (n : ℝ) * d ≤ 1 → Real.exp (-(1 * x)) ≤ q ^ n := by
    intro n hn
    rw [hq, ← exp_neg_nat_mul]
    exact hanti (by nlinarith [mul_le_mul_of_nonneg_right hn hx])
  rcases lt_or_ge d 0.01 with h1 | h1
  · have key := band₁_poly hq0 hq1 hr0 (hrq 6 (by norm_num; linarith))
    simp only [weights, offsets, ↓reduceIte, h1, Fin.sum_univ_succ, Fin.sum_univ_zero,
      Matrix.cons_val_zero, Matrix.cons_val_succ, add_zero]
    subst hq
    simp only [← exp_neg_nat_mul] at key
    push_cast at key
    ring_nf at key ⊢
    linarith
  rcases lt_or_ge d 0.03 with h2 | h2
  · have key := band₂_poly hq0 hq1 (hrq 5 (by norm_num; linarith))
    simp only [weights, offsets, ↓reduceIte, not_lt.mpr h1, h2, Fin.sum_univ_succ,
      Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, add_zero, zero_mul]
    subst hq
    simp only [← exp_neg_nat_mul] at key
    push_cast at key
    ring_nf at key ⊢
    linarith
  rcases lt_or_ge d 0.06 with h3 | h3
  · have key := band₃_poly hq0 hq1 (hrq 4 (by norm_num; linarith))
    simp only [weights, offsets, ↓reduceIte, not_lt.mpr h1, not_lt.mpr h2, h3,
      Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ,
      add_zero, zero_mul]
    subst hq
    simp only [← exp_neg_nat_mul] at key
    push_cast at key
    ring_nf at key ⊢
    linarith
  · have hs : Real.exp (-(0.62 * x)) ≤ q ^ 2 := by
      rw [hq, ← exp_neg_nat_mul]
      exact hanti (by push_cast; nlinarith)
    simp only [weights, offsets, ↓reduceIte, not_lt.mpr h1, not_lt.mpr h2,
      not_lt.mpr h3, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero,
      Matrix.cons_val_succ, add_zero, zero_mul]
    subst hq
    rw [← exp_neg_nat_mul] at hs
    have hq2 := (Real.exp_pos (-(2 * (d * x)))).le
    push_cast at hs
    ring_nf at hs hq2 ⊢
    linarith

/-- Real part of the `m`-th term of the von Mangoldt Dirichlet series at `s`, for `m ≠ 0`. -/
private theorem vonMangoldt_term_re (s : ℂ) {m : ℕ} (hm : m ≠ 0) :
    (LSeries.term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) s m).re =
      ArithmeticFunction.vonMangoldt m * Real.exp (-(s.re * Real.log m)) *
        Real.cos (s.im * Real.log m) := by
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  rw [LSeries.term_of_ne_zero hm, cpow_def_of_ne_zero hm0, ← natCast_log, div_eq_mul_inv,
    ← Complex.exp_neg, re_ofReal_mul, Complex.exp_re]
  simp only [neg_re, neg_im, re_ofReal_mul, im_ofReal_mul, Real.cos_neg]
  ring_nf

/-- For `0 < d ≤ 0.095`, the sum of `P k * weights d i * Re (-ζ'/ζ)` at the points
`1 + offsets d i + k γ i`, over `0 ≤ k ≤ 4` and the nine indices `i`, is nonnegative. -/
private theorem dirichlet_side_nonneg {d : ℝ} (hd : 0 < d) (hd' : d ≤ 0.095) (γ : ℝ) :
    0 ≤ ∑ k ∈ Finset.range 5, ∑ i, P k * weights d i *
      (-(deriv riemannZeta (((1 + offsets d i : ℝ) : ℂ) + ((k : ℝ) * γ : ℝ) * I) /
        riemannZeta (((1 + offsets d i : ℝ) : ℂ) + ((k : ℝ) * γ : ℝ) * I))).re := by
  have hsum : ∀ k ∈ Finset.range 5, HasSum (fun n => ∑ i, P k * weights d i *
      (LSeries.term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ))
        (((1 + offsets d i : ℝ) : ℂ) + ((k : ℝ) * γ : ℝ) * I) n).re)
      (∑ i, P k * weights d i *
        (-(deriv riemannZeta (((1 + offsets d i : ℝ) : ℂ) + ((k : ℝ) * γ : ℝ) * I) /
          riemannZeta (((1 + offsets d i : ℝ) : ℂ) + ((k : ℝ) * γ : ℝ) * I))).re) := by
    intro k _
    refine hasSum_sum fun i _ => ?_
    have hre : 1 < (((1 + offsets d i : ℝ) : ℂ) + ((k : ℝ) * γ : ℝ) * I).re := by
      simp only [add_re, ofReal_re, mul_re, I_re, I_im, ofReal_im, mul_zero, mul_one, sub_zero,
        add_zero]
      linarith [offsets_pos hd i]
    rw [← neg_div, ← ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hre]
    exact (Complex.hasSum_re
      (ArithmeticFunction.LSeriesSummable_vonMangoldt hre).hasSum).mul_left _
  refine (hasSum_sum hsum).nonneg fun n => ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  have hL : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn)
  simp only [vonMangoldt_term_re _ hn, add_re, ofReal_re, mul_re, I_re, I_im, ofReal_im,
    mul_zero, mul_one, sub_zero, add_zero, add_im, mul_im, zero_add]
  have hfac : ∀ k : ℕ, ∀ i : Fin 9, P k * weights d i *
      (ArithmeticFunction.vonMangoldt n * Real.exp (-((1 + offsets d i) * Real.log n)) *
        Real.cos (k * γ * Real.log n)) =
      (ArithmeticFunction.vonMangoldt n * Real.exp (-Real.log n)) *
        (P k * Real.cos (k * (γ * Real.log n)) *
          (weights d i * Real.exp (-(offsets d i * Real.log n)))) := by
    intro k i
    rw [show -((1 + offsets d i) * Real.log n) = -Real.log n + -(offsets d i * Real.log n) by
      ring, Real.exp_add]
    ring_nf
  calc (0 : ℝ) ≤ (ArithmeticFunction.vonMangoldt n * Real.exp (-Real.log n)) *
        ((∑ k ∈ Finset.range 5, P k * Real.cos (k * (γ * Real.log n))) *
          ∑ i, weights d i * Real.exp (-(offsets d i * Real.log n))) :=
        mul_nonneg (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.exp_pos _).le)
          (mul_nonneg (by rw [P_cos_sum_eq_sq]; positivity) (weight_exp_sum_nonneg hd hd' hL))
    _ = _ := by
        rw [Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => (hfac k i).symm

/-- For `Re s > 1`, `Re (ξ'/ξ)(s) = Q s - Re (-ζ'/ζ)(s)`. -/
private theorem xi_logDeriv_re {s : ℂ} (hs : 1 < s.re) :
    (deriv riemannXi s / riemannXi s).re =
      Q s - (-(deriv riemannZeta s / riemannZeta s)).re := by
  rw [xi_logDeriv_eq hs]
  simp only [add_re, sub_re, div_ofNat_re, neg_re, log_ofReal_re, Q]
  ring

/-! ### The explicit inequality at a zero -/

/-- Let `ρ` be a zero with `Im ρ > 6.4` and `Re ρ > 1 / 2`, and let `0 < d ≤ 0.095` with
`ratio d * d ≤ 1 / (5.69693 log (4 Im ρ + 10))`. Then `P 1` times the weighted kernel at `ρ` is at
most the weighted sum of `Q` at the points `1 + offsets d i + k (Im ρ) i`. -/
private theorem zero_term_le {ρ : ℂ} {d : ℝ} (hρ : riemannZeta ρ = 0) (hγ : 6.4 < ρ.im)
    (hb : 1 / 2 < ρ.re) (hd : 0 < d) (hd' : d ≤ 0.095)
    (hw : ratio d * d * (5.69693 * Real.log (4 * ρ.im + 10)) ≤ 1) :
    P 1 * ∑ i, weights d i * K (1 + offsets d i) ρ.re 0 ≤
      ∑ k ∈ Finset.range 5, ∑ i, P k * weights d i *
        Q (((1 + offsets d i : ℝ) : ℂ) + ((k : ℝ) * ρ.im : ℝ) * I) := by
  have hP : ∀ k, 0 ≤ P k := fun k => by unfold P; split_ifs <;> norm_num
  have hr0 : 0 ≤ ratio d := by unfold ratio; split_ifs <;> norm_num
  have hnear : ∀ z : ℂ, riemannXi z = 0 → ∀ k ∈ Finset.range 5,
      0 ≤ ∑ i, weights d i * K (1 + offsets d i) z.re ((k : ℝ) * ρ.im - z.im) := by
    intro z hz k hk
    obtain ⟨h0, h1⟩ := riemannXi_mem_strip hz
    refine paired_weight hd hd' z.re _ h0 h1 fun hy => ?_
    obtain ⟨ht, hlo, hhi⟩ := xi_zero_window hz
    have hk4 : (k : ℝ) ≤ 4 := by
      have : k ≤ 4 := by have := Finset.mem_range.mp hk; omega
      exact_mod_cast this
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have habs : |z.im| ≤ 4 * ρ.im + 10 := by
      obtain ⟨hy1, hy2⟩ := abs_le.mp hy
      rw [abs_le]
      constructor <;> nlinarith [mul_le_mul_of_nonneg_right hk4 (by linarith : (0 : ℝ) ≤ ρ.im),
        mul_nonneg hk0 (by linarith : (0 : ℝ) ≤ ρ.im)]
    have hlog : Real.log |z.im| ≤ Real.log (4 * ρ.im + 10) :=
      Real.log_le_log (by linarith) habs
    have hlpos : 0 < Real.log |z.im| := Real.log_pos (by linarith)
    have hmain : ratio d * d ≤ 1 / (5.69693 * Real.log |z.im|) := by
      rw [le_div_iff₀ (mul_pos (by norm_num) hlpos)]
      exact (mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hr0 hd.le)).trans hw
    constructor <;> linarith
  let S := Finset.range 5 ×ˢ (Finset.univ : Finset (Fin 9))
  let c : ℕ × Fin 9 → ℝ := fun j => P j.1 * weights d j.2
  let p : ℕ × Fin 9 → ℂ := fun j => ((1 + offsets d j.2 : ℝ) : ℂ) + ((j.1 : ℝ) * ρ.im : ℝ) * I
  have hpre : ∀ j, (p j).re = 1 + offsets d j.2 := fun j => by simp [p]
  have hpim : ∀ j, (p j).im = (j.1 : ℝ) * ρ.im := fun j => by simp [p]
  have hgt : ∀ j ∈ S, 1 < (p j).re := fun j _ => by rw [hpre]; linarith [offsets_pos hd j.2]
  have hsplit : ∀ z : ℂ, ∑ j ∈ S, c j * K (p j).re z.re ((p j).im - z.im) =
      ∑ k ∈ Finset.range 5,
        P k * ∑ i, weights d i * K (1 + offsets d i) z.re ((k : ℝ) * ρ.im - z.im) := by
    intro z
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [c, hpre, hpim]
    ring
  have hpos : ∀ z : ℂ, riemannXi z = 0 →
      0 ≤ ∑ j ∈ S, c j * K (p j).re z.re ((p j).im - z.im) := by
    intro z hz
    rw [hsplit]
    exact Finset.sum_nonneg fun k hk => mul_nonneg (hP k) (hnear z hz k hk)
  have h1 := weighted_pair_at_zero S c p hgt hpos hρ hb
  have hξ : riemannXi ρ = 0 := by
    rw [xi_eq_product (by linarith) (by rintro rfl; norm_num at hγ), hρ, mul_zero]
  have h2 : P 1 * ∑ i, weights d i * K (1 + offsets d i) ρ.re 0 ≤
      ∑ j ∈ S, c j * K (p j).re ρ.re ((p j).im - ρ.im) := by
    rw [hsplit]
    have h := Finset.single_le_sum (f := fun k =>
      P k * ∑ i, weights d i * K (1 + offsets d i) ρ.re ((k : ℝ) * ρ.im - ρ.im))
      (fun k hk => mul_nonneg (hP k) (hnear ρ hξ k hk)) (show 1 ∈ Finset.range 5 by decide)
    simpa only [Nat.cast_one, one_mul, sub_self] using h
  have h3 : ∑ j ∈ S, c j * (deriv riemannXi (p j) / riemannXi (p j)).re =
      ∑ j ∈ S, c j * Q (p j) -
        ∑ j ∈ S, c j * (-(deriv riemannZeta (p j) / riemannZeta (p j))).re := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j hj => by rw [xi_logDeriv_re (hgt j hj), mul_sub]
  have h4 : 0 ≤ ∑ j ∈ S, c j * (-(deriv riemannZeta (p j) / riemannZeta (p j))).re := by
    rw [Finset.sum_product]
    exact dirichlet_side_nonneg hd hd' ρ.im
  have h5 : ∑ j ∈ S, c j * Q (p j) = ∑ k ∈ Finset.range 5, ∑ i, P k * weights d i *
      Q (((1 + offsets d i : ℝ) : ℂ) + ((k : ℝ) * ρ.im : ℝ) * I) := by
    rw [Finset.sum_product]
  linarith

/-! ### Upper bounds for the archimedean terms -/

/-- Bounds on a family of nine weights `w` and positive offsets `a`: total weight within
`10⁻⁶` of `1`, nonpositive first moment, and the bounds `A`, `B`, `E` on `∑ |w i|`, on
`∑ max (w i) 0 * errTerm (a i)` and on `∑ max (-w i) 0 * a i ^ 2`. -/
private def BandStats (w a : Fin 9 → ℝ) (A B E : ℝ) : Prop :=
  0.999999 ≤ ∑ i, w i ∧ ∑ i, w i ≤ 1.000001 ∧ ∑ i, w i * a i ≤ 0 ∧ ∑ i, |w i| ≤ A ∧
    ∑ i, max (w i) 0 * errTerm (a i) ≤ B ∧ ∑ i, max (-w i) 0 * a i ^ 2 ≤ E

/-- The constant part of the archimedean upper bound, for the lower height bound `L`. -/
private noncomputable def tail (A B E L : ℝ) : ℝ :=
  1.146444 * (E / 12 - 0.29999) - 2.56 + 1.96992 * (A / (L + 2) + B / L ^ 2) +
    1.2452 * (A / (2 * L + 2) + B / (2 * L) ^ 2) + 0.54 * (A / (3 * L + 2) + B / (3 * L) ^ 2) +
      0.125 * (A / (4 * L + 2) + B / (4 * L) ^ 2)

private theorem archimedean_real_le {w a : Fin 9 → ℝ} (ha : ∀ i, 0 < a i) {E : ℝ}
    (hw : 0.999999 ≤ ∑ i, w i) (hsl : ∑ i, w i * a i ≤ 0)
    (hE : ∑ i, max (-w i) 0 * a i ^ 2 ≤ E) :
    ∑ i, w i * Q ((1 + a i : ℝ) : ℂ) ≤ ∑ i, w i / a i - 0.29999 + E / 12 := by
  obtain ⟨c, s, hc, hs, hQ⟩ := Q_tangent
  have hterm : ∀ i, w i * Q ((1 + a i : ℝ) : ℂ) ≤
      w i / a i + c * w i + s * (w i * a i) + max (-w i) 0 * a i ^ 2 / 12 := by
    intro i
    obtain ⟨hu, hl⟩ := hQ (a i) (ha i)
    have e : w i / a i = w i * (1 / a i) := by ring
    rcases le_total 0 (w i) with h | h
    · rw [max_eq_right (by linarith : -w i ≤ 0), e]
      nlinarith [mul_le_mul_of_nonneg_left hu h]
    · rw [max_eq_left (by linarith : 0 ≤ -w i), e]
      nlinarith [mul_le_mul_of_nonpos_left hl h]
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hterm i
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div] at hsum
  have h1 : c * ∑ i, w i ≤ c * 0.999999 := mul_le_mul_of_nonpos_left hw (by linarith)
  have h2 : s * ∑ i, w i * a i ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hs hsl
  linarith

private theorem archimedean_height_le {w a : Fin 9 → ℝ} (ha : ∀ i, 0 < a i) {T U A B : ℝ}
    (hU : 0 < U) (hUT : U ≤ T) (hA : ∑ i, |w i| ≤ A)
    (hB : ∑ i, max (w i) 0 * errTerm (a i) ≤ B) :
    ∑ i, w i * Q (((1 + a i : ℝ) : ℂ) + T * I) ≤
      (∑ i, w i) * mainLog T + A / (U + 2) + B / U ^ 2 := by
  have hT : 0 < T := hU.trans_le hUT
  have hterm : ∀ i, w i * Q (((1 + a i : ℝ) : ℂ) + T * I) ≤
      w i * mainLog T + |w i| * (1 / (U + 2)) + max (w i) 0 * (errTerm (a i) / U ^ 2) := by
    intro i
    obtain ⟨hlo, hhi⟩ := Q_errors (ha i) hT
    have he : 0 ≤ errTerm (a i) := by unfold errTerm; nlinarith [ha i]
    have h1 : 1 / (T + 2) ≤ 1 / (U + 2) := one_div_le_one_div_of_le (by linarith) (by linarith)
    have h2 : errTerm (a i) / T ^ 2 ≤ errTerm (a i) / U ^ 2 :=
      div_le_div_of_nonneg_left he (by positivity) (pow_le_pow_left₀ hU.le hUT 2)
    rcases le_total 0 (w i) with h | h
    · rw [abs_of_nonneg h, max_eq_left h]
      nlinarith [mul_le_mul_of_nonneg_left hhi h, mul_le_mul_of_nonneg_left h1 h,
        mul_le_mul_of_nonneg_left h2 h]
    · rw [abs_of_nonpos h, max_eq_right h]
      nlinarith [mul_le_mul_of_nonpos_left hlo h, mul_le_mul_of_nonneg_left h1 (neg_nonneg.mpr h)]
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hterm i
  simp only [Finset.sum_add_distrib, ← Finset.sum_mul] at hsum
  have h3 : (∑ i, |w i|) * (1 / (U + 2)) ≤ A * (1 / (U + 2)) :=
    mul_le_mul_of_nonneg_right hA (by positivity)
  have h4 : ∑ i, max (w i) 0 * (errTerm (a i) / U ^ 2) ≤ B / U ^ 2 := by
    have e : ∑ i, max (w i) 0 * (errTerm (a i) / U ^ 2) =
        (∑ i, max (w i) 0 * errTerm (a i)) / U ^ 2 := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [e]
    exact div_le_div_of_nonneg_right hB (by positivity)
  have h5 : A * (1 / (U + 2)) = A / (U + 2) := by ring
  linarith

/-- An upper bound for the weighted sum of `Q` at the points `1 + a i + k γ i`, for weights
obeying `BandStats` and heights `γ ≥ L ≥ 1`. -/
private theorem archimedean_le {w a : Fin 9 → ℝ} (ha : ∀ i, 0 < a i) {γ L A B E : ℝ}
    (hL : 1 ≤ L) (hLγ : L ≤ γ) (h : BandStats w a A B E) :
    ∑ k ∈ Finset.range 5, ∑ i, P k * w i * Q (((1 + a i : ℝ) : ℂ) + ((k : ℝ) * γ : ℝ) * I) ≤
      1.146444 * ∑ i, w i / a i + 1.94007 * Real.log γ + tail A B E L := by
  obtain ⟨hw₁, hw₂, hsl, hA, hB, hE⟩ := h
  have hγ : 0 < γ := by linarith
  have hpull : ∀ (c : ℝ) (f : Fin 9 → ℝ), ∑ i, c * w i * f i = c * ∑ i, w i * f i :=
    fun c f => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, hpull]
  have h0 := archimedean_real_le ha hw₁ hsl hE
  have hk : ∀ k : ℕ, 0 < k →
      ∑ i, w i * Q (((1 + a i : ℝ) : ℂ) + ((k : ℝ) * γ : ℝ) * I) ≤
        (∑ i, w i) * mainLog (k * γ) + A / (k * L + 2) + B / (k * L) ^ 2 := fun k hk =>
    archimedean_height_le ha (by positivity) (mul_le_mul_of_nonneg_left hLγ (Nat.cast_nonneg k))
      hA hB
  have h1 := hk 1 one_pos
  have h2 := hk 2 (by norm_num)
  have h3 := hk 3 (by norm_num)
  have h4 := hk 4 (by norm_num)
  simp only [Nat.cast_zero, zero_mul, ofReal_zero, add_zero, Nat.cast_one, one_mul,
    Nat.cast_ofNat] at h1 h2 h3 h4 ⊢
  have hP0 : P 0 = 1.146444 := by norm_num [P]
  have hP1 : P 1 = 1.96992 := by norm_num [P]
  have hP2 : P 2 = 1.2452 := by norm_num [P]
  have hP3 : P 3 = 0.54 := by norm_num [P]
  have hP4 : P 4 = 0.125 := by norm_num [P]
  rw [hP0, hP1, hP2, hP3, hP4]
  have hW : 0 ≤ ∑ i, w i := by linarith
  have m1 := mul_le_mul_of_nonneg_left (mainLog_le γ) hW
  have m2 := mul_le_mul_of_nonneg_left (mainLog_le (2 * γ)) hW
  have m3 := mul_le_mul_of_nonneg_left (mainLog_le (3 * γ)) hW
  have m4 := mul_le_mul_of_nonneg_left (mainLog_le (4 * γ)) hW
  rw [Real.log_mul two_ne_zero hγ.ne'] at m2
  rw [Real.log_mul three_ne_zero hγ.ne'] at m3
  rw [Real.log_mul four_ne_zero hγ.ne'] at m4
  have hl2 := Real.log_two_lt_d9
  have hl4 : Real.log 4 < 1.3862943616 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    push_cast
    linarith
  have hl3 : Real.log 3 < Real.log 4 := Real.log_lt_log (by norm_num) (by norm_num)
  have hLg : 0 ≤ Real.log γ := Real.log_nonneg (by linarith)
  have q1 := mul_le_mul_of_nonneg_right hw₂ hLg
  have q2 := mul_le_mul_of_nonneg_left hl2.le hW
  have q3 := mul_le_mul_of_nonneg_left (hl3.trans hl4).le hW
  have q4 := mul_le_mul_of_nonneg_left hl4.le hW
  unfold tail
  linarith

/-! ### Numerical data for the four weight ranges -/

private theorem band₁_stats {d : ℝ} (h0 : 0 < d) (h1 : d < 0.01) :
    BandStats (weights d) (offsets d) 538 701 15.16 := by
  have hsq : d ^ 2 < 0.0001 := by nlinarith
  simp only [BandStats, weights, offsets, ↓reduceIte, h1]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [Fin.sum_univ_succ, errTerm, max_def, abs_eq_max_neg] <;> nlinarith

private theorem band₂_stats {d : ℝ} (h0 : 0.01 ≤ d) (h1 : d < 0.03) :
    BandStats (weights d) (offsets d) 29 50 6.04 := by
  have hsq : d ^ 2 < 0.0009 := by nlinarith
  simp only [BandStats, weights, offsets, ↓reduceIte, not_lt.mpr h0, h1]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [Fin.sum_univ_succ, errTerm, max_def, abs_eq_max_neg] <;> nlinarith

private theorem band₃_stats {d : ℝ} (h0 : 0.03 ≤ d) (h1 : d < 0.06) :
    BandStats (weights d) (offsets d) 9 18 2.02 := by
  have hsq : d ^ 2 < 0.0036 := by nlinarith
  simp only [BandStats, weights, offsets, ↓reduceIte, (show ¬ d < 0.01 by linarith),
    not_lt.mpr h0, h1]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [Fin.sum_univ_succ, errTerm, max_def, abs_eq_max_neg] <;> nlinarith

private theorem band₄_stats {d : ℝ} (h0 : 0.06 ≤ d) (h1 : d ≤ 0.095) :
    BandStats (weights d) (offsets d) 3.5 6.2 0.48 := by
  have hsq : d ^ 2 ≤ 0.009025 := by nlinarith
  simp only [BandStats, weights, offsets, ↓reduceIte, (show ¬ d < 0.01 by linarith),
    (show ¬ d < 0.03 by linarith), not_lt.mpr h0]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [Fin.sum_univ_succ, errTerm, max_def, abs_eq_max_neg] <;> nlinarith

/-! ### Lower bounds for the pole terms at a rescaled parameter -/

/-- At height `0`, the paired kernel at `1 + a` and `1 - δ` is `1 / (a + δ) + 1 / (a + 1 - δ)`. -/
private theorem K_on_axis {a δ : ℝ} (h₁ : 0 < a + δ) (h₂ : 0 < a + 1 - δ) :
    K (1 + a) (1 - δ) 0 = 1 / (a + δ) + 1 / (a + 1 - δ) := by
  have key : ∀ x : ℝ, 0 < x → x / (x ^ 2 + 0 ^ 2) = 1 / x := fun x hx => by
    rw [zero_pow two_ne_zero, add_zero, sq, div_mul_eq_div_div, div_self hx.ne']
  rw [K, show 1 + a - (1 - δ) = a + δ by ring, show 1 + a - 1 + (1 - δ) = a + 1 - δ by ring,
    key _ h₁, key _ h₂]

private theorem sum_K_on_axis {w a : Fin 9 → ℝ} {δ : ℝ} (ha : ∀ i, 0 < a i) (h0 : 0 < δ)
    (h1 : δ < 1) :
    ∑ i, w i * K (1 + a i) (1 - δ) 0 = ∑ i, w i * (1 / (a i + δ) + 1 / (a i + 1 - δ)) :=
  Finset.sum_congr rfl fun i _ => by rw [K_on_axis (by linarith [ha i]) (by linarith [ha i])]

private theorem inv_one_add_ge {x : ℝ} (hx : 0 ≤ x) : 1 - x + x ^ 2 - x ^ 3 ≤ 1 / (1 + x) := by
  rw [le_div_iff₀ (by linarith)]
  nlinarith [pow_nonneg hx 4]

private theorem inv_one_add_le {x : ℝ} (hx : 0 ≤ x) : 1 / (1 + x) ≤ 1 - x + x ^ 2 := by
  rw [div_le_iff₀ (by linarith)]
  nlinarith [pow_nonneg hx 3]

/-- A lower bound for the pole terms with the weights of the range `d < 0.01` taken at
`d = 1.1 δ`, for `0 < δ < 0.001`. -/
private theorem pole_le_small {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 0.001) :
    0.3506 / δ + 1.5 ≤
      1.96992 * (∑ i, weights (1.1 * δ) i * K (1 + offsets (1.1 * δ) i) (1 - δ) 0) -
        1.146444 * ∑ i, weights (1.1 * δ) i / offsets (1.1 * δ) i := by
  have hd : 1.1 * δ < 0.01 := by linarith
  have hd0 : 0 < 1.1 * δ := by positivity
  rw [sum_K_on_axis (offsets_pos hd0) h0 (by linarith)]
  simp only [weights, offsets, ↓reduceIte, hd, Fin.sum_univ_succ, Fin.sum_univ_zero,
    Matrix.cons_val_zero, Matrix.cons_val_succ, add_zero]
  have b6 := inv_one_add_ge (x := 5.6 * δ) (by positivity)
  have b9 := inv_one_add_le (x := 8.9 * δ) (by positivity)
  have b12 := inv_one_add_ge (x := 12.2 * δ) (by positivity)
  have b15 := inv_one_add_le (x := 15.5 * δ) (by positivity)
  have b18 := inv_one_add_ge (x := 18.8 * δ) (by positivity)
  have c1 : 1 / (1 + δ) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have c1' : 1 / (1 + 1 - δ) ≤ 1 / 1.999 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have c2 : 1 / 2.001 ≤ 1 / (2 + δ) := one_div_le_one_div_of_le (by linarith) (by linarith)
  have c2' : 1 / 3 ≤ 1 / (2 + 1 - δ) := one_div_le_one_div_of_le (by linarith) (by linarith)
  have c3 : 1 / (3 + δ) ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have c3' : 1 / (3 + 1 - δ) ≤ 1 / 3.999 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have c4 : 1 / 4.001 ≤ 1 / (4 + δ) := one_div_le_one_div_of_le (by linarith) (by linarith)
  have c4' : 1 / 5 ≤ 1 / (4 + 1 - δ) := one_div_le_one_div_of_le (by linarith) (by linarith)
  have hinv : 0 < 1 / δ := by positivity
  have hcube : δ ^ 3 ≤ 0.000001 * δ := by nlinarith
  have hsq : 0 ≤ δ ^ 2 := sq_nonneg δ
  have e6 : 6 * (1.1 * δ) + 1 - δ = 1 + 5.6 * δ := by ring
  have e9 : 9 * (1.1 * δ) + 1 - δ = 1 + 8.9 * δ := by ring
  have e12 : 12 * (1.1 * δ) + 1 - δ = 1 + 12.2 * δ := by ring
  have e15 : 15 * (1.1 * δ) + 1 - δ = 1 + 15.5 * δ := by ring
  have e18 : 18 * (1.1 * δ) + 1 - δ = 1 + 18.8 * δ := by ring
  rw [e6, e9, e12, e15, e18]
  ring_nf at b6 b9 b12 b15 b18 c1 c1' c2 c2' c3 c3' c4 c4' hinv hcube ⊢
  linarith

/-- A lower bound for the pole terms with the weights of the range `d ≥ 0.06` taken at
`d = 0.9 δ`, for `0.08 < δ < 0.0974`. -/
private theorem pole_le_large {δ : ℝ} (h0 : 0.08 < δ) (h1 : δ < 0.0974) :
    0.149 / δ + 1.29 ≤
      1.96992 * (∑ i, weights (0.9 * δ) i * K (1 + offsets (0.9 * δ) i) (1 - δ) 0) -
        1.146444 * ∑ i, weights (0.9 * δ) i / offsets (0.9 * δ) i := by
  have hδ : 0 < δ := by linarith
  have hd0 : 0 < 0.9 * δ := by positivity
  rw [sum_K_on_axis (offsets_pos hd0) hδ (by linarith)]
  simp only [weights, offsets, ↓reduceIte, (show ¬ 0.9 * δ < 0.01 by linarith),
    (show ¬ 0.9 * δ < 0.03 by linarith), (show ¬ 0.9 * δ < 0.06 by linarith),
    Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, add_zero,
    zero_mul, zero_div]
  have c1 : 1 / 1.07792 ≤ 1 / (2 * (0.9 * δ) + 1 - δ) :=
    one_div_le_one_div_of_le (by linarith) (by linarith)
  have c2 : 1 / (0.62 + δ) ≤ 1 / 0.7 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have c3 : 1 / (0.62 + 1 - δ) ≤ 1 / 1.5226 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hinv : 0 < 1 / δ := by positivity
  ring_nf at c1 c2 c3 hinv ⊢
  linarith

/-! ### Closing the argument -/

private theorem width_le {δ d r s Lg X δm : ℝ} (hδ : 0 < δ) (hds : d = s * δ) (hs : 0 ≤ s)
    (hr : ratio d = r) (hr0 : 0 ≤ r) (hX : X ≤ Lg + 1.74) (hgap : δ * Lg ≤ 1 / 5.558691)
    (hδm : δ ≤ δm) (h : r * s * 5.69693 * (1 / 5.558691 + 1.74 * δm) ≤ 1) :
    ratio d * d * (5.69693 * X) ≤ 1 := by
  rw [hr, hds]
  have h1 : δ * X ≤ 1 / 5.558691 + 1.74 * δm := by
    nlinarith [mul_le_mul_of_nonneg_left hX hδ.le]
  have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ r * s * 5.69693)
  linarith

private theorem gap_lt {δ Lg R c τ : ℝ} (hδ : 0 < δ) (hgap : δ * Lg ≤ 1 / 5.558691)
    (h : 1.94007 / 5.558691 + τ * δ < R + c * δ) : 1.94007 * Lg + τ < R / δ + c := by
  rw [div_add' _ _ _ hδ.ne', lt_div_iff₀ hδ]
  nlinarith

private theorem close_case {ρ : ℂ} {δ d R c₀ A B E L₀ : ℝ} (hρ : riemannZeta ρ = 0)
    (hγ : 6.4 < ρ.im) (hre : ρ.re = 1 - δ) (hb : 1 / 2 < ρ.re) (hd : 0 < d) (hd' : d ≤ 0.095)
    (hw : ratio d * d * (5.69693 * Real.log (4 * ρ.im + 10)) ≤ 1)
    (hpole : R / δ + c₀ ≤
      1.96992 * (∑ i, weights d i * K (1 + offsets d i) (1 - δ) 0) -
        1.146444 * ∑ i, weights d i / offsets d i)
    (hst : BandStats (weights d) (offsets d) A B E) (hL : 1 ≤ L₀) (hLγ : L₀ ≤ ρ.im)
    (hnum : 1.94007 * Real.log ρ.im + tail A B E L₀ < R / δ + c₀) : False := by
  have hk := zero_term_le hρ hγ hb hd hd' hw
  have hc := archimedean_le (offsets_pos hd) hL hLγ hst
  rw [hre] at hk
  have hP : P 1 = 1.96992 := by norm_num [P]
  rw [hP] at hk
  linarith

/-- No zero `ρ` with `Im ρ > 6.4` has `(1 - Re ρ) log (Im ρ) ≤ 1 / 5.558691`. -/
private theorem no_zero_between {ρ : ℂ} (hρ : riemannZeta ρ = 0) (hγ : 6.4 < ρ.im)
    (hgap : (1 - ρ.re) * Real.log ρ.im ≤ 1 / 5.558691) : False := by
  obtain ⟨δ, hδdef⟩ : ∃ δ, δ = 1 - ρ.re := ⟨_, rfl⟩
  have hre : ρ.re = 1 - δ := by linarith
  rw [← hδdef] at hgap
  have hlt : ρ.re < 1 := lt_of_not_ge fun h => riemannZeta_ne_zero_of_one_le_re h hρ
  have hδ : 0 < δ := by linarith
  have hLg := log_gt_of_gt hγ
  have hγ0 : 0 < ρ.im := by linarith
  have hK : 1 / 5.69693 < δ * Real.log ρ.im := by
    have h := (kadiri_zero_free_region_refined ρ (by rw [abs_of_pos hγ0]; linarith)).mt
      (not_not.mpr hρ)
    rw [abs_of_pos hγ0, not_le] at h
    have h' : 1 / (5.69693 * Real.log ρ.im) < δ := by linarith
    rw [div_lt_iff₀ (mul_pos (by norm_num) (by linarith))] at h'
    linarith
  have hδ1 : δ < 0.0974 := by linarith [mul_le_mul_of_nonneg_left hLg.le hδ.le]
  have hb : 1 / 2 < ρ.re := by linarith
  have h4 := log_four_mul_add_le hγ
  rcases lt_or_ge δ 0.001 with hA | hA
  · have hd : 0 < 1.1 * δ := by positivity
    exact close_case hρ hγ hre hb hd (by linarith)
      (width_le hδ rfl (by norm_num)
        (show ratio (1.1 * δ) = 0.854 by simp [ratio, show 1.1 * δ < 0.01 by linarith])
        (by norm_num) h4 hgap hA.le (by norm_num))
      (pole_le_small hδ hA) (band₁_stats hd (by linarith)) (by norm_num)
      (two_pow_le_of_gap 25 hγ0 hδ.le hK (by push_cast; nlinarith))
      (gap_lt hδ hgap (by norm_num [tail]; linarith))
  rcases lt_or_ge δ 0.01 with hB | hB
  · exact close_case hρ hγ hre hb hδ (by linarith)
      (width_le hδ (by ring) zero_le_one (show ratio δ = 0.854 by simp [ratio, hB])
        (by norm_num) h4 hgap hB.le (by norm_num))
      (weighted_pole hδ (by linarith)) (band₁_stats hδ hB) (by norm_num)
      (two_pow_le_of_gap 25 hγ0 hδ.le hK (by push_cast; nlinarith))
      (gap_lt hδ hgap (by
        rw [show poleRate δ = 0.34718 by simp [poleRate, hB],
          show poleConstant δ = 1.5 by simp [poleConstant, show δ < 0.06 by linarith]]
        norm_num [tail]
        linarith))
  rcases lt_or_ge δ 0.03 with hC | hC
  · exact close_case hρ hγ hre hb hδ (by linarith)
      (width_le hδ (by ring) zero_le_one
        (show ratio δ = 0.662 by simp [ratio, hC, show ¬ δ < 0.01 by linarith])
        (by norm_num) h4 hgap hC.le (by norm_num))
      (weighted_pole hδ (by linarith)) (band₂_stats hB hC) (by norm_num)
      (two_pow_le_of_gap 8 hγ0 hδ.le hK (by push_cast; nlinarith))
      (gap_lt hδ hgap (by
        rw [show poleRate δ = 0.31641 by simp [poleRate, hC, show ¬ δ < 0.01 by linarith],
          show poleConstant δ = 1.5 by simp [poleConstant, show δ < 0.06 by linarith]]
        norm_num [tail]
        linarith))
  have hr3 : ∀ {u : ℝ}, 0.03 ≤ u → ratio u = 0.514 := fun {u} hu => by
    simp [ratio, show ¬ u < 0.01 by linarith, show ¬ u < 0.03 by linarith]
  rcases lt_or_ge δ 0.04 with hD | hD
  · exact close_case hρ hγ hre hb hδ (by linarith)
      (width_le hδ (by ring) zero_le_one (hr3 hC) (by norm_num) h4 hgap (show δ ≤ 0.06 by linarith)
        (by norm_num))
      (weighted_pole hδ (by linarith)) (band₃_stats hC (by linarith)) (by norm_num)
      (two_pow_le_of_gap 6 hγ0 hδ.le hK (by push_cast; nlinarith))
      (gap_lt hδ hgap (by
        rw [show poleRate δ = 0.27016 by
            simp [poleRate, show ¬ δ < 0.01 by linarith, show ¬ δ < 0.03 by linarith,
              show δ < 0.06 by linarith],
          show poleConstant δ = 1.5 by simp [poleConstant, show δ < 0.06 by linarith]]
        norm_num [tail]
        linarith))
  rcases lt_or_ge δ 0.06 with hE | hE
  · exact close_case hρ hγ hre hb hδ (by linarith)
      (width_le hδ (by ring) zero_le_one (hr3 hC) (by norm_num) h4 hgap hE.le (by norm_num))
      (weighted_pole hδ (by linarith)) (band₃_stats hC hE) (by norm_num)
      (two_pow_le_of_gap 4 hγ0 hδ.le hK (by push_cast; nlinarith))
      (gap_lt hδ hgap (by
        rw [show poleRate δ = 0.27016 by
            simp [poleRate, show ¬ δ < 0.01 by linarith, show ¬ δ < 0.03 by linarith, hE],
          show poleConstant δ = 1.5 by simp [poleConstant, hE]]
        norm_num [tail]
        linarith))
  rcases le_or_gt δ 0.08 with hF | hF
  · exact close_case hρ hγ hre hb hδ (by linarith)
      (width_le hδ (by ring) zero_le_one (hr3 (by linarith)) (by norm_num) h4 hgap hF
        (by norm_num))
      (weighted_pole hδ (by linarith)) (band₄_stats hE (by linarith)) (by norm_num)
      (two_pow_le_of_gap 3 hγ0 hδ.le hK (by push_cast; nlinarith))
      (gap_lt hδ hgap (by
        rw [show poleRate δ = 0.1866 by
            simp [poleRate, show ¬ δ < 0.01 by linarith, show ¬ δ < 0.03 by linarith,
              show ¬ δ < 0.06 by linarith],
          show poleConstant δ = 1.2 by simp [poleConstant, show ¬ δ < 0.06 by linarith]]
        norm_num [tail]
        linarith))
  · have hd : 0 < 0.9 * δ := by positivity
    exact close_case hρ hγ hre hb hd (by linarith)
      (width_le hδ rfl (by norm_num) (hr3 (by linarith)) (by norm_num) h4 hgap hδ1.le
        (by norm_num))
      (pole_le_large hF hδ1) (band₄_stats (by linarith) (by linarith)) (by norm_num) hγ.le
      (gap_lt hδ hgap (by norm_num [tail]; linarith))

/-- The constant `5.558691` is admissible. -/
private theorem isAdmissibleConstant_5558691 : IsAdmissibleConstant 5.558691 := by
  refine ⟨by norm_num, fun s hs hζ => ?_⟩
  obtain ⟨ht, hσ⟩ := hs
  unfold classicalZeroFreeThreshold at hσ
  have hL2 : Real.log 2 ≤ Real.log |s.im| := Real.log_le_log (by norm_num) ht
  have hLpos : 0 < Real.log |s.im| := lt_of_lt_of_le (Real.log_pos (by norm_num)) hL2
  obtain ⟨ρ, hρ, hre, him⟩ : ∃ ρ : ℂ, riemannZeta ρ = 0 ∧ ρ.re = s.re ∧ ρ.im = |s.im| := by
    rcases le_total 0 s.im with h | h
    · exact ⟨s, hζ, rfl, (abs_of_nonneg h).symm⟩
    · exact ⟨(starRingEnd ℂ) s, by rw [riemannZeta_conj, hζ, map_zero], conj_re s,
        by rw [conj_im, abs_of_nonpos h]⟩
  rcases le_or_gt ρ.im 6.4 with hlow | hhigh
  · have hpos : 0 < s.re := by
      have : 1 / (5.558691 * Real.log |s.im|) < 1 := by
        rw [div_lt_one (mul_pos (by norm_num) hLpos)]
        linarith [Real.log_two_gt_d9]
      linarith
    have hρim : |ρ.im| ≤ 6.4 := by
      rw [abs_of_nonneg (by rw [him]; exact abs_nonneg _)]
      exact hlow
    exact zeta_ne_zero_low (by rw [hre]; exact hpos) hρim hρ
  · refine no_zero_between hρ hhigh ?_
    rw [hre, him]
    have h1 : 1 - s.re < 1 / (5.558691 * Real.log |s.im|) := by linarith
    rw [lt_div_iff₀ (mul_pos (by norm_num) hLpos)] at h1
    linarith

end MTY2022Region

/--
The statement that `classicalZeroFreeRegionConstant ≤ 5.558691` (`upperBound_MTY2022`). The constant
$C_8$ on the left is the infimum of the real numbers $R > 0$ such that $\zeta(\sigma + it) \ne 0$
whenever $|t| \ge 2$ and $\sigma > 1 - 1/(R \log |t|)$.

Record 8a of Optimization Constants in Mathematics (teorth/optimizationproblems at commit 2c1968cd,
26 September 2026) lists the bound $C_8 \le 5.558691$, with reference [MTY2022] (arXiv:2212.06867),
since published in *Res. Number Theory* 10 (2024), paper 11.

Mossinghoff, Trudgian and Yang (2024; arXiv:2212.06867, abstract) prove that the zeta function has
no zero $\sigma + it$ with $|t| \ge 2$ and $\sigma \ge 1 - 1/(5.558691 \log |t|)$.

Source: M. J. Mossinghoff, T. S. Trudgian and A. Yang, Explicit zero-free regions for the Riemann
zeta-function, Res. Number Theory 10 (2024), no. 1, paper no. 11,
https://doi.org/10.1007/s40993-023-00498-y.
-/
theorem upperBound_MTY2022_holds : upperBound_MTY2022 :=
  csInf_le ⟨0, fun _ hR => hR.1.le⟩ MTY2022Region.isAdmissibleConstant_5558691

end MathlibExt.NumberTheory.ClassicalZeroFreeRegionConstantWanted
