/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# A logarithmic lower bound for the complete elliptic integral of the first kind

For `0 < k < 1` and `k' = √(1 - k ^ 2)`, the complete elliptic integral of the first kind satisfies
`K(k) + log k' ≥ log 4`.

For `b > 0` let `I(b)` be the integral of `1 / √(cos² φ + b² sin² φ)` over `[0, π / 2]`, so that
`K(k) = I(k')`. The proof shows that `log b + I(b)` is monotone in `b > 0`, and that
`I(c) ≥ log (4 / c) / √(1 + c)` for `c > 0`. The bound follows as `c` decreases to `0`.

## References

* NIST, *Digital Library of Mathematical Functions*, §19.9(i), (19.9.1) (not read; unverified).
-/

public section

namespace MathlibExt.Analysis.SpecialFunctions

open Real Set Filter Topology intervalIntegral

-- The radicand `cos² φ + b² sin² φ` is positive for `b > 0`.
private lemma radicand_pos {b : ℝ} (hb : 0 < b) (φ : ℝ) : 0 < cos φ ^ 2 + b ^ 2 * sin φ ^ 2 := by
  rcases eq_or_ne (sin φ) 0 with h | h
  · have h₁ := sin_sq_add_cos_sq φ
    rw [h] at h₁ ⊢
    nlinarith
  · positivity

-- The square root of the radicand.
private noncomputable def root (b φ : ℝ) : ℝ := √(cos φ ^ 2 + b ^ 2 * sin φ ^ 2)

private lemma root_pos {b : ℝ} (hb : 0 < b) (φ : ℝ) : 0 < root b φ := sqrt_pos.2 (radicand_pos hb φ)

private lemma root_sq {b : ℝ} (hb : 0 < b) (φ : ℝ) :
    root b φ ^ 2 = cos φ ^ 2 + b ^ 2 * sin φ ^ 2 := sq_sqrt (radicand_pos hb φ).le

private lemma continuous_root (b : ℝ) : Continuous (root b) := by
  unfold root
  fun_prop

private lemma continuous_inv_root {b : ℝ} (hb : 0 < b) : Continuous fun φ => 1 / root b φ :=
  continuous_const.div (continuous_root b) fun φ => (root_pos hb φ).ne'

private lemma hasDerivAt_root {b : ℝ} (hb : 0 < b) (φ : ℝ) :
    HasDerivAt (root b) (-(1 - b ^ 2) * cos φ * sin φ / root b φ) φ := by
  have h₁ : HasDerivAt (fun φ => cos φ ^ 2 + b ^ 2 * sin φ ^ 2)
      (2 * cos φ * -sin φ + b ^ 2 * (2 * sin φ * cos φ)) φ := by
    have h := (HasDerivAt.pow (hasDerivAt_cos φ) 2).add
      ((HasDerivAt.pow (hasDerivAt_sin φ) 2).const_mul (b ^ 2))
    convert h using 1
    simp
  have h₂ : HasDerivAt (root b) ((2 * cos φ * -sin φ + b ^ 2 * (2 * sin φ * cos φ)) /
      (2 * root b φ)) φ := h₁.sqrt (radicand_pos hb φ).ne'
  convert h₂ using 1
  have := (root_pos hb φ).ne'
  field_simp
  ring

-- The function `log (cos + root)`, whose derivative is `(cos - 1 / root) / sin` where `sin` is not
-- `0`, written without the division by `sin`.
private lemma hasDerivAt_log_add {b : ℝ} (hb : 0 < b) {φ : ℝ} (hφ : 0 ≤ cos φ) :
    HasDerivAt (fun φ => log (cos φ + root b φ))
      ((-sin φ + -(1 - b ^ 2) * cos φ * sin φ / root b φ) / (cos φ + root b φ)) φ :=
  ((hasDerivAt_cos φ).add (hasDerivAt_root hb φ)).log
    (add_pos_of_nonneg_of_pos hφ (root_pos hb φ)).ne'

-- `sin φ` times the derivative of `log (cos + root)` is `cos φ - 1 / root`.
private lemma sin_mul_deriv {b : ℝ} (hb : 0 < b) {φ : ℝ} (hφ : 0 ≤ cos φ) :
    sin φ * ((-sin φ + -(1 - b ^ 2) * cos φ * sin φ / root b φ) / (cos φ + root b φ)) =
      cos φ - 1 / root b φ := by
  have h₁ := (root_pos hb φ).ne'
  have h₂ := (add_pos_of_nonneg_of_pos hφ (root_pos hb φ)).ne'
  have h₃ := root_sq hb φ
  have h₄ := sin_sq_add_cos_sq φ
  have h₅ : (cos φ - 1 / root b φ) * (cos φ + root b φ) * root b φ =
      sin φ * (-sin φ * root b φ + -(1 - b ^ 2) * cos φ * sin φ) := by
    field_simp
    linear_combination (cos φ) * h₃ + (root b φ + cos φ) * h₄
  rw [← mul_div_assoc, div_eq_iff h₂]
  refine mul_right_cancel₀ h₁ ?_
  rw [h₅, mul_assoc, add_mul, div_mul_cancel₀ _ h₁]

-- `1 / root` is integrable on `[α, β]`.
private lemma integrableOn_inv_root {b : ℝ} (hb : 0 < b) (α β : ℝ) :
    MeasureTheory.IntegrableOn (fun φ => 1 / root b φ) (Icc α β) :=
  (continuous_inv_root hb).continuousOn.integrableOn_Icc

private lemma cos_nonneg' {φ : ℝ} (h : φ ∈ Icc 0 (π / 2)) : 0 ≤ cos φ :=
  cos_nonneg_of_mem_Icc ⟨by linarith [h.1, pi_pos], h.2⟩

private lemma root_zero (b : ℝ) : root b 0 = 1 := by simp [root]

private lemma root_pi_div_two {b : ℝ} (hb : 0 < b) : root b (π / 2) = b := by
  simp [root, sqrt_sq hb.le]

-- The function `b ↦ log b + ∫ 1 / root b` is monotone for `b > 0`.
private lemma log_add_integral_mono {b c : ℝ} (hc : 0 < c) (hcb : c ≤ b) :
    log c + ∫ φ in (0 : ℝ)..(π / 2), 1 / root c φ ≤
      log b + ∫ φ in (0 : ℝ)..(π / 2), 1 / root b φ := by
  have hb := hc.trans_le hcb
  have hπ : (0 : ℝ) ≤ π / 2 := by positivity
  have h := integral_le_sub_of_hasDeriv_right_of_le hπ
    (g := fun φ => log (cos φ + root b φ) - log (cos φ + root c φ))
    (φ := fun φ => 1 / root c φ - 1 / root b φ)
    (fun φ hφ => ((hasDerivAt_log_add hb (cos_nonneg' hφ)).sub
      (hasDerivAt_log_add hc (cos_nonneg' hφ))).continuousAt.continuousWithinAt)
    (fun φ hφ => ((hasDerivAt_log_add hb (cos_nonneg' (Ioo_subset_Icc_self hφ))).sub
      (hasDerivAt_log_add hc (cos_nonneg' (Ioo_subset_Icc_self hφ)))).hasDerivWithinAt)
    ((integrableOn_inv_root hc _ _).sub (integrableOn_inv_root hb _ _)) fun φ hφ => ?_
  · rw [integral_sub ((continuous_inv_root hc).intervalIntegrable _ _)
      ((continuous_inv_root hb).intervalIntegrable _ _)] at h
    simp only [root_zero, root_pi_div_two hb, root_pi_div_two hc, cos_pi_div_two, zero_add,
      sub_self, sub_zero] at h
    linarith
  · have hcos := cos_nonneg' (Ioo_subset_Icc_self hφ)
    have hsin : 0 < sin φ := sin_pos_of_pos_of_lt_pi hφ.1 (by linarith [hφ.2, pi_pos])
    have hle : 1 / root b φ ≤ 1 / root c φ := by
      refine one_div_le_one_div_of_le (root_pos hc φ) (sqrt_le_sqrt ?_)
      gcongr
    have h₁ := sin_mul_deriv hb hcos
    have h₂ := sin_mul_deriv hc hcos
    refine le_of_mul_le_mul_left ?_ hsin
    refine (mul_le_of_le_one_left (sub_nonneg.2 hle) (sin_le_one φ)).trans_eq ?_
    linear_combination h₂ - h₁

-- A lower bound for the integral. With `r = √(1 + c)`, the integrand is at least `1 / (r * cos)` up
-- to the angle with the sine `1 / r`, and at least `1 / (r * sin * root)` after it.
private lemma log_le_integral {c : ℝ} (hc : 0 < c) :
    1 / √(1 + c) * log (4 / c) ≤ ∫ φ in (0 : ℝ)..(π / 2), 1 / root c φ := by
  have hr : 1 < √(1 + c) := by
    rw [lt_sqrt zero_le_one]
    linarith
  have hr2 : √(1 + c) ^ 2 = 1 + c := sq_sqrt (by positivity)
  have hq2 : √c ^ 2 = c := sq_sqrt hc.le
  have hq : 0 < √c := sqrt_pos.2 hc
  set r := √(1 + c) with hrdef
  set q := √c with hqdef
  have hr0 : 0 < r := one_pos.trans hr
  have h1r : 1 / r ≤ 1 := (div_le_one hr0).2 hr.le
  let α := arcsin (1 / r)
  have hα0 : 0 < α := arcsin_pos.2 (by positivity)
  have hα1 : α < π / 2 := arcsin_lt_pi_div_two.2 ((div_lt_one hr0).2 hr)
  have hsinα : sin α = 1 / r := sin_arcsin (by linarith [one_div_pos.2 hr0]) h1r
  have hcosα : cos α = q / r := by
    rw [show cos α = √(1 - (1 / r) ^ 2) from cos_arcsin _,
      sqrt_eq_iff_mul_self_eq_of_pos (by positivity)]
    field_simp
    linarith
  have hrootα : root c α = q := by
    rw [root, hsinα, hcosα, sqrt_eq_iff_mul_self_eq_of_pos hq]
    field_simp
    rw [hr2]
    linear_combination c * hq2
  have hcosα0 : 0 < cos α := by rw [hcosα]; positivity
  have h₁ : 1 / r * (log (1 + sin α) - log (cos α)) ≤ ∫ φ in (0 : ℝ)..α, 1 / root c φ := by
    have hd (φ : ℝ) (hφ : φ ∈ Icc 0 α) :
        0 < cos φ ∧ HasDerivAt (fun φ => 1 / r * (log (1 + sin φ) - log (cos φ)))
          (1 / r * (cos φ / (1 + sin φ) - -sin φ / cos φ)) φ := by
      have hcos : 0 < cos φ := cos_pos_of_mem_Ioo ⟨by linarith [hφ.1, pi_pos], hφ.2.trans_lt hα1⟩
      have hsin : 0 ≤ sin φ := sin_nonneg_of_mem_Icc ⟨hφ.1, by linarith [hφ.2, pi_pos]⟩
      exact ⟨hcos, ((((hasDerivAt_sin φ).const_add 1).log (by positivity)).sub
        ((hasDerivAt_cos φ).log hcos.ne')).const_mul _⟩
    have h := sub_le_integral_of_hasDeriv_right_of_le hα0.le
      (fun φ hφ => (hd φ hφ).2.continuousAt.continuousWithinAt)
      (fun φ hφ => (hd φ (Ioo_subset_Icc_self hφ)).2.hasDerivWithinAt)
      (integrableOn_inv_root hc _ _) fun φ hφ => ?_
    · simpa using h
    · have hcos := (hd φ (Ioo_subset_Icc_self hφ)).1
      have hsin : 0 ≤ sin φ := sin_nonneg_of_mem_Icc ⟨hφ.1.le, by linarith [hφ.2, pi_pos]⟩
      have hs := sin_sq_add_cos_sq φ
      have hle : cos α ≤ cos φ :=
        cos_le_cos_of_nonneg_of_le_pi hφ.1.le (by linarith [pi_pos]) hφ.2.le
      have hc2 : c / (1 + c) ≤ cos φ ^ 2 := by
        rw [← hr2, ← hq2, ← div_pow, ← hcosα]
        gcongr
      rw [div_le_iff₀ (by positivity)] at hc2
      have hroot : root c φ ≤ r * cos φ := by
        rw [root, sqrt_le_left (by positivity), mul_pow, hr2]
        nlinarith
      calc 1 / r * (cos φ / (1 + sin φ) - -sin φ / cos φ) = 1 / (r * cos φ) := by
            field_simp
            linear_combination hs
        _ ≤ 1 / root c φ := one_div_le_one_div_of_le (root_pos hc φ) hroot
  have h₂ : 1 / r * (-log c - (log (sin α) - log (cos α + root c α))) ≤
      ∫ φ in α..(π / 2), 1 / root c φ := by
    have hd (φ : ℝ) (hφ : φ ∈ Icc α (π / 2)) :
        0 < sin φ ∧ 0 ≤ cos φ ∧
          HasDerivAt (fun φ => 1 / r * (log (sin φ) - log (cos φ + root c φ)))
            (1 / r * (cos φ / sin φ - (-sin φ + -(1 - c ^ 2) * cos φ * sin φ / root c φ) /
              (cos φ + root c φ))) φ := by
      have hsin : 0 < sin φ := sin_pos_of_pos_of_lt_pi (hα0.trans_le hφ.1)
        (by linarith [hφ.2, pi_pos])
      have hcos := cos_nonneg' ⟨hα0.le.trans hφ.1, hφ.2⟩
      exact ⟨hsin, hcos, (((hasDerivAt_sin φ).log hsin.ne').sub
        (hasDerivAt_log_add hc hcos)).const_mul _⟩
    have h := sub_le_integral_of_hasDeriv_right_of_le hα1.le
      (fun φ hφ => (hd φ hφ).2.2.continuousAt.continuousWithinAt)
      (fun φ hφ => (hd φ (Ioo_subset_Icc_self hφ)).2.2.hasDerivWithinAt)
      (integrableOn_inv_root hc _ _) fun φ hφ => ?_
    · rw [← mul_sub] at h
      simpa [root_pi_div_two hc] using h
    · obtain ⟨hsin, hcos, -⟩ := hd φ (Ioo_subset_Icc_self hφ)
      have hle : 1 / r ≤ sin φ := by
        rw [← hsinα]
        exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) hφ.2.le hφ.1.le
      have h₀ := sin_mul_deriv hc hcos
      have hpos := root_pos hc φ
      calc _ = 1 / r * (1 / root c φ / sin φ) := by
            refine congrArg (1 / r * ·) ((eq_div_iff hsin.ne').2 ?_)
            rw [sub_mul, div_mul_cancel₀ _ hsin.ne', mul_comm _ (sin φ), h₀, sub_sub_cancel]
        _ = 1 / r / sin φ * (1 / root c φ) := by ring
        _ ≤ 1 * (1 / root c φ) := by
            gcongr
            exact (div_le_one hsin).2 hle
        _ = 1 / root c φ := one_mul _
  rw [← integral_add_adjacent_intervals ((continuous_inv_root hc).intervalIntegrable 0 α)
    ((continuous_inv_root hc).intervalIntegrable α _)]
  refine le_trans ?_ (add_le_add h₁ h₂)
  rw [← mul_add]
  gcongr
  rw [hrootα, hsinα, hcosα]
  have h₃ : 1 + 1 / r = (r + 1) / r := by field_simp
  have h₄ : q / r + q = q * (r + 1) / r := by field_simp; ring
  have h₅ : 4 / c = (2 / q) ^ 2 := by rw [div_pow, hq2]; norm_num
  have h₆ : log c = 2 * log q := by rw [← hq2, log_pow]; norm_num
  have h₇ : log 2 ≤ log (r + 1) := log_le_log two_pos (by linarith)
  rw [h₃, h₄, h₅, h₆, log_pow, log_div (by positivity) hr0.ne', log_div hq.ne' hr0.ne',
    log_div one_ne_zero hr0.ne', log_div (by positivity) hr0.ne', log_mul hq.ne' (by positivity),
    log_div two_ne_zero hq.ne', log_one]
  push_cast
  linarith

/-- **A logarithmic lower bound for the complete elliptic integral of the first kind.** For a
real modulus $0 < k < 1$, put $k' = \sqrt{1 - k^2}$. The complete elliptic integral of the first
kind

$$K(k) = \int_0^{\pi/2} \frac{d\varphi}{\sqrt{1 - k^2 \sin^2 \varphi}}$$

satisfies

$$K(k) + \log k' \ge \log 4.$$

Here $\log$ is the natural logarithm.

Source: [NIST, *Digital Library of Mathematical Functions* (§19.2(ii), (19.2.4) and (19.2.8);
§19.9(i), (19.9.1)) (not read; unverified)][nistdlmf]. -/
theorem log_four_le_completeEllipticK_add_log {k : ℝ} (hk₀ : 0 < k) (hk₁ : k < 1) :
    Real.log 4 ≤ (∫ φ in (0 : ℝ)..(Real.pi / 2), 1 / Real.sqrt (1 - k ^ 2 * Real.sin φ ^ 2)) +
      Real.log (Real.sqrt (1 - k ^ 2)) := by
  have hk' : 0 < 1 - k ^ 2 := by nlinarith
  set b := √(1 - k ^ 2) with hb
  have hb0 : 0 < b := sqrt_pos.2 hk'
  have hb2 : b ^ 2 = 1 - k ^ 2 := sq_sqrt hk'.le
  have hroot (φ : ℝ) : √(1 - k ^ 2 * sin φ ^ 2) = root b φ := by
    rw [root, hb2, cos_sq']
    ring_nf
  simp only [hroot]
  have hlim : Tendsto (fun c : ℝ => 1 / √(1 + c) * Real.log 4 + c * Real.log c) (𝓝[>] 0)
      (𝓝 (Real.log 4)) := by
    have h : ContinuousAt (fun c : ℝ => 1 / √(1 + c) * Real.log 4 + c * Real.log c) 0 := by
      refine ContinuousAt.add ?_ continuous_mul_log.continuousAt
      refine ContinuousAt.mul ?_ continuousAt_const
      exact continuousAt_const.div (by fun_prop) (by simp)
    simpa using h.tendsto.mono_left nhdsWithin_le_nhds
  refine le_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsGT (lt_min hb0 one_pos)] with c hc
  have hc0 := hc.1
  have hcb : c ≤ b := (hc.2.trans_le (min_le_left _ _)).le
  have hc1 : c < 1 := hc.2.trans_le (min_le_right _ _)
  have h₁ := log_add_integral_mono hc0 hcb
  have h₂ := log_le_integral hc0
  rw [Real.log_div (by norm_num) hc0.ne', mul_sub] at h₂
  have h₃ : 1 - 1 / √(1 + c) ≤ c := by
    have h : √(1 + c) ≤ 1 + c := by
      rw [sqrt_le_left (by positivity)]
      nlinarith
    have h' : 1 / (1 + c) ≤ 1 / √(1 + c) := one_div_le_one_div_of_le (by positivity) h
    have h'' : 1 - c ≤ 1 / (1 + c) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    linarith
  have h₄ : c * Real.log c ≤ (1 - 1 / √(1 + c)) * Real.log c :=
    mul_le_mul_of_nonpos_right h₃ (Real.log_nonpos hc0.le hc1.le)
  linarith

end MathlibExt.Analysis.SpecialFunctions
