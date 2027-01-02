/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.FractalUncertainty.ShellEstimates
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Poisson extension along real lines

The estimate for each annulus has two summable terms. Its central moment controls the
value above the origin, while moving the base point contributes a geometric error.
-/

open MeasureTheory Set Metric Filter
open scoped Real

namespace FractalUncertainty

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {R D m : ℝ} {f : E → ℝ}

/-- The unnormalized Poisson extension at `x + i y`, with mass `π` on each line. -/
@[expose] public noncomputable def lineAverage (f : E → ℝ) (x y : E) : ℝ :=
  ∫ t : ℝ, f (x + t • y) * (1 + t ^ 2)⁻¹

private lemma cauchy_bound {g : ℝ → ℝ} {a A B : ℝ} (ha : 0 < a) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hu : ∀ t, |g t| ≤ A) (hv : ∀ t, |g t| ≤ B * (a * t) ^ 2) :
    |∫ t, g t * (1 + t ^ 2)⁻¹| ≤ (A + B) * a * π := by
  let W := (A + B) * a ^ 2
  have hi := (integrable_inv_one_add_mul_sq ha.ne').const_mul W
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le hi ?_).trans_eq ?_
  · refine Eventually.of_forall fun t ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < (1 + t ^ 2)⁻¹),
      ← div_eq_mul_inv, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
    have hc := mul_le_mul_of_nonneg_right (hu t) (sq_nonneg (a * t))
    unfold W
    linarith [hv t, mul_nonneg (add_nonneg hA hB) (sq_nonneg a)]
  · rw [integral_const_mul, integral_univ_inv_one_add_mul_sq, abs_of_pos ha]
    unfold W
    field_simp

private lemma cauchy_gap {g : ℝ → ℝ} {A r s : ℝ} (hr : 0 < r) (hs : 0 < s) (hA : 0 ≤ A)
    (hu : ∀ t, |g t| ≤ A) (hz : ∀ t : ℝ, |t| * r < s / 4 → g t = 0) :
    |∫ t, g t * (1 + t ^ 2)⁻¹| ≤ 17 * A * (r / s) * π := by
  have he (t : ℝ) : |g t| ≤ 16 * A * (r / s * t) ^ 2 := by
    by_cases ht : |t| * r < s / 4
    · rw [hz t ht, abs_zero]
      positivity
    have hh : 1 / 4 ≤ |r / s * t| := by
      rw [abs_mul, abs_of_pos (div_pos hr hs), div_mul_eq_mul_div, le_div_iff₀ hs]
      linarith
    have hh' := (sq_le_sq.mpr (by rwa [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)] :
      |1 / 4| ≤ |r / s * t|))
    refine (hu t).trans ?_
    linarith [mul_le_mul_of_nonneg_right hh' hA]
  exact (cauchy_bound (div_pos hr hs) hA (by positivity) hu he).trans_eq (by ring)

namespace Shell

/-- The Poisson integral of a shell converges absolutely at every pair of real vectors. -/
public lemma integrable_average (h : Shell R D m f) (x y : E) :
    Integrable (fun t : ℝ ↦ f (x + t • y) * (1 + t ^ 2)⁻¹) := by
  exact integrable_inv_one_add_sq.bdd_mul (c := R * D)
    (h.smooth.continuous.comp (by fun_prop : Continuous fun t : ℝ ↦ x + t • y)).aestronglyMeasurable
    (Eventually.of_forall fun t ↦ h.size _)

private lemma average_zero (h : Shell R D m f) (hR : 0 < R) (hm : 0 < m)
    {y : E} (hy : y ≠ 0) :
    |lineAverage f 0 y| ≤ m * ‖y‖ := by
  have hmom := h.moment y
  unfold lineMoment at hmom
  have hi := Integrable.of_integral_ne_zero (hmom.trans_ne
    (mul_ne_zero (neg_ne_zero.mpr hm.ne') (norm_ne_zero_iff.mpr hy)))
  have hneg : lineAverage f 0 y ≤ 0 :=
    integral_nonpos (fun _ ↦ mul_nonpos_of_nonpos_of_nonneg (h.nonpos _) (by positivity))
  rw [abs_of_nonpos hneg, neg_le, ← neg_mul, ← hmom]
  apply integral_mono hi (h.integrable_average 0 y)
  intro t
  dsimp only
  rw [zero_add, ← div_eq_mul_inv]
  by_cases ht : t = 0
  · have hz : f 0 = 0 := by
      have hn : (0 : E) ∉ tsupport f := by
        intro hmem
        exact (half_pos hR).not_ge (by simpa using (h.support hmem).1)
      exact image_eq_zero_of_notMem_tsupport hn
    simp [ht, hz]
  rw [div_le_div_iff₀ (sq_pos_of_ne_zero ht) (by positivity)]
  linarith [h.nonpos (t • y)]

private lemma average_small (h : Shell R D m f) (hR : 0 < R) (hD : 0 ≤ D) (hm : 0 < m)
    {x y : E} (hx : ‖x‖ ≤ R / 4) (hy : y ≠ 0) :
    |lineAverage f x y| ≤ (m + 17 * π * D * (‖x‖ / R)) * ‖y‖ := by
  let g := fun t : ℝ ↦ f (x + t • y) - f (0 + t • y)
  have hu (t : ℝ) : |g t| ≤ D * ‖x‖ := by
    simpa only [g, zero_add, add_sub_cancel_right] using h.sub_le hR (0 + t • y) (x + t • y)
  have hz (t : ℝ) (ht : |t| * ‖y‖ < R / 4) : g t = 0 := by
    have hv : ‖t • y‖ < R / 4 := by rwa [norm_smul, Real.norm_eq_abs]
    have h0 (v : E) (hsmall : ‖v‖ < R / 2) : f v = 0 :=
      image_eq_zero_of_notMem_tsupport fun hn ↦ hsmall.not_ge (h.support hn).1
    unfold g
    rw [zero_add, h0 _ (by linarith [norm_add_le x (t • y)]), h0 _ (by linarith), sub_zero]
  have he := cauchy_gap (norm_pos_iff.mpr hy) hR (by positivity) hu hz
  have hid : lineAverage f x y - lineAverage f 0 y = ∫ t, g t * (1 + t ^ 2)⁻¹ := by
    unfold lineAverage
    rw [← integral_sub (h.integrable_average x y) (h.integrable_average 0 y)]
    simp only [g, sub_mul]
  rw [← hid] at he
  have hh := h.average_zero hR hm hy
  simp only [div_eq_mul_inv] at he ⊢
  exact abs_le.mpr ⟨by linarith [(abs_le.mp hh).1, (abs_le.mp he).1],
    by linarith [(abs_le.mp hh).2, (abs_le.mp he).2]⟩

private lemma average_middle (h : Shell R D m f) (hR : 0 < R) (hD : 0 ≤ D)
    (x : E) {y : E} (hy : y ≠ 0) :
    |lineAverage f x y - π * f x| ≤ 3 * D * ‖y‖ * π := by
  let g := fun t : ℝ ↦ f (x + t • y) + f (x - t • y) - 2 * f x
  have hu (t : ℝ) : |g t| ≤ 4 * R * D := by
    unfold g
    have h₁ := abs_le.mp (h.size (x + t • y))
    have h₂ := abs_le.mp (h.size (x - t • y))
    have h₃ := abs_le.mp (h.size x)
    exact abs_le.mpr ⟨by linarith [h₁.1, h₂.1, h₃.2], by linarith [h₁.2, h₂.2, h₃.1]⟩
  have hv (t : ℝ) : |g t| ≤ 2 * R * D * (‖y‖ / R * t) ^ 2 := by
    refine (h.second_difference hR hD x (t • y)).trans_eq ?_
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    field_simp
  have he := cauchy_bound (div_pos (norm_pos_iff.mpr hy) hR) (by positivity) (by positivity) hu hv
  let F := fun t : ℝ ↦ f (x + t • y) * (1 + t ^ 2)⁻¹
  have hi : Integrable F := h.integrable_average x y
  have hid : (∫ t, g t * (1 + t ^ 2)⁻¹) = 2 * (lineAverage f x y - π * f x) := by
    have hg (t : ℝ) : g t * (1 + t ^ 2)⁻¹ = F t + F (-t) - (2 * f x) * (1 + t ^ 2)⁻¹ := by
      simp only [g, F, neg_smul, neg_sq, ← sub_eq_add_neg, sub_mul, add_mul]
    simp_rw [hg]
    have hi' : Integrable (fun t ↦ F t + F (-t)) := hi.add hi.comp_neg
    rw [integral_sub hi' (integrable_inv_one_add_sq.const_mul _),
      integral_add hi hi.comp_neg, integral_neg_eq_self, integral_const_mul,
      integral_univ_inv_one_add_sq]
    change lineAverage f x y + lineAverage f x y - _ = _
    ring
  rw [hid, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
    show (4 * R * D + 2 * R * D) * (‖y‖ / R) * π = 6 * D * ‖y‖ * π by
      field_simp; ring] at he
  linarith

private lemma average_large (h : Shell R D m f) (hR : 0 < R) (hD : 0 ≤ D)
    {x y : E} (hx : 6 * R < ‖x‖) (hy : y ≠ 0) :
    |lineAverage f x y| ≤ 17 * (R * D) * (‖y‖ / ‖x‖) * π := by
  refine cauchy_gap (g := fun t : ℝ ↦ f (x + t • y)) (norm_pos_iff.mpr hy)
    (by linarith : 0 < ‖x‖) (by positivity) (fun t ↦ h.size _) ?_
  intro t ht
  apply image_eq_zero_of_notMem_tsupport
  intro hx'
  have hl := norm_sub_le (x + t • y) (t • y)
  rw [add_sub_cancel_right, norm_smul, Real.norm_eq_abs] at hl
  linarith [(h.support hx').2]

/-- For a shell with `R,m > 0` and `D ≥ 0`, the unnormalized Poisson extension at
`(x,y)` differs from `π * f x` by at most `(m + 17πD * scaleError ‖x‖ R) * ‖y‖`. -/
public lemma average_error (h : Shell R D m f) (hR : 0 < R) (hD : 0 ≤ D) (hm : 0 < m)
    (x y : E) : |lineAverage f x y - π * f x| ≤
      (m + 17 * π * D * scaleError ‖x‖ R) * ‖y‖ := by
  by_cases hy : y = 0
  · simp [hy, lineAverage, integral_const_mul, integral_univ_inv_one_add_sq, mul_comm]
  unfold scaleError
  split
  next hx =>
    by_cases hx' : ‖x‖ ≤ R / 4
    · have hz : f x = 0 := image_eq_zero_of_notMem_tsupport fun hn ↦ by
        linarith [(h.support hn).1]
      rw [hz, mul_zero, sub_zero]
      exact h.average_small hR hD hm hx' hy
    refine (h.average_middle hR hD x hy).trans ?_
    rw [mul_right_comm (3 * D) ‖y‖ π]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    have hq : 1 / 4 ≤ ‖x‖ / R := (le_div_iff₀ hR).mpr (by linarith)
    nlinarith [mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ π * D),
      mul_nonneg Real.pi_pos.le hD]
  next hx =>
    have hx' : 6 * R < ‖x‖ := lt_of_not_ge hx
    have hz : f x = 0 := image_eq_zero_of_notMem_tsupport fun hn ↦ by
      linarith [(h.support hn).2]
    rw [hz, mul_zero, sub_zero]
    refine (h.average_large hR hD hx' hy).trans ?_
    simp only [div_eq_mul_inv]
    linarith [mul_nonneg hm.le (norm_nonneg y)]

end Shell
end FractalUncertainty
