/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import MathlibExt.Analysis.InnerProductSpace.NormDerivative

/-!
# Gradient of the free-space fundamental solution of the negative Laplacian

The linear, logarithmic and power profiles give the same gradient formula away from zero.
The surface area of the unit sphere is the total mass of Euclidean polar measure.
-/

open MeasureTheory

namespace MathlibExt

/-- For `n ≥ 1`, suppose `s > 0`, with `s = 2` if `n = 1` and `s = 2π` if `n = 2`.
Use the radial profile `-r / 2` in dimension one, `-log r / (2π)` in dimension two and
`r^(2-n) / ((n-2)s)` in higher dimensions. At each nonzero `z` in `ℝⁿ`, the resulting
function has gradient `(-1 / (s * ‖z‖ ^ n)) • z`. -/
public theorem gradient_laplacian_free_kernel (n : ℕ) (s : ℝ) (hn : 1 ≤ n) (hs : 0 < s)
    (h₁ : n = 1 → s = 2) (h₂ : n = 2 → s = 2 * Real.pi) :
    let Φ := fun x : EuclideanSpace ℝ (Fin n) ↦
      if n = 1 then -‖x‖ / 2 else if n = 2 then -Real.log ‖x‖ / (2 * Real.pi)
      else ‖x‖ ^ ((2 : ℤ) - n) / (((n : ℝ) - 2) * s)
    ∀ z, z ≠ 0 → HasGradientAt Φ ((-1 / (s * ‖z‖ ^ n)) • z) z := by
  intro Φ z hz
  have hr := norm_ne_zero_iff.mpr hz
  let F := fun r : ℝ ↦ if n = 1 then -r / 2 else if n = 2 then -Real.log r / (2 * Real.pi)
    else r ^ ((2 : ℤ) - n) / (((n : ℝ) - 2) * s)
  have hF : HasDerivAt F (-1 / (s * ‖z‖ ^ n) * ‖z‖) ‖z‖ := by
    by_cases h : n = 1
    · simp only [F, h₁ h, h, pow_one]
      refine ((hasDerivAt_id ‖z‖).neg.div_const 2).congr_deriv ?_
      field_simp
    by_cases h' : n = 2
    · simp only [F, h₂ h', h']
      refine ((Real.hasDerivAt_log hr).neg.div_const (2 * Real.pi)).congr_deriv ?_
      field_simp
    have hn' : 2 < (n : ℝ) := by exact_mod_cast (show 2 < n by omega)
    simp only [F, ite_eq_right h, ite_eq_right h']
    refine ((hasDerivAt_zpow (2 - n) ‖z‖ (.inl hr)).div_const _).congr_deriv ?_
    rw [show (2 : ℤ) - n - 1 = 1 - n by omega, zpow_sub₀ hr, zpow_one, zpow_natCast]
    push_cast
    field_simp [sub_ne_zero.mpr hn'.ne']
    ring
  rw [hasGradientAt_iff_hasFDerivAt]
  have hnorm :=
    (Analysis.InnerProductSpace.NormDerivative.hasStrictFDerivAt_norm_real hz).hasFDerivAt
  refine (hF.comp_hasFDerivAt z hnorm).congr_fderiv ?_
  rw [smul_smul, mul_inv_cancel_right₀ hr]
  ext w
  rw [smul_apply, smul_eq_mul, innerSL_apply_apply, InnerProductSpace.toDual_apply_apply,
    real_inner_smul_left]

/-- For `n ≥ 1`, let `s` be the surface area of the unit sphere in `ℝⁿ`. At every `z ≠ 0`,
the free-space fundamental solution of `-Δ`, normalized by `-log ‖z‖ / (2π)` in dimension
two, has gradient `(-1 / (s * ‖z‖ ^ n)) • z`. -/
public theorem gradient_laplacian_free_kernel_eq (n : ℕ) (hn : 1 ≤ n) :
    let s := (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.real Set.univ
    let Φ := fun x : EuclideanSpace ℝ (Fin n) ↦
      if n = 1 then -‖x‖ / 2 else if n = 2 then -Real.log ‖x‖ / (2 * Real.pi)
      else ‖x‖ ^ ((2 : ℤ) - n) / (((n : ℝ) - 2) * s)
    ∀ z, z ≠ 0 → gradient Φ z = (-1 / (s * ‖z‖ ^ n)) • z := by
  intro s Φ z hz
  refine (gradient_laplacian_free_kernel n s hn ?_ ?_ ?_ z hz).gradient
  · dsimp only [s]
    rw [Measure.toSphere_real_apply_univ, finrank_euclideanSpace_fin, measureReal_def]
    exact mul_pos (by exact_mod_cast hn)
      (ENNReal.toReal_pos (Metric.measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne)
  · rintro rfl
    dsimp only [s]
    rw [Measure.toSphere_real_apply_univ, measureReal_def,
      InnerProductSpace.volume_ball_of_dim_odd (k := 0) (by simp)]
    norm_num [Nat.doubleFactorial]
  · rintro rfl
    simp [s, measureReal_def, Real.pi_nonneg]

end MathlibExt
