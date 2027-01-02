/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Concave truncations of the identity
-/

@[expose] public section

namespace PopulationDynamics.Invasion.EcologicalCoefficients.Internal

open Set MeasureTheory

/- Slope of the unit truncation: one up to `1`, zero from `2` on. -/
noncomputable def truncSlope (v : ℝ) : ℝ := Real.smoothTransition (2 - v)

private theorem truncSlope_smooth : ContDiff ℝ 1 truncSlope :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)

theorem truncSlope_nonneg (v : ℝ) : 0 ≤ truncSlope v := Real.smoothTransition.nonneg _

theorem truncSlope_le_one (v : ℝ) : truncSlope v ≤ 1 := Real.smoothTransition.le_one _

theorem truncSlope_of_le {v : ℝ} (h : v ≤ 1) : truncSlope v = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem truncSlope_of_ge {v : ℝ} (h : 2 ≤ v) : truncSlope v = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

private theorem truncSlope_antitone : Antitone truncSlope := fun a b h =>
  Real.smoothTransition.monotone (by linarith)

/- The truncation at level `R`. -/
noncomputable def trunc (R v : ℝ) : ℝ := ∫ s in (0 : ℝ)..v, truncSlope (s / R)

theorem continuous_truncSlope_div (R : ℝ) : Continuous fun v => truncSlope (v / R) :=
  truncSlope_smooth.continuous.comp (continuous_id.div_const R)

private theorem trunc_hasDerivAt (R v : ℝ) : HasDerivAt (trunc R) (truncSlope (v / R)) v :=
  ((continuous_truncSlope_div R).integral_hasStrictDerivAt 0 v).hasDerivAt

theorem deriv_trunc (R : ℝ) : deriv (trunc R) = fun v => truncSlope (v / R) :=
  funext fun v => (trunc_hasDerivAt R v).deriv

theorem trunc_smooth (R : ℝ) : ContDiff ℝ 2 (trunc R) := by
  have h : ContDiff ℝ (1 + 1) (trunc R) := contDiff_succ_iff_deriv.mpr
    ⟨fun v => (trunc_hasDerivAt R v).differentiableAt, by simp, by
      rw [deriv_trunc]; exact truncSlope_smooth.comp (contDiff_id.div_const R)⟩
  exact h.of_le (by norm_num)

private theorem trunc_zero (R : ℝ) : trunc R 0 = 0 := intervalIntegral.integral_same

private theorem trunc_monotone (R : ℝ) : Monotone (trunc R) :=
  monotone_of_deriv_nonneg (fun v => (trunc_hasDerivAt R v).differentiableAt)
    fun v => by rw [deriv_trunc]; exact truncSlope_nonneg _

theorem deriv_deriv_trunc_nonpos {R : ℝ} (hR : 0 < R) (v : ℝ) : deriv (deriv (trunc R)) v ≤ 0 := by
  rw [deriv_trunc]
  have h : Antitone fun v => truncSlope (v / R) := fun a b hab =>
    truncSlope_antitone (div_le_div_of_nonneg_right hab hR.le)
  exact h.deriv_nonpos

theorem trunc_of_le {R v : ℝ} (hR : 0 < R) (h : v ≤ R) : trunc R v = v := by
  unfold trunc
  have e : EqOn (fun s => truncSlope (s / R)) (fun _ => (1 : ℝ)) (uIcc 0 v) := fun s hs =>
    truncSlope_of_le ((div_le_one hR).mpr (hs.2.trans (sup_le hR.le h)))
  rw [intervalIntegral.integral_congr e]
  simp

theorem trunc_of_ge {R v : ℝ} (hR : 0 < R) (h : 2 * R ≤ v) : trunc R v = trunc R (2 * R) := by
  have hi (a b : ℝ) : IntervalIntegrable (fun s => truncSlope (s / R)) volume a b :=
    (continuous_truncSlope_div R).intervalIntegrable _ _
  unfold trunc
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 (2 * R)) (hi _ v)]
  have e : EqOn (fun s => truncSlope (s / R)) (fun _ => (0 : ℝ)) (uIcc (2 * R) v) := fun s hs => by
    rw [uIcc_of_le h] at hs
    exact truncSlope_of_ge ((le_div_iff₀ hR).mpr hs.1)
  rw [intervalIntegral.integral_congr e]
  simp

theorem trunc_le {R v : ℝ} (hv : 0 ≤ v) : trunc R v ≤ v := by
  have h := intervalIntegral.integral_mono_on hv
    ((continuous_truncSlope_div R).intervalIntegrable (μ := volume) 0 v)
    ((continuous_const (y := (1 : ℝ))).intervalIntegrable (μ := volume) 0 v)
    fun s _ => truncSlope_le_one _
  simpa [trunc] using h

theorem trunc_nonneg (R : ℝ) {v : ℝ} (hv : 0 ≤ v) : 0 ≤ trunc R v :=
  (trunc_zero R).symm.trans_le (trunc_monotone R hv)

/- The second derivative is at most `C / R`, with one constant for all levels. -/
theorem exists_deriv_deriv_trunc_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 0 < R → ∀ v, |deriv (deriv (trunc R)) v| ≤ C / R := by
  have hc : Continuous (deriv truncSlope) := truncSlope_smooth.continuous_deriv le_rfl
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (1 : ℝ)) (b := 2)).exists_bound_of_continuousOn
    hc.continuousOn
  have hC₀ : 0 ≤ C := (norm_nonneg _).trans (hC 1 (by simp))
  have hb (v : ℝ) : |deriv truncSlope v| ≤ C := by
    by_cases h₁ : v < 1
    · have e : truncSlope =ᶠ[nhds v] fun _ => (1 : ℝ) := by
        filter_upwards [Iio_mem_nhds h₁] with w hw using truncSlope_of_le (le_of_lt hw)
      simpa [e.deriv_eq] using hC₀
    by_cases h₂ : 2 < v
    · have e : truncSlope =ᶠ[nhds v] fun _ => (0 : ℝ) := by
        filter_upwards [Ioi_mem_nhds h₂] with w hw using truncSlope_of_ge (le_of_lt hw)
      simpa [e.deriv_eq] using hC₀
    exact hC v ⟨not_lt.mp h₁, not_lt.mp h₂⟩
  refine ⟨C, hC₀, fun R hR v => ?_⟩
  have hd := ((truncSlope_smooth.differentiable (by simp)) (v / R)).hasDerivAt.comp v
    ((hasDerivAt_id v).div_const R)
  rw [deriv_trunc,
    show deriv (fun v => truncSlope (v / R)) v = deriv truncSlope (v / R) * (1 / R) from
    hd.deriv, abs_mul, abs_of_pos (one_div_pos.mpr hR), mul_one_div]
  exact div_le_div_of_nonneg_right (hb _) hR.le

end PopulationDynamics.Invasion.EcologicalCoefficients.Internal
