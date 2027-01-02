/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Basic

/-!
# A Gaussian increment with an arbitrary independent starting value

Each translate of a set has the same Lebesgue measure. Bounding its Gaussian mass before
averaging over the starting value gives an estimate independent of the starting law.
-/

namespace MathlibExt

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Real

/-- Let `X` and `Y` be real random variables on a probability space. If `Y - X` is independent
of `X` and is centered Gaussian with variance `t > 0`, the probability that `Y` lies in any
Borel set of finite Lebesgue measure is at most its measure divided by `√(2 * π * t)`.
In particular `Y` has no atoms, even when the law of `X` has atoms. -/
public theorem independent_normal_shift_mass_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X Y : Ω → ℝ) (t : ℝ≥0) (ht : 0 < t)
    (hX : Measurable X) (hY : Measurable Y) (hind : IndepFun (fun ω => Y ω - X ω) X μ)
    (hlaw : μ.map (fun ω => Y ω - X ω) = gaussianReal 0 t) :
    (∀ J : Set ℝ, MeasurableSet J → volume J ≠ ∞ →
      μ.real (Y ⁻¹' J) ≤ volume.real J / Real.sqrt (2 * π * (t : ℝ))) ∧
    ∀ y, μ {ω | Y ω = y} = 0 := by
  let c := (Real.sqrt (2 * π * (t : ℝ)))⁻¹
  have hc : 0 ≤ c := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have shift (J : Set ℝ) (x : ℝ) :
      gaussianReal 0 t ((· + x) ⁻¹' J) ≤ ENNReal.ofReal c * volume J := by
    rw [gaussianReal_apply _ ht.ne']
    calc
      _ ≤ ∫⁻ _ in (· + x) ⁻¹' J, ENNReal.ofReal c := by
        refine lintegral_mono fun z => ENNReal.ofReal_le_ofReal ?_
        exact mul_le_of_le_one_right hc (Real.exp_le_one_iff.mpr
          (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))
      _ = _ := by rw [setLIntegral_const, measure_preimage_add_right]
  have hsum : μ.map Y = gaussianReal 0 t ∗ μ.map X := by
    change μ.map (Y - X) = gaussianReal 0 t at hlaw
    have h := hind.map_add_eq_map_conv_map (hY.sub hX) hX
    rwa [sub_add_cancel, hlaw] at h
  have : IsProbabilityMeasure (μ.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).mpr inferInstance
  have bound (J : Set ℝ) (hJ : MeasurableSet J) (hfin : volume J ≠ ∞) :
      μ.real (Y ⁻¹' J) ≤ volume.real J / Real.sqrt (2 * π * (t : ℝ)) := by
    have hmass : μ (Y ⁻¹' J) ≤ ENNReal.ofReal c * volume J := by
      rw [← Measure.map_apply hY hJ, hsum, Measure.conv, Measure.map_apply measurable_add hJ,
        Measure.prod_apply_symm (measurable_add hJ)]
      exact lintegral_le_const (ae_of_all _ (shift J))
    have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) hmass
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc, mul_comm] at h
    exact h.trans_eq (div_eq_mul_inv _ _).symm
  refine ⟨bound, fun y => ?_⟩
  have hzero := bound {y} (measurableSet_singleton y) (by simp)
  rw [measureReal_def volume, measure_singleton, ENNReal.toReal_zero, zero_div] at hzero
  exact (measureReal_eq_zero_iff).mp (le_antisymm hzero measureReal_nonneg)

end MathlibExt
