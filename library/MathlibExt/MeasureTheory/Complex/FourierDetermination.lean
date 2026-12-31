/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.Fourier.ComplexMeasureFourierTransform
import Mathlib.Tactic.LinearCombination
import MathlibExt.MeasureTheory.Measure.SignedMeasureFourierUniqueness

/-!
# Uniqueness of the Fourier transform of a complex measure

The two signed components can be recovered separately by comparing opposite frequencies.
The negative argument in the comparison with `MeasureTheory.charFun` accounts for its
positive exponential sign.
-/

open MeasureTheory MeasureTheory.ComplexMeasure MathlibExt.MeasureTheory.VectorMeasure
open scoped ComplexConjugate

namespace MathlibExt.MeasureTheory.ComplexMeasure

private lemma fourierTransform_neg_eq (μ : ComplexMeasure ℝ) (ξ : ℝ) :
    fourierTransform μ (-ξ) =
      (charFun (re μ).toJordanDecomposition.posPart ξ -
        charFun (re μ).toJordanDecomposition.negPart ξ) +
      Complex.I * (charFun (im μ).toJordanDecomposition.posPart ξ -
        charFun (im μ).toJordanDecomposition.negPart ξ) := by
  let f (x : ℝ) := Complex.exp (↑(ξ * x) * Complex.I)
  have hint (m : Measure ℝ) [IsFiniteMeasure m] : Integrable f m :=
    Integrable.of_bound (by unfold f; fun_prop) 1
      (Filter.Eventually.of_forall fun x => (Complex.norm_exp_ofReal_mul_I (ξ * x)).le)
  have hs (s : SignedMeasure ℝ) : fourierTransform (s.toComplexMeasure 0) (-ξ) =
      charFun s.toJordanDecomposition.posPart ξ - charFun s.toJordanDecomposition.negPart ξ := by
    -- On a real measure, the two pairings give the same operator on every measurable set.
    have ht : (s.toComplexMeasure 0).transpose (ContinuousLinearMap.mul ℝ ℂ) =
        s.transpose (ContinuousLinearMap.lsmul ℝ ℝ (E := ℂ)).flip := by
      refine VectorMeasure.ext fun A _ => ContinuousLinearMap.ext fun z => ?_
      change z * (↑(s A) : ℂ) = s A • z
      rw [Complex.real_smul, mul_comm]
    have hv (m : Measure ℝ) [IsFiniteMeasure m] : m.toSignedMeasure.Integrable f := by
      simpa only [VectorMeasure.Integrable, Measure.variation_toSignedMeasure] using hint m
    calc
      _ = ∫ᵛ x, f x ∂<•s := by
        let := SignedMeasure.isFiniteMeasure_variation s
        let := isFiniteMeasure_variation (s.toComplexMeasure 0)
        have h₁ : (s.toComplexMeasure 0).Integrable f := hint _
        have h₂ : s.Integrable f := hint _
        unfold fourierTransform complexIntegral
        simp only [Function.BoundedMeasurableFunction.ofBound_apply, neg_mul, neg_neg]
        rw [VectorMeasure.integral_eq_setToFun_transpose h₁,
          VectorMeasure.integral_eq_setToFun_transpose h₂]
        simp only [ht]
      _ = _ := by
        conv_lhs => rw [← s.toSignedMeasure_toJordanDecomposition]
        rw [JordanDecomposition.toSignedMeasure, VectorMeasure.integral_sub_vectorMeasure
          (hv _) (hv _), VectorMeasure.integral_toSignedMeasure,
          VectorMeasure.integral_toSignedMeasure]
        simp only [charFun_apply_real, f, Complex.ofReal_mul]
  have split : μ = (re μ).toComplexMeasure 0 + Complex.I • (im μ).toComplexMeasure 0 := by
    refine VectorMeasure.ext fun A _ => ?_
    change μ A = ↑(μ A).re + Complex.I * ↑(μ A).im
    rw [mul_comm, Complex.re_add_im]
  rw [← hs, ← hs]
  conv_lhs => rw [split]
  simp only [fourierTransform, complexIntegral_add_measure, complexIntegral_smul_measure,
    smul_eq_mul]

/-- Two finite complex Borel measures on the real line are equal if their integrals of
`x ↦ exp(-iξx)` agree for every real frequency `ξ`. -/
public theorem fourierTransform_injective : Function.Injective fourierTransform := by
  intro μ ν h
  let part (s : SignedMeasure ℝ) (ξ : ℝ) :=
    charFun s.toJordanDecomposition.posPart ξ - charFun s.toJordanDecomposition.negPart ξ
  have eq (ξ : ℝ) : part (re μ) ξ + Complex.I * part (im μ) ξ =
      part (re ν) ξ + Complex.I * part (im ν) ξ := by
    simpa only [fourierTransform_neg_eq] using congrFun h (-ξ)
  have both (ξ : ℝ) : part (re μ) ξ = part (re ν) ξ ∧ part (im μ) ξ = part (im ν) ξ := by
    have opp := congrArg (conj : ℂ → ℂ) (eq (-ξ))
    have hneg (s : SignedMeasure ℝ) : part s (-ξ) = conj (part s ξ) := by
      simp only [part, charFun_neg, map_sub]
    simp only [hneg, map_add, map_mul, starRingEnd_self_apply, Complex.conj_I] at opp
    constructor
    · linear_combination (eq ξ + opp) / 2
    · apply mul_left_cancel₀ Complex.I_ne_zero
      linear_combination (eq ξ - opp) / 2
  have unique {s t : SignedMeasure ℝ} (hs : ∀ ξ, part s ξ = part t ξ) : s = t := by
    rw [← s.toSignedMeasure_toJordanDecomposition, ← t.toSignedMeasure_toJordanDecomposition]
    exact SignedMeasureFourierUniqueness.toSignedMeasure_sub_eq_of_charFun_sub_eq hs
  exact equivSignedMeasure.injective (Prod.ext (unique fun ξ => (both ξ).1)
    (unique fun ξ => (both ξ).2))

end MathlibExt.MeasureTheory.ComplexMeasure
