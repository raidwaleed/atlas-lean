/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Neuroscience.LinearGaussianSensoryChannel

/-! # A scalar sensory channel with independent unit-variance stimulus and noises -/

open MeasureTheory ProbabilityTheory Matrix
open WantedExt.Biology.LinearGaussianSensoryChannelWanted

private abbrev Scalar := EuclideanSpace ℝ (Fin 1)

/-- With unit gain the output has variance three, of which two is noise. -/
private theorem scalar_channel :
    let N := multivariateGaussian (0 : Scalar) 1
    let μ := N.prod (N.prod N)
    let J : ProbabilityMeasure (Scalar × Scalar) :=
      ⟨μ.map (fun ω => (ω.1, ω.1 + ω.2.1 + ω.2.2)), inferInstance⟩
    Real.log 2 * (InformationTheory.measureMutualInformation J).toReal = Real.log (3 / 2) / 2 := by
  intro N μ J
  have hN : IsProbabilityMeasure N :=
    inferInstanceAs (IsProbabilityMeasure (multivariateGaussian _ _))
  have hμ : IsProbabilityMeasure μ := inferInstanceAs (IsProbabilityMeasure (N.prod (N.prod N)))
  have hin : μ.map (fun ω => ω.2.1) = N := by
    change μ.map (Prod.fst ∘ Prod.snd) = N
    rw [← Measure.map_map measurable_fst measurable_snd]
    simp [μ]
  have hout : μ.map (fun ω => ω.2.2) = N := by
    change μ.map (Prod.snd ∘ Prod.snd) = N
    rw [← Measure.map_map measurable_snd measurable_snd]
    simp [μ]
  have hnoise : IndepFun (fun ω => ω.2.1) (fun ω => ω.2.2) μ := by
    rw [indepFun_iff_map_prod_eq_prod_map_map (by fun_prop) (by fun_prop), hin, hout]
    exact measurePreserving_snd.map_eq
  have h := mutualInformation_linearGaussianSensoryChannel
    (Ω := Scalar × Scalar × Scalar) (μ := μ) (d := 1) (m := 1) (K := 1)
    (SigmaS := 1) (SigmaIn := 1) (SigmaOut := 1)
    (hSigmaS := PosSemidef.one) (hSigmaIn := PosSemidef.one) (hSigmaOut := PosDef.one)
    (S := Prod.fst) (ηin := fun ω => ω.2.1) (ηout := fun ω => ω.2.2)
    (hS := measurable_fst) (hηin := measurable_fst.comp measurable_snd)
    (hηout := measurable_snd.comp measurable_snd) (hSlaw := measurePreserving_fst.map_eq)
    (hηinlaw := hin) (hηoutlaw := hout) (hnoise := hnoise)
    (hind := indepFun_prod (X := id) (Y := id) measurable_id measurable_id)
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hNats, hRatio⟩ := h
  have hId (x : Scalar) : toEuclideanLin (1 : Matrix (Fin 1) (Fin 1) ℝ) x = x := by
    apply WithLp.ofLp_injective
    exact Matrix.one_mulVec _
  have hdet : ((1 : Matrix (Fin 1) (Fin 1) ℝ) + 1 + 1).det /
      (1 + 1 : Matrix (Fin 1) (Fin 1) ℝ).det = 3 / 2 := by
    rw [det_fin_one, det_fin_one]
    change ((1 : ℝ) + 1 + 1) / (1 + 1) = 3 / 2
    norm_num
  simpa only [hId, transpose_one, one_mul, mul_one, hdet] using hNats.trans hRatio
