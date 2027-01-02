/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.Diffusion.MarginalGap

/-!
# Point-mass data and the Gaussian coupling

For a point mass the positive-time total variation gap is one even though the Wasserstein
bound tends to zero. The product projections realize independent input and noise.
-/

open MeasureTheory ProbabilityTheory Cslib.MachineLearning.ScoreDiffusion
open Real (exp sqrt)
open MathlibExt.Probability.TotalVariationDistance
open MathlibExt.MeasureTheory.OptimalTransport.Wasserstein

namespace CslibTest.MachineLearning.ScoreDiffusion

local notation "E" => EuclideanSpace ℝ (Fin 1)

example (t : ℝ) (ht : 0 < t) :
    let q := Measure.dirac (0 : E)
    ouMarginal q t ≪ volume ∧ totalVariationDist q (ouMarginal q t) = 1 := by
  let q := Measure.dirac (0 : E)
  have hi : IndepFun Prod.fst Prod.snd (q.prod (stdGaussian E)) :=
    indepFun_prod measurable_id measurable_id
  exact (positive_smoothing 1 le_rfl q {0} (measurableSet_singleton _) (measure_singleton _)
    (by simp [q]) _ Prod.fst Prod.snd measurePreserving_fst.hasLaw
    measurePreserving_snd.hasLaw hi t ht).2

example (t : ℝ) (ht : 0 ≤ t) :
    let q := Measure.dirac (0 : E)
    wasserstein 1 ⟨q, inferInstance⟩ ⟨ouMarginal q t, inferInstance⟩ ≤
      ENNReal.ofReal (sqrt (2 * t)) := by
  obtain ⟨h₁, h₂, h₃⟩ := wasserstein_ou 1 le_rfl 0 le_rfl (Measure.dirac (0 : E))
    (by simp) t ht
  simpa using h₁.trans (h₂.trans (ENNReal.ofReal_le_ofReal h₃))

example (R : ℝ) (hR : 0 ≤ R) (q : Measure E) [IsProbabilityMeasure q]
    (hq : q {x | ‖x‖ ≤ R} = 1) :
    (∫ p, ‖p.1 - (exp (-0) • p.1 + sqrt (1 - exp (-2 * 0)) • p.2)‖ ^ 2
      ∂q.prod (stdGaussian E)) = 0 := by
  have hi : IndepFun Prod.fst Prod.snd (q.prod (stdGaussian E)) :=
    indepFun_prod measurable_id measurable_id
  have h := (ou_coupling_cost 1 le_rfl R hR q hq _ Prod.fst Prod.snd
    measurePreserving_fst.hasLaw measurePreserving_snd.hasLaw hi 0 le_rfl).2.2
  exact h.trans (by simp)

example (R : ℝ) (hR : 0 ≤ R) (q : Measure E) [IsProbabilityMeasure q]
    (hq : q {x | ‖x‖ ≤ R} = 1) :
    wasserstein 2 ⟨q, inferInstance⟩ ⟨ouMarginal q 0, inferInstance⟩ = 0 :=
  (ou_zero_time 1 le_rfl R hR q hq).2.2.1

end CslibTest.MachineLearning.ScoreDiffusion
