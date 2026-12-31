/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Statistics.AffinePrediction

open MathlibExt MeasureTheory ProbabilityTheory

/-- No positive variance is needed for the response: a constant is fitted by the intercept alone. -/
example {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → ℝ) (hX : MemLp X 2 P) (hVar : 0 < variance X P) (c : ℝ) (p : ℝ × ℝ) :
    IsMinOn (fun q : ℝ × ℝ => ∫ ω, (c - q.1 - q.2 * X ω) ^ 2 ∂P) Set.univ p ↔ p = (c, 0) := by
  obtain ⟨hmin, hu⟩ := population_affine_normal_equations P X (fun _ => c) hX (memLp_const c) hVar
  rw [hmin p]
  constructor
  · exact fun h => hu.unique h (by simp)
  · rintro rfl
    simp

/-- Predicting a nonconstant variable from itself gives intercept zero and slope one. -/
example {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → ℝ) (hX : MemLp X 2 P) (hVar : 0 < variance X P) :
    populationAffineCoefficients P X X = (0, 1) := by
  simp [populationAffineCoefficients, covariance_self hX.aemeasurable, div_self hVar.ne']

/-- The criterion holds for any almost-sure version of the conditional mean. -/
example {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X Y m : Ω → ℝ) (hm : Measurable X) (hX : MemLp X 2 P) (hY : MemLp Y 2 P)
    (hVar : 0 < variance X P) (h : m =ᵐ[P] P[Y | MeasurableSpace.comap X inferInstance]) :
    let c := populationAffineCoefficients P X Y
    (fun ω => c.1 + c.2 * X ω) =ᵐ[P] m ↔ ∃ u v : ℝ, m =ᵐ[P] fun ω => u + v * X ω := by
  intro c
  refine ⟨fun he => ⟨c.1, c.2, he.symm⟩, ?_⟩
  rintro ⟨u, v, huv⟩
  have hfit := (population_affine_eq_condExp_iff P X Y hm hX hY hVar).2
  exact (hfit.mpr ⟨u, v, h.symm.trans huv⟩).trans h.symm
