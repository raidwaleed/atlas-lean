/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.StatisticalGenetics.PoissonParentalAgeModel
import MathlibExt.Probability.Distributions.PoissonKernel
import Mathlib.Probability.HasLaw
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Checks for the Poisson parental-age model of de novo mutations

The paternal count law is a probability law whose mean is the paternal mean at the father's age at
conception; the per-generation rate is the parental-age effects' expected count over $2H$; the
male-to-female ratio is the ratio of the two per-generation rates, and times the positive maternal
mean it gives the paternal mean; and the per-generation rate is affine in each parent's age at
conception (the page's linearity in the generation times). -/

open MeasureTheory ProbabilityTheory
open scoped NNReal
open Domains.Biology.PopulationGenetics.GenerationTimeMutationRatios
open Domains.Biology.StatisticalGenetics.PoissonParentalAgeModel

namespace DomainsTest.Biology.StatisticalGenetics.PoissonParentalAgeModel

-- The paternal count law is a probability law.
example (e : ParentalAgeEffects) (C Bm : ℝ) (h : 0 ≤ paternalMean e (Bm - C)) :
    IsProbabilityMeasure (paternalCountLaw e C Bm h) := by
  unfold paternalCountLaw
  set r : ℝ≥0 := ⟨paternalMean e (Bm - C), h⟩
  infer_instance

-- A count with the paternal law has mean `β₀ + β₁ (B - C)`.
example {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (e : ParentalAgeEffects) (C Bm : ℝ)
    (h : 0 ≤ paternalMean e (Bm - C)) (Y : Ω → ℕ) (hY : HasLaw Y (paternalCountLaw e C Bm h) P) :
    ∫ ω, (Y ω : ℝ) ∂P = paternalMean e (Bm - C) := by
  have hint := hY.integral_comp (f := fun n : ℕ => (n : ℝ)) (by fun_prop)
  rw [Function.comp_def] at hint
  rw [hint, paternalCountLaw]
  set r : ℝ≥0 := ⟨paternalMean e (Bm - C), h⟩ with hr
  rw [integral_natCast_poissonMeasure r, hr]
  rfl

-- The same for the maternal law.
example {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (e : ParentalAgeEffects) (C Bf : ℝ)
    (h : 0 ≤ maternalMean e (Bf - C)) (Y : Ω → ℕ) (hY : HasLaw Y (maternalCountLaw e C Bf h) P) :
    ∫ ω, (Y ω : ℝ) ∂P = maternalMean e (Bf - C) := by
  have hint := hY.integral_comp (f := fun n : ℕ => (n : ℝ)) (by fun_prop)
  rw [Function.comp_def] at hint
  rw [hint, maternalCountLaw]
  set r : ℝ≥0 := ⟨maternalMean e (Bf - C), h⟩ with hr
  rw [integral_natCast_poissonMeasure r, hr]
  rfl

-- The per-generation rate is the expected count per generation divided by `2H`.
example (e : ParentalAgeEffects) (H : ℕ+) (Gm Gf : ℝ) (hm : 0 ≤ paternalMean e Gm)
    (hf : 0 ≤ maternalMean e Gf) :
    generationMutationRate e H Gm Gf hm hf = expectedCount e Gm Gf / (2 * ((H : ℕ) : ℝ)) := by
  simp only [generationMutationRate, paternalMutationRate, maternalMutationRate, expectedCount,
    add_div]

-- The male-to-female ratio is the ratio of the paternal to the maternal per-generation rate.
example (e : ParentalAgeEffects) (H : ℕ+) (Gm : ℝ) (hm : 0 ≤ paternalMean e Gm)
    (Gf : {G : ℝ // 0 < maternalMean e G}) :
    maleToFemaleRatio e Gm hm Gf =
      paternalMutationRate e H Gm hm / maternalMutationRate e H Gf Gf.2.le := by
  have hH : (2 * ((H : ℕ) : ℝ)) ≠ 0 := by positivity
  rw [maleToFemaleRatio, paternalMutationRate, maternalMutationRate,
    div_div_div_cancel_right₀ hH]

-- With the maternal mean positive, the ratio times the maternal mean is the paternal mean.
example (e : ParentalAgeEffects) (Gm : ℝ) (hm : 0 ≤ paternalMean e Gm)
    (Gf : {G : ℝ // 0 < maternalMean e G}) :
    maleToFemaleRatio e Gm hm Gf * maternalMean e Gf = paternalMean e Gm :=
  div_mul_cancel₀ _ Gf.2.ne'

-- The per-generation rate is affine in the father's age at conception: a shift `d` adds
-- `β₁ᵐ d / (2H)`, whatever the per-year age effects.
example (e : ParentalAgeEffects) (H : ℕ+) (Gm Gf d : ℝ) (hm : 0 ≤ paternalMean e Gm)
    (hmd : 0 ≤ paternalMean e (Gm + d)) (hf : 0 ≤ maternalMean e Gf) :
    generationMutationRate e H (Gm + d) Gf hmd hf =
      generationMutationRate e H Gm Gf hm hf + e.paternalSlope * d / (2 * ((H : ℕ) : ℝ)) := by
  simp only [generationMutationRate, paternalMutationRate, maternalMutationRate, paternalMean]
  ring

end DomainsTest.Biology.StatisticalGenetics.PoissonParentalAgeModel
