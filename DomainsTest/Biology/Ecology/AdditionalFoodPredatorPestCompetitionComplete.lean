/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Ecology.AdditionalFoodPredatorPestCompetitionComplete
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tests for `Domains.Biology.Ecology.AdditionalFoodPredatorPestCompetitionComplete`

Focused nonzero positive tests for all three global dynamical theorems (`eq_of_periodic`,
`tendsto_interiorEquilibrium`, and `tendsto_pestFree`) plus genuine negative boundary tests
verifying that dropping the positivity hypothesis `0 < (z 0).1` in `tendsto_interiorEquilibrium`
or the weak-competition threshold `c < min (min c₂ c₃) slopeBound` in `tendsto_pestFree` falsifies
the conclusion while every remaining hypothesis holds.
-/

namespace DomainsTest.Biology.Ecology.AdditionalFoodPredatorPestCompetitionComplete

open Domains.Biology.Ecology.AdditionalFoodPredatorPestCompetition (Params)
open MathlibExt.Analysis.ODE (IsForwardSolution)
open WantedExt.Biology.Ecology.AdditionalFoodPredatorPestCompetitionWanted
open Filter Topology

/-- Concrete strong-competition parameters (`α = 1/2, β = 2, δ = 1, γ = 2, ξ = 1, c = 12/25`)
having unique interior equilibrium `E = (1, 5/4)`, `c > c₃* = 2/9`, and `c > 1 / (2 ξ D) = 1/3`. -/
private noncomputable def pInt : Params where
  γ := 2
  β := 2
  δ := 1
  α := 1 / 2
  ξ := 1
  c := 12 / 25
  γ_pos := by norm_num
  β_pos := by norm_num
  δ_pos := by norm_num
  α_nonneg := by norm_num
  ξ_nonneg := by norm_num
  c_pos := by norm_num

private lemma pInt_unique_eq :
    ∀ w : ℝ × ℝ, 0 < w.1 ∧ 0 < w.2 ∧ pInt.field w = 0 ↔ w = (1, 5 / 4) := by
  have hξ : 0 < pInt.ξ := by simp [pInt]
  intro w
  constructor
  · rintro ⟨hw1, hw2, hfw⟩
    have heq := (pInt.field_eq_zero_iff hξ hw1 hw2).mp hfw
    have hP : pInt.cubic.eval w.1 =
        (1 - w.1) * ((12 / 25 : ℝ) * w.1 ^ 2 + (24 / 25 : ℝ) * w.1 + 29 / 25) := by
      rw [pInt.eval_cubic]
      simp only [pInt]
      ring
    have hquad_pos : 0 < (12 / 25 : ℝ) * w.1 ^ 2 + (24 / 25 : ℝ) * w.1 + 29 / 25 := by positivity
    have h0 : (1 - w.1) * ((12 / 25 : ℝ) * w.1 ^ 2 + (24 / 25 : ℝ) * w.1 + 29 / 25) = 0 := by
      rw [← hP]; exact heq.2.2
    have hx1 : w.1 = 1 := by
      have := (mul_eq_zero.mp h0).resolve_right hquad_pos.ne'
      linarith
    have hy1 : w.2 = 5 / 4 := by
      rw [heq.2.1, hx1]
      simp only [Params.pestNullcline, pInt]
      norm_num
    exact Prod.ext hx1 hy1
  · rintro rfl
    refine ⟨by norm_num, by norm_num,
      (pInt.field_eq_zero_iff hξ (by norm_num) (by norm_num)).mpr ?_⟩
    refine ⟨by simp [pInt], by simp [Params.pestNullcline, pInt]; norm_num, ?_⟩
    rw [pInt.eval_cubic]
    simp only [pInt]
    norm_num

/-- Positive nonzero test for `eq_of_periodic`: under `pInt` (with `c = 12/25 > 1/3`), every
positive periodic orbit of period `2` is constant. -/
example (z : ℝ → ℝ × ℝ) (hz : ∀ t, HasDerivAt z (pInt.field (z t)) t)
    (hpos : ∀ t, 0 < (z t).1 ∧ 0 < (z t).2) (hper : ∀ t, z (t + 2) = z t) :
    ∀ t, z t = z 0 :=
  eq_of_periodic pInt (by simp [pInt]) (by simp [pInt]; norm_num) z hz hpos (by norm_num) hper

/-- Positive nonzero test for `tendsto_interiorEquilibrium`: under `pInt`, every positive forward
solution converges to the unique interior equilibrium `(1, 5/4)`. -/
example (z : ℝ → ℝ × ℝ) (hz : IsForwardSolution pInt.field z)
    (h₀₁ : 0 < (z 0).1) (h₀₂ : 0 < (z 0).2) :
    Tendsto z atTop (𝓝 ((1 : ℝ), (5 / 4 : ℝ))) :=
  tendsto_interiorEquilibrium pInt
    (by simp [pInt]; norm_num)
    (by simp [pInt]; norm_num)
    (by simp [pInt]; norm_num)
    (by simp [pInt]; norm_num)
    (by simp [Params.c₃, pInt]; norm_num)
    (by simp [pInt]; norm_num)
    (1, 5 / 4) pInt_unique_eq z hz h₀₁ h₀₂

/-- Concrete weak-competition parameters (`α = 1/2, β = 2, δ = 1, γ = 2, ξ = 1, c = 1/10`)
satisfying `γ > 1 + α ξ` and `c < min (min c₂ c₃) slopeBound`. -/
private noncomputable def pPestFree : Params where
  γ := 2
  β := 2
  δ := 1
  α := 1 / 2
  ξ := 1
  c := 1 / 10
  γ_pos := by norm_num
  β_pos := by norm_num
  δ_pos := by norm_num
  α_nonneg := by norm_num
  ξ_nonneg := by norm_num
  c_pos := by norm_num

/-- Positive nonzero test for `tendsto_pestFree`: under `pPestFree`, every positive forward
solution converges to the pest-free equilibrium `(0, 10/3)`. -/
example (z : ℝ → ℝ × ℝ) (hz : IsForwardSolution pPestFree.field z)
    (h₀₁ : 0 < (z 0).1) (h₀₂ : 0 < (z 0).2) :
    Tendsto z atTop (𝓝 ((0 : ℝ), (10 / 3 : ℝ))) := by
  have hy : pPestFree.pestFreeDensity = 10 / 3 := by
    simp only [Params.pestFreeDensity, pPestFree]; norm_num
  rw [← hy]
  exact tendsto_pestFree pPestFree
    (by simp [pPestFree]; norm_num)
    (by simp [pPestFree]; norm_num)
    (by simp [pPestFree]; norm_num)
    (by simp [pPestFree]; norm_num)
    (by simp [pPestFree]; norm_num)
    (by simp [Params.c₂, Params.c₃, Params.slopeBound, pPestFree]; norm_num)
    z hz h₀₁ h₀₂

/-- Negative boundary test for `tendsto_interiorEquilibrium`: keeping every parameter hypothesis,
uniqueness of `E = (1, 5/4)`, and `0 < (z 0).2`, dropping ONLY `0 < (z 0).1` (starting on the
boundary `(z 0).1 = 0` at the pest-free state) breaks convergence to `E`. -/
example :
    ∃ z : ℝ → ℝ × ℝ,
      IsForwardSolution pInt.field z ∧ (z 0).1 = 0 ∧ 0 < (z 0).2 ∧
      ¬ Tendsto z atTop (𝓝 ((1 : ℝ), (5 / 4 : ℝ))) := by
  refine ⟨fun _ => (0, pInt.pestFreeDensity), ?_, rfl, ?_, ?_⟩
  · intro t _
    have h0 : pInt.field (0, pInt.pestFreeDensity) = 0 := by
      ext
      · rw [pInt.field_fst]; simp
      · rw [pInt.field_snd]
        have hy : pInt.pestFreeDensity = 25 / 36 := by
          simp only [Params.pestFreeDensity, pInt]; norm_num
        change pInt.pestFreeDensity *
            ((2 : ℝ) * (0 + 1) / (1 + (1 / 2) * 1 + 0) - 1 - (12 / 25) * 1 * pInt.pestFreeDensity) =
          0
        rw [hy]
        norm_num
    rw [h0]
    exact hasDerivAt_const t (0, pInt.pestFreeDensity)
  · simp only [Params.pestFreeDensity, pInt]; norm_num
  · intro hlim
    have heq : ((0 : ℝ), pInt.pestFreeDensity) = (1, 5 / 4) :=
      tendsto_nhds_unique tendsto_const_nhds hlim
    have h1 : (0 : ℝ) = 1 := congr_arg Prod.fst heq
    norm_num at h1

/-- Negative boundary test for `tendsto_pestFree`: keeping every standing hypothesis,
`1 + α ξ < γ`, and a strictly positive forward solution `z t = (1, 5/4)`, dropping ONLY
`c < min (min c₂ c₃) slopeBound` (using `pInt` with `c = 12/25 > c₃ = 2/9`) breaks convergence to
`(0, pInt.pestFreeDensity)`. -/
example :
    (pInt.α < 1 ∧ pInt.δ * pInt.α < pInt.β ∧ pInt.δ / (pInt.β - pInt.δ * pInt.α) < pInt.ξ ∧
      pInt.ξ < 1 / (1 - pInt.α) ∧ 1 + pInt.α * pInt.ξ < pInt.γ) ∧
    ¬ (pInt.c < min (min pInt.c₂ pInt.c₃) pInt.slopeBound) ∧
    ∃ z : ℝ → ℝ × ℝ,
      IsForwardSolution pInt.field z ∧ 0 < (z 0).1 ∧ 0 < (z 0).2 ∧
      ¬ Tendsto z atTop (𝓝 ((0 : ℝ), pInt.pestFreeDensity)) := by
  refine ⟨⟨by simp [pInt]; norm_num, by simp [pInt]; norm_num, by simp [pInt]; norm_num,
      by simp [pInt]; norm_num, by simp [pInt]; norm_num⟩,
    by simp [Params.c₂, Params.c₃, Params.slopeBound, pInt]; norm_num,
    fun _ => (1, 5 / 4), ?_, by norm_num, by norm_num, ?_⟩
  · intro t _
    have h0 : pInt.field (1, 5 / 4) = 0 := ((pInt_unique_eq (1, 5 / 4)).mpr rfl).2.2
    rw [h0]
    exact hasDerivAt_const t (1, 5 / 4)
  · intro hlim
    have heq : ((1 : ℝ), (5 / 4 : ℝ)) = (0, pInt.pestFreeDensity) :=
      tendsto_nhds_unique tendsto_const_nhds hlim
    have h1 : (1 : ℝ) = 0 := congr_arg Prod.fst heq
    norm_num at h1

end DomainsTest.Biology.Ecology.AdditionalFoodPredatorPestCompetitionComplete
