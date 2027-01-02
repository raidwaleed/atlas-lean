/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Omics.LatentFactorPoissonNeighbourhood
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! Tests for `latentFactorPoissonNeighbourhoodModel`: two genes and one latent component.

For `U = (1 -1)` and `W = (1)` the weight between the genes is `-1`. So there is a joint law with
the given conditionals, the two genes are dependent under it, and the estimated network joins
them. -/

open MeasureTheory ProbabilityTheory
open Cslib.MachineLearning.GraphicalModels
open Cslib.MachineLearning.GraphicalModels.PoissonMarkovNetwork
open Domains.Biology.Omics.LatentFactorPoissonNetwork
open Domains.Biology.Omics.LatentFactorPoissonNeighbourhood

private def factors : Matrix (Fin 1) (Fin 2) ℝ := !![1, -1]

private lemma edgeWeights_factors (s t : Fin 2) :
    edgeWeights factors 1 s t = if s = t then 1 else -1 := by
  fin_cases s <;> fin_cases t <;>
    simp [edgeWeights_apply, factors, dotProduct, Matrix.mulVec]

private lemma nonpositive : offDiagonalNonpositive factors 1 := fun s t hst => by
  simp [edgeWeights_factors, hst]

-- One observation, zero intercepts, `α = 1` and `lambda = 1/2`.
local notation "model" => latentFactorPoissonNeighbourhoodModel 2 1 1 (fun _ => 0) (fun _ _ => 1)
  1 (1 / 2) one_pos zero_le_one ⟨by norm_num, by norm_num⟩ factors 1

/-- The joint law exists, and the two genes are not independent under it. -/
example : ∃ (P : Measure (Fin 2 → ℕ)) (_ : IsProbabilityMeasure P), ¬ CondIndepGivenRest P 0 1 := by
  obtain ⟨P, hP, -, -, h⟩ := model.2.2.2.2.2.2.2.2.2.1 nonpositive
  refine ⟨P, hP, fun hc => ?_⟩
  have h01 := (h 0 1 (by decide)).1 hc
  rw [edgeWeights_factors] at h01
  norm_num at h01

/-- The two genes are joined in the estimated network. -/
example : ((0 : Fin 2), (1 : Fin 2)) ∈ edgeSet factors (1 : Matrix (Fin 1) (Fin 1) ℝ) :=
  (model.2.2.2.2.2.1 0 1).2 ⟨by decide, by rw [edgeWeights_factors]; norm_num⟩
