/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.LeakyVaccineBackwardBifurcationComplete

open Real Set Filter Topology
open Domains.Biology.Epidemiology.LeakyVaccineBackwardBifurcation
open WantedExt.Biology.Epidemiology.LeakyVaccineBackwardBifurcationWanted

namespace DomainsTest.Biology.Epidemiology.LeakyVaccineBackwardBifurcationComplete

/-- Positive test for `exists_unique_solution` at the nonzero equilibrium `lowerEndemicState`,
verifying existence, positive invariance, and uniqueness against the constant solution. -/
example :
    ∃ x : ℝ → Fin 4 ⊕ Fin 4 → ℝ, x 0 = lowerEndemicState ∧
      (∀ t, 0 ≤ t → HasDerivAt x (field bistableParams (x t)) t) ∧
      (∀ t, 0 ≤ t → (∀ i, 0 ≤ x t i) ∧
        totalPopulation (x t) ≤ bistableParams.Λ / bistableParams.μ) ∧
      (∀ t, 0 ≤ t → x t = lowerEndemicState) := by
  have hx₀ : ∀ i, 0 ≤ lowerEndemicState i := by
    intro i
    rcases i with i | i <;> fin_cases i <;> norm_num [lowerEndemicState]
  have hN₀ : 0 < totalPopulation lowerEndemicState := by
    norm_num [totalPopulation, Fintype.sum_sum_type, Fin.sum_univ_four, lowerEndemicState]
  have hN₀' : totalPopulation lowerEndemicState ≤ bistableParams.Λ / bistableParams.μ := by
    norm_num [totalPopulation, Fintype.sum_sum_type, Fin.sum_univ_four,
      lowerEndemicState, bistableParams]
  obtain ⟨x, hx0, hxd, hxinv, huniq⟩ :=
    exists_unique_solution bistableParams_valid hx₀ hN₀ hN₀'
  have hconst : ∀ t, 0 ≤ t →
      HasDerivAt (fun _ : ℝ => lowerEndemicState) (field bistableParams lowerEndemicState) t :=
    fun t _ => by rw [field_lowerEndemicState]; exact hasDerivAt_const t lowerEndemicState
  exact ⟨x, hx0, hxd, hxinv, fun t ht => (huniq _ rfl hconst t ht).symm⟩

/-- Positive test for `backwardBifurcation_bistableParams` with `ε = 1 / 10`. -/
example :
    ∃ β : ℝ, (9 : ℝ) / 10 < reproductionNumber { bistableParams with β := β } ∧
      reproductionNumber { bistableParams with β := β } < 1 ∧
      ∃ x : Fin 4 ⊕ Fin 4 → ℝ, (∀ i, 0 < x i) ∧ field { bistableParams with β := β } x = 0 ∧
        ‖x - dfe bistableParams‖ < 1 / 10 := by
  have h := backwardBifurcation_bistableParams (ε := 1 / 10) (by norm_num)
  rwa [show (1 : ℝ) - 1 / 10 = 9 / 10 by norm_num] at h

/-- Negative boundary test: dropping `totalPopulation x₀ ≤ P.Λ / P.μ` in `exists_unique_solution`
(taking `x₀ = 2 • dfe bistableParams`, which has `N(x₀) = 80 > 40 = Λ / μ` while every other
hypothesis holds) makes the invariant upper bound `totalPopulation (x t) ≤ Λ / μ` fail at `t = 0`.
-/
example :
    let x₀ : Fin 4 ⊕ Fin 4 → ℝ := fun i => 2 * dfe bistableParams i
    bistableParams.Valid ∧ (∀ i, 0 ≤ x₀ i) ∧ 0 < totalPopulation x₀ ∧
      ¬ ∃ x : ℝ → Fin 4 ⊕ Fin 4 → ℝ, x 0 = x₀ ∧
        ∀ t, 0 ≤ t → (∀ i, 0 ≤ x t i) ∧
          totalPopulation (x t) ≤ bistableParams.Λ / bistableParams.μ := by
  intro x₀
  refine ⟨bistableParams_valid, ?_, ?_, ?_⟩
  · intro i
    rcases i with i | i <;> fin_cases i <;> norm_num [x₀, dfe, bistableParams]
  · norm_num [x₀, totalPopulation, Fintype.sum_sum_type, Fin.sum_univ_four, dfe, bistableParams]
  · rintro ⟨x, hx0, hinv⟩
    have h0 := (hinv 0 le_rfl).2
    rw [hx0] at h0
    norm_num [x₀, totalPopulation, Fintype.sum_sum_type, Fin.sum_univ_four,
      dfe, bistableParams] at h0

end DomainsTest.Biology.Epidemiology.LeakyVaccineBackwardBifurcationComplete
