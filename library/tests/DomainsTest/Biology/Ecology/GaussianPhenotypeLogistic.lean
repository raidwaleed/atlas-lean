/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Ecology.GaussianPhenotypeLogistic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for `WantedExt.Biology.GaussianPhenotypeLogisticWanted.exists_gaussian_solution`
-/

namespace DomainsTest.Biology.Ecology.GaussianPhenotypeLogistic

open Filter MeasureTheory ProbabilityTheory Set
open WantedExt.Biology.GaussianPhenotypeLogisticWanted
open scoped Topology

/-- Positive test of `exists_gaussian_solution` with `D = 1, γ = 2, κ = 1, φ = 3, ρ₀ = 1,
σ₀ = 1, m₀ = 0`: produces a solution with `v 0 = 1`, `m 0 = 0`, `ρ 0 = 1`, `v → 1`, `m → 3`,
and `ρ → 1`. -/
theorem gaussian_solution_positive_test :
    ∃ (n : ℝ → ℝ → ℝ) (v m ρ : ℝ → ℝ),
      v 0 = 1 ∧ m 0 = 0 ∧ ρ 0 = 1 ∧
      Tendsto v atTop (𝓝 1) ∧ Tendsto m atTop (𝓝 3) ∧ Tendsto ρ atTop (𝓝 1) ∧
      (∀ t ∈ Ici (0 : ℝ), 0 < v t ∧ ρ t = ∫ y, n t y) := by
  obtain ⟨n, v, m, ρ, _, hv0, hm0, hρ0, hslice, _, _, hvlim, hmlim, hρlim⟩ :=
    exists_gaussian_solution 1 2 1 3 1 1 0
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 : Real.sqrt 1 = 1 := Real.sqrt_one
  refine ⟨n, v, m, ρ, ?_, hm0, hρ0, ?_, hmlim, ?_,
    fun t ht ↦ ⟨(hslice t ht).1, (hslice t ht).2.2.2⟩⟩
  · simpa using hv0
  · simpa [h1] using hvlim
  · have hlt : Real.sqrt 1 < 2 := by rw [h1]; norm_num
    convert hρlim hlt using 2
    rw [h1]
    norm_num

/-- Negative boundary test when `Real.sqrt D < γ` is dropped: with `D = 4, γ = 1, κ = 1`,
`Real.sqrt D = 2 > 1 = γ`, so `(γ - Real.sqrt D) / κ = -1 < 0`; since every slice `n t` is
nonnegative and `ρ t = ∫ y, n t y ≥ 0`, `ρ` cannot tend to `(γ - Real.sqrt D) / κ = -1`. -/
theorem gaussian_solution_mass_limit_fails_when_gamma_le_sqrt_D :
    ∃ (ρ : ℝ → ℝ),
      (∀ t ∈ Ici (0 : ℝ), 0 ≤ ρ t) ∧
      ¬Tendsto ρ atTop (𝓝 ((1 - Real.sqrt 4) / 1)) := by
  obtain ⟨n, _, _, ρ, _, _, _, _, hslice, hpt, _, _, _, _⟩ :=
    exists_gaussian_solution 4 1 1 0 1 1 0
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hnonneg : ∀ t ∈ Ici (0 : ℝ), 0 ≤ ρ t := fun t ht ↦ by
    rw [(hslice t ht).2.2.2]
    exact integral_nonneg fun y ↦ (hpt t ht y).1
  refine ⟨ρ, hnonneg, fun htend ↦ ?_⟩
  have h4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [h4] at htend
  have hlim : 0 ≤ (1 - (2 : ℝ)) / 1 :=
    ge_of_tendsto htend (eventually_ge_atTop (0 : ℝ) |>.mono fun t ht ↦ hnonneg t ht)
  linarith

end DomainsTest.Biology.Ecology.GaussianPhenotypeLogistic
