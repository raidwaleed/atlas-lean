/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Regression.PairSecants
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open MathlibExt MeasureTheory

-- The two observations at zero have different responses and unequal weights. The pair
-- between them is excluded, but both observations contribute to the prediction at 4.
example :
    let x : Fin 3 → ℝ := ![0, 0, 2]
    let w : Fin 3 → ℝ := ![1, 3, 2]
    let y : Fin 3 → ℝ := ![1, 5, 10]
    let F := fun c : ℝ × ℝ ↦ ∑ i, w i * (y i - c.1 - c.2 * x i) ^ 2
    (∃! c, IsMinOn F Set.univ c) ∧ ∀ c, IsMinOn F Set.univ c → c.2 = 3 ∧ c.1 + c.2 * 4 = 16 := by
  intro x w y F
  have hs : Finset.univ.filter (fun r : Fin 3 × Fin 3 ↦ r.1 < r.2 ∧ x r.1 ≠ x r.2) =
      {(0, 2), (1, 2)} := by
    ext ⟨i, j⟩
    fin_cases i <;> fin_cases j <;> norm_num [x]
  have h := weighted_secants_least_squares 3 x w y (by decide)
    ⟨0, 2, by norm_num [x]⟩ (by intro i; fin_cases i <;> norm_num [w])
  refine ⟨h.2.1, fun c hc ↦ ?_⟩
  have hb := (h.2.2 c hc).1
  have ht := ((h.2.2 c hc).2 4).1
  rw [hs] at hb ht
  constructor
  · norm_num [x, w, y] at hb
    exact hb
  · norm_num [x, w, y] at ht
    exact ht

-- For two design points the expectation extrapolates beyond the mean's domain. At zero,
-- the only secant goes through the mean, so the bias vanishes without independence.
example {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Y : Fin 2 → Ω → ℝ) (hY : ∀ i, Integrable (Y i) μ) (M : ℝ → ℝ) :
    let x : Fin 2 → ℝ := ![0, 1]
    (∀ i, (∫ o, Y i o ∂μ) = M (x i)) → ∀ c : Ω → ℝ × ℝ,
      (∀ᵐ o ∂μ, IsMinOn (fun a : ℝ × ℝ ↦ ∑ i, (1 : ℝ) * (Y i o - a.1 - a.2 * x i) ^ 2)
        Set.univ (c o)) →
      (∫ o, ((c o).1 + (c o).2 * 2) ∂μ) = 2 * M 1 - M 0 ∧ (∫ o, (c o).1 ∂μ) - M 0 = 0 := by
  intro x hm c hc
  have hx (i) : x i ∈ ({0, 1} : Set ℝ) := by fin_cases i <;> simp [x]
  have hs : Finset.univ.filter (fun r : Fin 2 × Fin 2 ↦ r.1 < r.2 ∧ x r.1 ≠ x r.2) =
      {(0, 1)} := by
    ext ⟨i, j⟩
    fin_cases i <;> fin_cases j <;> norm_num [x]
  have h := (weighted_secants_design_bias μ 2 x (fun _ ↦ 1) le_rfl ⟨0, 1, by simp [x]⟩
    (fun _ ↦ zero_lt_one) {0, 1} hx (fun z ↦ M z) M (fun _ _ ↦ rfl)).1 Y hY hm c hc
  have ht := (h 2).2.1
  have hb := ((h 0).2.2 (by simp)).1
  rw [hs] at ht hb
  constructor
  · rw [ht]
    norm_num [x]
    ring
  · simpa [x] using hb
