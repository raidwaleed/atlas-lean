/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.AgeStructuredSIRDSirdInputExists
import all Domains.Biology.Epidemiology.AgeStructuredSIRD
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-!
# Tests for global solutions of the age-structured SIRD model with integrable rates

* A town with two age classes that differ in every parameter except the shared transmission
  probability. The vaccination rate of the first class is unbounded on `(0, ∞)` (tested via
  `rate_unbounded`), and that of the second is a pulse on `[1, 2]` taking `-3` at `t = -1`.
  A solution exists on `[0, ∞)`.
  It keeps the size of each class and does not stay at the initial state.
* Any model: some solution has deaths in each class equal to the initial deaths plus the
  mortality rate times the integral of the infected count.
-/

namespace DomainsTest.Biology.Epidemiology.AgeStructuredSIRDSirdInputExists

open Domains.Biology.Epidemiology.AgeStructuredSIRD
open WantedExt.Biology.Epidemiology.AgeStructuredSIRDWanted
open MeasureTheory Set

noncomputable section

/-- Forty children and sixty adults. Nobody dies in the second class. -/
private def town : Parameters 2 where
  classes := Nat.two_pos
  size := ![40, 60]
  contact := ![![8, 2], ![3, 5]]
  transmission := 1 / 2
  recovery := ![3 / 4, 1 / 2]
  mortality := ![1 / 4, 0]
  efficacy := ![1 / 2, 1]
  size_pos k := by fin_cases k <;> norm_num
  contact_nonneg k j := by fin_cases k <;> fin_cases j <;> norm_num
  transmission_mem := by norm_num
  recovery_nonneg k := by fin_cases k <;> norm_num
  mortality_nonneg k := by fin_cases k <;> norm_num
  removal_pos k := by fin_cases k <;> norm_num
  efficacy_mem k := by fin_cases k <;> norm_num

/-- One infected child, no infected adult, and immune people in both classes. -/
private def start : State 2 := ((![20, 50], ![1, 0]), (![19, 10], ![0, 0]))

private lemma start_mem : start ∈ town.box := by
  intro k
  fin_cases k <;> norm_num [start, town]

/-- The rate `1 / √t` for children, and a pulse at rate three on `[1, 2]` for adults that is
preceded by the negative value `-3` before time zero. -/
private def rate (t : ℝ) : Fin 2 → ℝ :=
  ![t ^ (-1 / 2 : ℝ), (Icc 1 2).indicator (fun _ => 3) t - (Iio 0).indicator (fun _ => 3) t]

private lemma rate_nonneg (t : ℝ) (ht : t ≥ 0) (k : Fin 2) : 0 ≤ rate t k := by
  fin_cases k
  · exact Real.rpow_nonneg ht _
  · change 0 ≤ (Icc 1 2).indicator (fun _ => (3 : ℝ)) t - (Iio 0).indicator (fun _ => 3) t
    rw [indicator_of_notMem (notMem_Iio.2 ht), sub_zero]
    exact indicator_nonneg (fun _ _ => by norm_num) t

private lemma rate_integrable (T : ℝ) (_ : T ≥ 0) : IntervalIntegrable rate volume 0 T := by
  rw [intervalIntegrable_iff]
  refine integrable_pi_iff.2 fun k => ?_
  have hc : IntegrableOn (fun _ : ℝ => (3 : ℝ)) (uIoc 0 T) :=
    intervalIntegrable_iff.1 intervalIntegrable_const
  fin_cases k
  · exact intervalIntegrable_iff.1 (intervalIntegral.intervalIntegrable_rpow' (by norm_num))
  · exact (hc.indicator measurableSet_Icc).sub (hc.indicator measurableSet_Iio)

/-- The first rate exceeds every bound at some positive time. -/
private lemma rate_unbounded (B : ℝ) : ∃ t > 0, B < rate t 0 := by
  have hb : 0 < |B| + 1 := by positivity
  refine ⟨(|B| + 1) ^ (-2 : ℝ), Real.rpow_pos_of_pos hb _, ?_⟩
  change B < ((|B| + 1) ^ (-2 : ℝ)) ^ (-1 / 2 : ℝ)
  rw [← Real.rpow_mul hb.le]
  norm_num
  linarith [le_abs_self B]

/-- The rate of the second class is `-3` at `t = -1`. -/
private lemma rate_neg : rate (-1) 1 = -3 := by
  norm_num [rate]

/-- The change in a linear functional of a solution from time zero equals the integral of the
functional of the field. -/
private lemma apply_solution {n : ℕ} {m : Parameters n} {u : ℝ → Fin n → ℝ} {x : ℝ → State n}
    (hx : m.IsSolutionOn u x (Ici 0)) (φ : State n →L[ℝ] ℝ) {t : ℝ} (ht : 0 ≤ t) :
    φ (x t) = φ (x 0) + ∫ s in (0 : ℝ)..t, φ (m.field (x s) (u s)) := by
  rw [φ.intervalIntegral_comp_comm (hx t ht).1, ← map_add, ← (hx t ht).2]

/-- Evaluation of a vector at a class. -/
private def at' {n : ℕ} (k : Fin n) : (Fin n → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj k

private lemma total_eq {n : ℕ} {m : Parameters n} {u : ℝ → Fin n → ℝ} {x : ℝ → State n}
    (h₀ : x 0 ∈ m.box) (hx : m.IsSolutionOn u x (Ici 0)) {t : ℝ} (ht : 0 ≤ t) (k : Fin n) :
    (x t).1.1 k + (x t).1.2 k + (x t).2.1 k + (x t).2.2 k = m.size k := by
  have h := apply_solution hx (at' k ∘L .fst ℝ _ _ ∘L .fst ℝ _ _ +
    at' k ∘L .snd ℝ _ _ ∘L .fst ℝ _ _ + at' k ∘L .fst ℝ _ _ ∘L .snd ℝ _ _ +
    at' k ∘L .snd ℝ _ _ ∘L .snd ℝ _ _) ht
  rw [intervalIntegral.integral_congr (g := fun _ => 0) fun s _ => ?_,
    intervalIntegral.integral_zero, add_zero] at h
  · exact h.trans (h₀ k).2.2.2.2
  · change -((x s).1.1 k * m.force (x s).1.2 k) - m.efficacy k * u s k * (x s).1.1 k +
      ((x s).1.1 k * m.force (x s).1.2 k - (m.recovery k + m.mortality k) * (x s).1.2 k) +
      (m.recovery k * (x s).1.2 k + m.efficacy k * u s k * (x s).1.1 k) +
      m.mortality k * (x s).1.2 k = 0
    ring

/-- The infected child infects adults at a positive rate. -/
private lemma slope_start : town.slope start 1 = 15 / 8 := by
  norm_num [Parameters.slope, Parameters.force, Parameters.removal, town, start]

-- The rates need not be bounded, nor nonnegative before time zero, and the epidemic moves.
example : (∀ B, ∃ t > 0, B < rate t 0) ∧ rate (-1) 1 < 0 ∧
    ∃ x : ℝ → State 2, x 0 = start ∧ town.IsSolutionOn rate x (Ici 0) ∧
      (∀ t ≥ 0, ∀ k, (x t).1.1 k + (x t).1.2 k + (x t).2.1 k + (x t).2.2 k = ![40, 60] k) ∧
      ∃ t ≥ 0, x t ≠ start := by
  refine ⟨rate_unbounded, by norm_num [rate_neg], ?_⟩
  obtain ⟨x, hx₀, hx⟩ := sird_input_exists town rate rate_nonneg rate_integrable start start_mem
  refine ⟨x, hx₀, hx, fun t ht k => total_eq (hx₀ ▸ start_mem) hx ht k, ?_⟩
  by_contra! hstay
  have h := apply_solution hx (at' 1 ∘L .snd ℝ _ _ ∘L .fst ℝ _ _) zero_le_one
  rw [intervalIntegral.integral_congr (g := fun _ => town.slope start 1) fun s hs => ?_,
    hstay 1 zero_le_one, hstay 0 le_rfl, slope_start, intervalIntegral.integral_const] at h
  · norm_num at h
  · rw [uIcc_of_le zero_le_one] at hs
    change town.slope (x s) 1 = town.slope start 1
    rw [hstay s hs.1]

-- In every model the deaths of some solution accumulate at the mortality rate.
example {n : ℕ} (m : Parameters n) (u : ℝ → Fin n → ℝ) (hu : ∀ t ≥ 0, ∀ k, 0 ≤ u t k)
    (hint : ∀ T ≥ 0, IntervalIntegrable u volume 0 T) (x₀ : State n) (h₀ : x₀ ∈ m.box) :
    ∃ x : ℝ → State n, x 0 = x₀ ∧ m.IsSolutionOn u x (Ici 0) ∧ ∀ t ≥ 0, ∀ k,
      (x t).2.2 k = x₀.2.2 k + m.mortality k * ∫ s in (0 : ℝ)..t, (x s).1.2 k := by
  obtain ⟨x, hx₀, hx⟩ := sird_input_exists m u hu hint x₀ h₀
  refine ⟨x, hx₀, hx, fun t ht k => ?_⟩
  rw [← intervalIntegral.integral_const_mul, ← hx₀]
  exact apply_solution hx (at' k ∘L .snd ℝ _ _ ∘L .snd ℝ _ _) ht

end

end DomainsTest.Biology.Epidemiology.AgeStructuredSIRDSirdInputExists
