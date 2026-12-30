/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.AgeStructuredSIRDSirdRelativeDegreeTwo
import all Domains.Biology.Epidemiology.AgeStructuredSIRD
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for the relative degree of the infected outputs

The concrete model has two classes with a shared transmission rate and distinct recovery, death,
and vaccine-efficacy rates; the first class meets both classes and the second meets only the first.
The tests check both directional derivatives at a regular state and the slope derivative at two
singular admissible states (no infectious pressure on class 1, and no susceptibles in class 0).
For arbitrary parameters on the regular domain `m.domain`, the corollaries assign pointwise
accelerations by a unique input, evaluate the quotient feedback pointwise, and recover susceptible
counts from infected counts and slopes.
-/

open Domains.Biology.Epidemiology.AgeStructuredSIRD
open WantedExt.Biology.Epidemiology.AgeStructuredSIRDWanted

namespace DomainsTest.Biology.Epidemiology.AgeStructuredSIRDSirdRelativeDegreeTwo

noncomputable section

private def model : Parameters 2 where
  classes := two_pos
  size := ![4, 8]
  contact := ![![2, 4], ![4, 0]]
  transmission := 1 / 2
  recovery := ![1, 0]
  mortality := ![0, 2]
  efficacy := ![1 / 2, 3 / 4]
  size_pos k := by fin_cases k <;> norm_num
  contact_nonneg k j := by fin_cases k <;> fin_cases j <;> norm_num
  transmission_mem := by norm_num
  recovery_nonneg k := by fin_cases k <;> norm_num
  mortality_nonneg k := by fin_cases k <;> norm_num
  removal_pos k := by fin_cases k <;> norm_num
  efficacy_mem k := by fin_cases k <;> norm_num

/-- The state with the given susceptible and infected counts in which all others recovered. -/
private def state (s i : Fin 2 → ℝ) : State 2 := ((s, i), (model.size - s - i, 0))

private theorem force_eq (i : Fin 2 → ℝ) : model.force i = ![(i 0 + i 1) / 4, i 0 / 2] := by
  ext k
  fin_cases k <;> simp [Parameters.force, model, Fin.sum_univ_two] <;> ring

private theorem slope_eq (s i : Fin 2 → ℝ) : model.slope (state s i) =
    ![s 0 * ((i 0 + i 1) / 4) - i 0, s 1 * (i 0 / 2) - 2 * i 1] := by
  ext k
  simp only [Parameters.slope, force_eq, state]
  fin_cases k <;> simp [Parameters.removal, model]

private theorem coefficient_eq (s i : Fin 2 → ℝ) : model.coefficient (state s i) =
    ![-(1 / 2 * s 0 * ((i 0 + i 1) / 4)), -(3 / 4 * s 1 * (i 0 / 2))] := by
  ext k
  simp only [Parameters.coefficient, force_eq, state]
  fin_cases k <;> simp [model]

private def regular : State 2 := state ![2, 4] ![1, 3]

private def noPressure : State 2 := state ![2, 4] ![0, 3]

private def noSusceptibles : State 2 := state ![0, 4] ![1, 3]

example : regular ∈ model.box ∧ noPressure ∈ model.box ∧ noSusceptibles ∈ model.box := by
  refine ⟨fun k => ?_, fun k => ?_, fun k => ?_⟩ <;> fin_cases k <;>
    norm_num [regular, noPressure, noSusceptibles, state, model]

-- At the regular state the infected counts change at rates `1` and `-4` whatever the input.
-- Each acceleration responds to vaccination in its own class only.
example (u : Fin 2 → ℝ) :
    HasDerivAt (fun t : ℝ => (regular + t • model.field regular u).1.2 0) 1 0 ∧
    HasDerivAt (fun t : ℝ => (regular + t • model.field regular u).1.2 1) (-4) 0 ∧
    HasDerivAt (fun t : ℝ => model.slope (regular + t • model.field regular u) 0)
      (-9 / 2 - u 0) 0 ∧
    HasDerivAt (fun t : ℝ => model.slope (regular + t • model.field regular u) 1)
      (9 - 3 / 2 * u 1) 0 := by
  have h := (sird_relative_degree_two model regular).1 u
  refine ⟨(h 0).1.congr_deriv ?_, (h 1).1.congr_deriv ?_, (h 0).2.congr_deriv ?_,
    (h 1).2.congr_deriv ?_⟩ <;>
  · simp only [Parameters.drift, regular, slope_eq, coefficient_eq, force_eq]
    norm_num [state, Parameters.removal, model, sub_eq_add_neg]

-- Nonzero coefficients put the regular state in the domain, and the infected counts and slopes
-- then give back the susceptible counts `2` and `4`.
example : regular ∈ model.domain ∧
    (model.slope regular 0 + model.removal 0 * regular.1.2 0) / model.force regular.1.2 0 = 2 ∧
    (model.slope regular 1 + model.removal 1 * regular.1.2 1) / model.force regular.1.2 1 = 4 := by
  obtain ⟨-, hiff, hrec⟩ := sird_relative_degree_two model regular
  have hmem : regular ∈ model.domain := by
    refine hiff.1 fun k => ?_
    fin_cases k <;> norm_num [regular, coefficient_eq]
  exact ⟨hmem, (hrec hmem 0).symm, (hrec hmem 1).symm⟩

-- Without infected contacts of the second class its acceleration is `15` for every input, while
-- the first class still responds. The state is singular, and the quotient that recovers the
-- susceptible count on the domain gives `0` in the second class rather than `4`.
example : noPressure ∉ model.domain ∧
    (∀ u : Fin 2 → ℝ,
      HasDerivAt (fun t : ℝ => model.slope (noPressure + t • model.field noPressure u) 0)
        (-39 / 8 - 3 / 4 * u 0) 0 ∧
      HasDerivAt (fun t : ℝ => model.slope (noPressure + t • model.field noPressure u) 1) 15 0) ∧
    noPressure.1.1 1 = 4 ∧
    (model.slope noPressure 1 + model.removal 1 * noPressure.1.2 1) /
      model.force noPressure.1.2 1 = 0 := by
  obtain ⟨hderiv, hiff, -⟩ := sird_relative_degree_two model noPressure
  refine ⟨fun hmem => hiff.2 hmem 1 (by norm_num [noPressure, coefficient_eq]),
    fun u => ⟨(hderiv u 0).2.congr_deriv ?_, (hderiv u 1).2.congr_deriv ?_⟩, rfl, ?_⟩
  · simp only [Parameters.drift, noPressure, slope_eq, coefficient_eq, force_eq]
    norm_num [state, Parameters.removal, model]
    ring
  · simp only [Parameters.drift, noPressure, slope_eq, coefficient_eq, force_eq]
    norm_num [state, Parameters.removal, model]
  · norm_num [force_eq, noPressure, state]

-- Without susceptibles in the first class its acceleration is `1` for every input, although both
-- classes are under infectious pressure.
example : noSusceptibles ∉ model.domain ∧ (∀ k, model.force noSusceptibles.1.2 k ≠ 0) ∧
    ∀ u : Fin 2 → ℝ,
      HasDerivAt (fun t : ℝ => model.slope (noSusceptibles + t • model.field noSusceptibles u) 0)
        1 0 := by
  obtain ⟨hderiv, hiff, -⟩ := sird_relative_degree_two model noSusceptibles
  refine ⟨fun hmem => hiff.2 hmem 0 (by norm_num [noSusceptibles, coefficient_eq]), fun k => ?_,
    fun u => (hderiv u 0).2.congr_deriv ?_⟩
  · fin_cases k <;> norm_num [force_eq, noSusceptibles, state]
  · simp only [Parameters.drift, noSusceptibles, slope_eq, coefficient_eq, force_eq]
    norm_num [state, Parameters.removal, model]

variable {n : ℕ} (m : Parameters n)

-- On the domain exactly one input produces any prescribed accelerations.
example (x : State n) (hx : x ∈ m.domain) (v : Fin n → ℝ) : ∃! u : Fin n → ℝ, ∀ k,
    HasDerivAt (fun t : ℝ => m.slope (x + t • m.field x u) k) (v k) 0 := by
  obtain ⟨hderiv, hiff, -⟩ := sird_relative_degree_two m x
  have hc := hiff.2 hx
  refine ⟨fun k => (v k - m.drift x k) / m.coefficient x k, fun k => ?_, fun u hu => ?_⟩
  · refine (hderiv _ k).2.congr_deriv ?_
    rw [mul_div_cancel₀ _ (hc k), add_sub_cancel]
  · ext k
    rw [eq_div_iff (hc k), ← (hderiv u k).2.unique (hu k)]
    ring

-- The quotient feedback replaces the accelerations by the linear expression of its gains.
example (a : Gains n) (x : State n) (hx : x ∈ m.domain) (k : Fin n) :
    HasDerivAt (fun t : ℝ => m.slope (x + t • m.field x (m.law a x)) k)
      (-(a.α₂ k * m.slope x k) - a.α₁ k * x.1.2 k) 0 := by
  obtain ⟨hderiv, hiff, -⟩ := sird_relative_degree_two m x
  refine (hderiv _ k).2.congr_deriv ?_
  rw [Parameters.law, mul_div_cancel₀ _ (hiff.2 hx k), add_sub_cancel]

-- Regular states with equal infected counts and slopes have equal susceptible counts.
example (x y : State n) (hx : x ∈ m.domain) (hy : y ∈ m.domain) (hI : x.1.2 = y.1.2)
    (hslope : m.slope x = m.slope y) : x.1.1 = y.1.1 := by
  ext k
  rw [(sird_relative_degree_two m x).2.2 hx k, (sird_relative_degree_two m y).2.2 hy k, hI, hslope]

end

end DomainsTest.Biology.Epidemiology.AgeStructuredSIRDSirdRelativeDegreeTwo
