/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.AgeStructuredSIRDSirdLinearizedInfections
import all Domains.Biology.Epidemiology.AgeStructuredSIRD
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Tests for the linear infected dynamics under the quotient vaccination law

The tests apply
`WantedExt.Biology.Epidemiology.AgeStructuredSIRDWanted.sird_linearized_infections`.

* A general corollary: `z₂ + α₂ I` has derivative `-α₁ I` in each class.
* Two classes that are both infected by the second one only, with different gains
  (`DomainsTest.Biology.Epidemiology.AgeStructuredSIRDSirdLinearizedInfections.model`,
  `DomainsTest.Biology.Epidemiology.AgeStructuredSIRDSirdLinearizedInfections.gains`). The explicit
  closed-loop trajectory
  `DomainsTest.Biology.Epidemiology.AgeStructuredSIRDSirdLinearizedInfections.path` has infected
  counts `exp (-t / 2)` and `exp (-t)`, and a susceptible count `(3 / 2) exp (t / 2)` in the first
  class. The theorem gives the derivatives of both slopes at the endpoints of `[0,1]`.
* The regularity hypothesis is needed: with no susceptibles the closed loop has the solution
  `DomainsTest.Biology.Epidemiology.AgeStructuredSIRDSirdLinearizedInfections.depleted`, whose
  slope does not satisfy the linear equation.
-/

open Domains.Biology.Epidemiology.AgeStructuredSIRD Set
open WantedExt.Biology.Epidemiology.AgeStructuredSIRDWanted

namespace DomainsTest.Biology.Epidemiology.AgeStructuredSIRDSirdLinearizedInfections

noncomputable section

-- Adding `α₂` times the count to the slope leaves only the restoring term.
example {n : ℕ} (m : Parameters n) (a : Gains n) (T : ℝ) (hT : 0 < T) (x : ℝ → State n)
    (hx : m.IsSolutionOn (m.law a ∘ x) x (Icc 0 T)) (hd : ∀ t ∈ Icc 0 T, x t ∈ m.domain)
    (k : Fin n) (t : ℝ) (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun s => m.slope (x s) k + a.α₂ k * (x s).1.2 k)
      (-(a.α₁ k * (x t).1.2 k)) (Icc 0 T) t := by
  obtain ⟨hI, hz⟩ := sird_linearized_infections m a T hT x hx hd k t ht
  exact (hz.fun_add (hI.const_mul (a.α₂ k))).congr_deriv (by ring)

/-- A differentiable curve with continuous derivative given by the closed-loop field solves the
integral equation. -/
private theorem isSolutionOn_of_hasDerivAt {n : ℕ} {m : Parameters n} {a : Gains n}
    {x v : ℝ → State n} (hv : Continuous v) (hx : ∀ s, HasDerivAt x (v s) s)
    (hf : ∀ s, m.field (x s) (m.law a (x s)) = v s) (J : Set ℝ) :
    m.IsSolutionOn (m.law a ∘ x) x J := by
  intro t _
  simp only [Function.comp_apply, hf]
  exact ⟨hv.intervalIntegrable 0 t, by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hx s)
      (hv.intervalIntegrable 0 t), add_sub_cancel]⟩

/-- Two classes of size four. Both have infectious contacts with the second class only. -/
private def model : Parameters 2 where
  classes := two_pos
  size _ := 4
  contact _ j := ![0, 4] j
  transmission := 1
  recovery _ := 1
  mortality _ := 1
  efficacy _ := 1
  size_pos _ := by norm_num
  contact_nonneg _ j := by fin_cases j <;> norm_num
  transmission_mem := ⟨zero_lt_one, le_rfl⟩
  recovery_nonneg _ := zero_le_one
  mortality_nonneg _ := zero_le_one
  removal_pos _ := by norm_num
  efficacy_mem _ := ⟨zero_lt_one, le_rfl⟩

/-- The linear equations with these gains have the solutions `exp (-t / 2)` and `exp (-t)`. -/
private def gains : Gains 2 where
  α₁ := ![1 / 4, 1]
  α₂ := ![1, 2]
  first_pos k := by fin_cases k <;> norm_num
  second_pos k := by fin_cases k <;> norm_num

/-- An explicit closed-loop trajectory with a different decay rate in each class. -/
private def path (t : ℝ) : State 2 :=
  ((![3 / 2 * Real.exp (t / 2), 1], ![Real.exp (-t / 2), Real.exp (-t)]),
    (![1 + Real.exp (-t / 2) - 3 / 2 * Real.exp (t / 2), 0],
      ![3 - 2 * Real.exp (-t / 2), 3 - Real.exp (-t)]))

/-- The time derivative of the explicit trajectory. -/
private def velocity (t : ℝ) : State 2 :=
  ((![3 / 4 * Real.exp (t / 2), 0], ![-(1 / 2) * Real.exp (-t / 2), -Real.exp (-t)]),
    (![-(1 / 2) * Real.exp (-t / 2) - 3 / 4 * Real.exp (t / 2), 0],
      ![Real.exp (-t / 2), Real.exp (-t)]))

private theorem force_eq (i : Fin 2 → ℝ) (k : Fin 2) : model.force i k = i 1 := by
  simp [Parameters.force, model, Fin.sum_univ_two]

private theorem path_mem_domain (t : ℝ) : path t ∈ model.domain := by
  intro k
  rw [force_eq]
  fin_cases k <;> simp [path, Real.exp_ne_zero]

private theorem exp_neg_half (t : ℝ) : Real.exp (-t / 2) = (Real.exp (t / 2))⁻¹ := by
  rw [neg_div, Real.exp_neg]

private theorem exp_neg_eq (t : ℝ) : Real.exp (-t) = (Real.exp (t / 2))⁻¹ ^ 2 := by
  rw [← exp_neg_half, ← Real.exp_nat_mul]
  congr 1
  push_cast
  ring

/-- The slopes along the trajectory are the derivatives of its infected counts. -/
private theorem slope_path (t : ℝ) :
    model.slope (path t) = ![-(1 / 2) * Real.exp (-t / 2), -Real.exp (-t)] := by
  have h := (Real.exp_pos (t / 2)).ne'
  funext k
  rw [Parameters.slope, force_eq]
  fin_cases k
  · simp [path, model, Parameters.removal, exp_neg_half, exp_neg_eq]
    field_simp
    ring
  · simp [path, model, Parameters.removal]
    ring

/-- The rates of the quotient law along the trajectory. -/
private theorem law_path (t : ℝ) :
    model.law gains (path t) = ![-(1 / 2) - Real.exp (-t), -Real.exp (-t)] := by
  have h := (Real.exp_pos (t / 2)).ne'
  funext k
  simp only [Parameters.law, Parameters.drift, Parameters.coefficient, slope_path, force_eq]
  fin_cases k
  · simp [path, model, gains, Parameters.removal, exp_neg_half, exp_neg_eq]
    field_simp
    ring
  · simp [path, model, gains, Parameters.removal, exp_neg_eq]
    field_simp
    ring

private theorem field_path (t : ℝ) :
    model.field (path t) (model.law gains (path t)) = velocity t := by
  have h := (Real.exp_pos (t / 2)).ne'
  simp only [Parameters.field, slope_path, law_path, force_eq]
  ext k <;> fin_cases k <;> simp [path, velocity, model, exp_neg_half, exp_neg_eq]
  all_goals
    field_simp
    ring

private theorem hasDerivAt_path (t : ℝ) : HasDerivAt path (velocity t) t := by
  have h₁ : HasDerivAt (fun s : ℝ => Real.exp (s / 2)) (1 / 2 * Real.exp (t / 2)) t := by
    simpa [mul_comm] using ((hasDerivAt_id' t).div_const 2).exp
  have h₂ : HasDerivAt (fun s : ℝ => Real.exp (-s / 2)) (-(1 / 2) * Real.exp (-t / 2)) t := by
    simpa [mul_comm, neg_div] using ((hasDerivAt_id' t).neg.div_const 2).exp
  have h₃ : HasDerivAt (fun s : ℝ => Real.exp (-s)) (-Real.exp (-t)) t := by
    simpa using (hasDerivAt_id' t).neg.exp
  refine ((hasDerivAt_pi.mpr fun k => ?_).prodMk (hasDerivAt_pi.mpr fun k => ?_)).prodMk
    ((hasDerivAt_pi.mpr fun k => ?_).prodMk (hasDerivAt_pi.mpr fun k => ?_))
  all_goals fin_cases k
  · exact (h₁.const_mul (3 / 2)).congr_deriv (by simp; ring)
  · exact hasDerivAt_const t 1
  · exact h₂
  · exact h₃
  · exact ((h₂.const_add 1).fun_sub (h₁.const_mul (3 / 2))).congr_deriv (by simp; ring)
  · exact hasDerivAt_const t 0
  · exact ((h₂.const_mul 2).const_sub 3).congr_deriv (by simp)
  · exact (h₃.const_sub 3).congr_deriv (by simp)

private theorem isSolutionOn_path (J : Set ℝ) :
    model.IsSolutionOn (model.law gains ∘ path) path J := by
  refine isSolutionOn_of_hasDerivAt (v := velocity) ?_ hasDerivAt_path field_path J
  unfold velocity
  fun_prop

-- The trajectory starts at an admissible state.
example : path 0 ∈ model.box := by
  intro k
  fin_cases k <;> norm_num [path, model]

-- On `[0,1]` the theorem gives one-sided derivatives at the left endpoint. The slopes start at
-- `-1 / 2` and `-1`, and their derivatives are `1 / 4` and `1`.
example :
    HasDerivWithinAt (fun s => (path s).1.2 0) (-(1 / 2)) (Icc 0 1) 0 ∧
    HasDerivWithinAt (fun s => model.slope (path s) 0) (1 / 4) (Icc 0 1) 0 ∧
    HasDerivWithinAt (fun s => (path s).1.2 1) (-1) (Icc 0 1) 0 ∧
    HasDerivWithinAt (fun s => model.slope (path s) 1) 1 (Icc 0 1) 0 := by
  have h k := sird_linearized_infections model gains 1 one_pos path (isSolutionOn_path _)
    (fun t _ => path_mem_domain t) k 0 (left_mem_Icc.mpr zero_le_one)
  simp only [slope_path 0] at h
  refine ⟨(h 0).1.congr_deriv ?_, (h 0).2.congr_deriv ?_, (h 1).1.congr_deriv ?_,
    (h 1).2.congr_deriv ?_⟩ <;> norm_num [path, gains]

-- The same at the right endpoint, where the two classes have decayed by different factors.
example :
    HasDerivWithinAt (fun s => model.slope (path s) 0) (1 / 4 * Real.exp (-1 / 2)) (Icc 0 1) 1 ∧
    HasDerivWithinAt (fun s => model.slope (path s) 1) (Real.exp (-1)) (Icc 0 1) 1 := by
  have h k := (sird_linearized_infections model gains 1 one_pos path (isSolutionOn_path _)
    (fun t _ => path_mem_domain t) k 1 (right_mem_Icc.mpr zero_le_one)).2
  simp only [slope_path 1] at h
  exact ⟨(h 0).congr_deriv (by simp [path, gains]; ring),
    (h 1).congr_deriv (by simp [path, gains]; ring)⟩

/-- A trajectory without susceptibles. Infections decay at the removal rate two. -/
private def depleted (t : ℝ) : State 2 :=
  ((0, fun _ => Real.exp (-2 * t)),
    (fun _ => 2 - 1 / 2 * Real.exp (-2 * t), fun _ => 2 - 1 / 2 * Real.exp (-2 * t)))

private theorem slope_depleted (t : ℝ) (k : Fin 2) :
    model.slope (depleted t) k = -2 * Real.exp (-2 * t) := by
  simp [Parameters.slope, Parameters.removal, depleted, model]
  ring

-- The regularity hypothesis is needed. Without susceptibles the closed loop still has an
-- admissible solution, but the slope in the second class has derivative `4` at time zero, while
-- the linear expression is `-(2 * (-2)) - 1 * 1 = 3`.
example : depleted 0 ∈ model.box ∧
    model.IsSolutionOn (model.law gains ∘ depleted) depleted (Icc 0 1) ∧
    depleted 0 ∉ model.domain ∧
    ¬ HasDerivWithinAt (fun s => model.slope (depleted s) 1)
      (-(gains.α₂ 1 * model.slope (depleted 0) 1) - gains.α₁ 1 * (depleted 0).1.2 1)
      (Icc 0 1) 0 := by
  have he (t : ℝ) : HasDerivAt (fun s : ℝ => Real.exp (-2 * s)) (-2 * Real.exp (-2 * t)) t := by
    simpa [mul_comm] using ((hasDerivAt_id' t).const_mul (-2)).exp
  refine ⟨fun k => ?_, ?_, fun h => (h 1).1 rfl, fun h => ?_⟩
  · norm_num [depleted, model]
  · refine isSolutionOn_of_hasDerivAt
      (v := fun t => ((0, fun _ => -2 * Real.exp (-2 * t)),
        (fun _ => Real.exp (-2 * t), fun _ => Real.exp (-2 * t)))) (by fun_prop)
      (fun t => ?_) (fun t => ?_) _
    · have hr : HasDerivAt (fun s : ℝ => 2 - 1 / 2 * Real.exp (-2 * s)) (Real.exp (-2 * t)) t :=
        (((he t).const_mul (1 / 2)).const_sub 2).congr_deriv (by ring)
      exact ((hasDerivAt_const t 0).prodMk (hasDerivAt_pi.mpr fun _ => he t)).prodMk
        ((hasDerivAt_pi.mpr fun _ => hr).prodMk (hasDerivAt_pi.mpr fun _ => hr))
    · ext k <;> simp only [Parameters.field, slope_depleted] <;> simp [depleted, model]
  · have h' : HasDerivWithinAt (fun s => model.slope (depleted s) 1) 4 (Icc 0 1) 0 := by
      simp only [slope_depleted]
      exact ((he 0).const_mul (-2)).hasDerivWithinAt.congr_deriv (by norm_num)
    have hu := (uniqueDiffOn_Icc_zero_one 0 (left_mem_Icc.mpr zero_le_one)).eq_deriv _ h h'
    rw [slope_depleted] at hu
    norm_num [gains, depleted] at hu

end

end DomainsTest.Biology.Epidemiology.AgeStructuredSIRDSirdLinearizedInfections
