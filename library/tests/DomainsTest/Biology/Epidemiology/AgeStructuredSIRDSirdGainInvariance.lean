/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all Domains.Biology.Epidemiology.AgeStructuredSIRD
import Domains.Biology.Epidemiology.AgeStructuredSIRDSirdGainInvariance
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Tests for the nonnegative vaccination gains of the age-structured SIRD model

* Sign of the law: two classes with removal rates `1` and `3`, at a regular state where the first
  class has no infections. The prescribed gains give nonnegative rates. If the first class uses
  its own removal rate in place of the largest one, its rate at that state is `-1/2`.
* Invariance: one class with removal rate `2`, contact rate `4` and gains `(15, 8)`. The closed
  loop from `S = 3`, `I = 1`, `R = D = 0` is written in closed form in `exp (-t)`. It is regular on
  `[0, 1/5]`, so the theorem keeps it in the box there, although it starts on two faces. The same
  formula has left the box at time `1`, where `S < 0`.
-/

namespace DomainsTest.Biology.Epidemiology.AgeStructuredSIRDSirdGainInvariance

open Domains.Biology.Epidemiology.AgeStructuredSIRD Set MeasureTheory
open WantedExt.Biology.Epidemiology.AgeStructuredSIRDWanted

noncomputable section

/-! ### Sign of the law with two classes -/

private def twoClasses : Parameters 2 where
  classes := two_pos
  size _ := 4
  contact _ _ := 1
  transmission := 1
  recovery := ![1, 2]
  mortality := ![0, 1]
  efficacy _ := 1 / 2
  size_pos _ := by norm_num
  contact_nonneg _ _ := zero_le_one
  transmission_mem := ⟨zero_lt_one, le_rfl⟩
  recovery_nonneg := by simp [Fin.forall_fin_two]
  mortality_nonneg := by simp [Fin.forall_fin_two]
  removal_pos := by norm_num [Fin.forall_fin_two]
  efficacy_mem _ := by norm_num

-- Here `b = 3 + 2` in both classes.
private def twoGains : Gains 2 where
  α₁ := ![6, 16]
  α₂ := ![6, 8]
  first_pos := by norm_num [Fin.forall_fin_two]
  second_pos := by norm_num [Fin.forall_fin_two]

-- The same recipe for the first class with its own removal rate `1` in place of the largest, `3`.
private def ownRateGains : Gains 2 where
  α₁ := ![4, 16]
  α₂ := ![4, 8]
  first_pos := by norm_num [Fin.forall_fin_two]
  second_pos := by norm_num [Fin.forall_fin_two]

private def twoState : State 2 := ((![1, 1], ![0, 3]), (![3, 0], ![0, 0]))

private theorem twoGains_condition : twoClasses.GainCondition twoGains := by
  have hu : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
  norm_num [Parameters.GainCondition, Parameters.removal, twoClasses, twoGains, hu,
    Fin.forall_fin_two]

private theorem twoState_mem : twoState ∈ twoClasses.box ∩ twoClasses.domain := by
  norm_num [Parameters.box, Parameters.domain, Parameters.force, twoClasses, twoState,
    Fin.forall_fin_two, Fin.sum_univ_two]

example : (∀ k, 0 ≤ twoClasses.law twoGains twoState k) ∧
    twoClasses.law ownRateGains twoState 0 = -1 / 2 := by
  refine ⟨(sird_gain_invariance twoClasses twoGains twoGains_condition).1 twoState twoState_mem, ?_⟩
  norm_num [Parameters.law, Parameters.drift, Parameters.coefficient, Parameters.slope,
    Parameters.force, Parameters.removal, twoClasses, ownRateGains, twoState, Fin.sum_univ_two]

-- The sign has a dynamical meaning: the feedback never returns anyone to a susceptible class.
example (k : Fin 2) :
    (twoClasses.field twoState (twoClasses.law twoGains twoState)).1.1 k ≤
      (twoClasses.field twoState 0).1.1 k := by
  have h := (sird_gain_invariance twoClasses twoGains twoGains_condition).1 twoState twoState_mem k
  have hv := mul_nonneg (mul_nonneg (twoClasses.efficacy_mem k).1.le h) (twoState_mem.1 k).1
  simp only [Parameters.field, Pi.zero_apply, mul_zero, zero_mul]
  linarith

/-! ### Invariance along an explicit closed loop -/

private def oneClass : Parameters 1 where
  classes := one_pos
  size _ := 4
  contact _ _ := 4
  transmission := 1
  recovery _ := 1
  mortality _ := 1
  efficacy _ := 1
  size_pos _ := by norm_num
  contact_nonneg _ _ := by norm_num
  transmission_mem := ⟨zero_lt_one, le_rfl⟩
  recovery_nonneg _ := zero_le_one
  mortality_nonneg _ := zero_le_one
  removal_pos _ := by norm_num
  efficacy_mem _ := ⟨zero_lt_one, le_rfl⟩

private def oneGains : Gains 1 :=
  ⟨fun _ => 15, fun _ => 8, fun _ => by norm_num, fun _ => by norm_num⟩

private theorem oneGains_condition : oneClass.GainCondition oneGains := by
  have hu : (Finset.univ : Finset (Fin 1)) = {0} := by decide
  norm_num [Parameters.GainCondition, Parameters.removal, oneClass, oneGains, hu]

-- The four counts as functions of `a = exp (-t)`. The infected count `3 a³ - 2 a⁵` solves
-- `I'' = -8 I' - 15 I`, and `S = (I' + 2 I) / I`.
private def susceptible (a : ℝ) : ℝ := (6 * a ^ 2 - 3) / (3 - 2 * a ^ 2)
private def infected (a : ℝ) : ℝ := 3 * a ^ 3 - 2 * a ^ 5
private def deceased (a : ℝ) : ℝ := 3 / 5 - a ^ 3 + 2 / 5 * a ^ 5

private def loop (t : ℝ) : State 1 :=
  ((fun _ => susceptible (Real.exp (-t)), fun _ => infected (Real.exp (-t))),
    (fun _ => 4 - susceptible (Real.exp (-t)) - infected (Real.exp (-t)) - deceased (Real.exp (-t)),
      fun _ => deceased (Real.exp (-t))))

-- The rate of loss of susceptibles along `loop`, then the derivative of `loop`.
private def lossRate (a : ℝ) : ℝ := 24 * a ^ 2 / (3 - 2 * a ^ 2) ^ 2

private def velocity (t : ℝ) : State 1 :=
  ((fun _ => -lossRate (Real.exp (-t)),
      fun _ => 10 * Real.exp (-t) ^ 5 - 9 * Real.exp (-t) ^ 3),
    (fun _ => lossRate (Real.exp (-t)) - (10 * Real.exp (-t) ^ 5 - 9 * Real.exp (-t) ^ 3) -
        infected (Real.exp (-t)),
      fun _ => infected (Real.exp (-t))))

private theorem exp_bounds {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (1 / 5)) :
    4 / 5 ≤ Real.exp (-t) ∧ Real.exp (-t) ≤ 1 :=
  ⟨by linarith [Real.add_one_le_exp (-t), ht.2], Real.exp_le_one_iff.2 (by linarith [ht.1])⟩

private theorem signs {a : ℝ} (h : 4 / 5 ≤ a ∧ a ≤ 1) :
    0 < 6 * a ^ 2 - 3 ∧ 0 < 3 - 2 * a ^ 2 ∧ 0 < infected a := by
  have h₁ : 0 < 6 * a ^ 2 - 3 := by nlinarith
  have h₂ : 0 < 3 - 2 * a ^ 2 := by nlinarith
  refine ⟨h₁, h₂, ?_⟩
  have h₃ : infected a = a ^ 3 * (3 - 2 * a ^ 2) := by unfold infected; ring
  rw [h₃]
  exact mul_pos (pow_pos (by linarith) 3) h₂

private theorem loop_zero : loop 0 = ((fun _ => 3, fun _ => 1), (0, 0)) := by
  ext <;> norm_num [loop, susceptible, infected, deceased]

private theorem loop_mem_domain {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (1 / 5)) :
    loop t ∈ oneClass.domain := by
  obtain ⟨h₁, h₂, h₃⟩ := signs (exp_bounds ht)
  intro k
  refine ⟨(div_pos h₁ h₂).ne', ?_⟩
  simpa [Parameters.force, oneClass, loop] using h₃.ne'

private theorem slope_identity {a : ℝ} (h : 3 - 2 * a ^ 2 ≠ 0) :
    susceptible a * infected a - 2 * infected a = 10 * a ^ 5 - 9 * a ^ 3 := by
  have hq : susceptible a * (3 - 2 * a ^ 2) = 6 * a ^ 2 - 3 := div_mul_cancel₀ _ h
  unfold infected
  linear_combination a ^ 3 * hq

private theorem lossRate_eq {a : ℝ} (h : 3 - 2 * a ^ 2 ≠ 0) :
    lossRate a = (susceptible a + 1) * (susceptible a + 3) := by
  have hq : susceptible a * (3 - 2 * a ^ 2) = 6 * a ^ 2 - 3 := div_mul_cancel₀ _ h
  rw [lossRate, div_eq_iff (pow_ne_zero 2 h)]
  linear_combination
    -(susceptible a * (3 - 2 * a ^ 2) + (6 * a ^ 2 - 3) + 4 * (3 - 2 * a ^ 2)) * hq

private theorem oneClass_force (i : Fin 1 → ℝ) (k : Fin 1) : oneClass.force i k = i k := by
  obtain rfl := Fin.eq_zero k
  norm_num [Parameters.force, oneClass]

private theorem oneClass_removal (k : Fin 1) : oneClass.removal k = 2 := by
  norm_num [Parameters.removal, oneClass]

private theorem field_loop {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (1 / 5)) :
    oneClass.field (loop t) (oneClass.law oneGains (loop t)) = velocity t := by
  obtain ⟨h₁, h₂, h₃⟩ := signs (exp_bounds ht)
  have hS : susceptible (Real.exp (-t)) ≠ 0 := (div_pos h₁ h₂).ne'
  have hslope : oneClass.slope (loop t) = fun _ =>
      susceptible (Real.exp (-t)) * infected (Real.exp (-t)) - 2 * infected (Real.exp (-t)) := by
    ext k
    simp only [Parameters.slope, oneClass_force, oneClass_removal, loop]
  have hv (k : Fin 1) : oneClass.efficacy k * oneClass.law oneGains (loop t) k * (loop t).1.1 k =
      lossRate (Real.exp (-t)) - susceptible (Real.exp (-t)) * infected (Real.exp (-t)) := by
    have he : oneClass.efficacy k = 1 := rfl
    have hc : oneClass.coefficient (loop t) k =
        -(susceptible (Real.exp (-t)) * infected (Real.exp (-t))) := by
      simp only [Parameters.coefficient, oneClass_force, loop, he, one_mul]
    have hS' : (loop t).1.1 k = susceptible (Real.exp (-t)) := rfl
    rw [he, one_mul, hS', Parameters.law, hc, div_mul_eq_mul_div,
      div_eq_iff (neg_ne_zero.2 (mul_ne_zero hS h₃.ne'))]
    simp only [Parameters.drift, hslope, oneClass_force, oneClass_removal]
    simp only [loop, oneGains]
    linear_combination susceptible (Real.exp (-t)) * infected (Real.exp (-t)) * lossRate_eq h₂.ne'
  have hs := slope_identity h₂.ne'
  refine Prod.ext (Prod.ext (funext fun k => ?_) (hslope.trans (funext fun _ => hs)))
    (Prod.ext (funext fun k => ?_) (funext fun k => ?_))
  · simp only [Parameters.field, hv, oneClass_force]
    simp only [loop, velocity]
    ring
  · simp only [Parameters.field, hv]
    simp only [loop, velocity, oneClass]
    linarith
  · simp only [Parameters.field, loop, velocity, oneClass, one_mul]

private theorem hasDerivAt_loop {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (1 / 5)) :
    HasDerivAt loop (velocity t) t := by
  have h₂ := (signs (exp_bounds ht)).2.1.ne'
  have ha : HasDerivAt (fun s : ℝ => Real.exp (-s)) (-Real.exp (-t)) t := by
    simpa using (hasDerivAt_id' t).neg.exp
  have hS : HasDerivAt (fun s => susceptible (Real.exp (-s))) (-lossRate (Real.exp (-t))) t := by
    refine ((((ha.pow 2).const_mul 6).sub_const 3).div
      (((ha.pow 2).const_mul 2).const_sub 3) h₂).congr_deriv ?_
    simp only [lossRate, Pi.pow_apply]
    field_simp
    push_cast
    ring
  have hI : HasDerivAt (fun s => infected (Real.exp (-s)))
      (10 * Real.exp (-t) ^ 5 - 9 * Real.exp (-t) ^ 3) t := by
    refine (((ha.pow 3).const_mul 3).sub ((ha.pow 5).const_mul 2)).congr_deriv ?_
    push_cast
    ring
  have hD : HasDerivAt (fun s => deceased (Real.exp (-s))) (infected (Real.exp (-t))) t := by
    refine (((ha.pow 3).const_sub (3 / 5)).add ((ha.pow 5).const_mul (2 / 5))).congr_deriv ?_
    unfold infected
    push_cast
    ring
  have hR := ((hS.const_sub 4).sub hI).sub hD
  rw [neg_neg] at hR
  exact ((hasDerivAt_pi.2 fun _ => hS).prodMk (hasDerivAt_pi.2 fun _ => hI)).prodMk
    ((hasDerivAt_pi.2 fun _ => hR).prodMk (hasDerivAt_pi.2 fun _ => hD))

private theorem continuousOn_velocity : ContinuousOn velocity (Icc 0 (1 / 5)) := by
  have h : ContinuousOn (fun t => lossRate (Real.exp (-t))) (Icc 0 (1 / 5)) := by
    unfold lossRate
    exact ContinuousOn.div (by fun_prop) (by fun_prop) fun t ht =>
      pow_ne_zero 2 (signs (exp_bounds ht)).2.1.ne'
  unfold velocity infected
  fun_prop

private theorem loop_isSolutionOn :
    oneClass.IsSolutionOn (oneClass.law oneGains ∘ loop) loop (Icc 0 (1 / 5)) := by
  intro t ht
  have hsub : uIcc 0 t ⊆ Icc (0 : ℝ) (1 / 5) := by
    rw [uIcc_of_le ht.1]
    exact Icc_subset_Icc_right ht.2
  have hv : IntervalIntegrable velocity volume 0 t :=
    (continuousOn_velocity.mono hsub).intervalIntegrable
  have he : EqOn velocity (fun s => oneClass.field (loop s) ((oneClass.law oneGains ∘ loop) s))
      (uIcc 0 t) := fun s hs => (field_loop (hsub hs)).symm
  refine ⟨hv.congr (he.mono uIoc_subset_uIcc), ?_⟩
  rw [← intervalIntegral.integral_congr he,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s hs => hasDerivAt_loop (hsub hs)) hv,
    add_sub_cancel]

private theorem loop_zero_mem_box : loop 0 ∈ oneClass.box := by
  rw [loop_zero]
  norm_num [Parameters.box, oneClass]

private theorem loop_mem_box {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (1 / 5)) : loop t ∈ oneClass.box :=
  (sird_gain_invariance oneClass oneGains oneGains_condition).2 (1 / 5) (by norm_num) loop
    loop_zero_mem_box loop_isSolutionOn (fun _ => loop_mem_domain) t ht

-- The recovered and deceased counts start at zero and cannot become negative. The first of these
-- is an inequality between the other three counts that is an equality at time zero.
example {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (1 / 5)) :
    susceptible (Real.exp (-t)) + infected (Real.exp (-t)) + deceased (Real.exp (-t)) ≤ 4 ∧
      0 ≤ deceased (Real.exp (-t)) := by
  obtain ⟨-, -, hR, hD, -⟩ := loop_mem_box ht 0
  refine ⟨?_, hD⟩
  have h : 0 ≤ 4 - susceptible (Real.exp (-t)) - infected (Real.exp (-t)) -
    deceased (Real.exp (-t)) := hR
  linarith

-- Regularity matters. At time one the susceptible count of the same formula is negative.
example : loop 1 ∉ oneClass.box := by
  intro h
  have h₀ : 0 ≤ susceptible (Real.exp (-1)) := (h 0).1
  have he : Real.exp (-1) < 1 / 2 := by
    rw [Real.exp_neg, one_div]
    exact inv_strictAnti₀ two_pos (by linarith [Real.add_one_lt_exp one_ne_zero])
  have hp := Real.exp_pos (-1)
  have hsq : Real.exp (-1) ^ 2 < 1 / 4 := by nlinarith
  exact absurd h₀ (not_le.2 (div_neg_of_neg_of_pos (by linarith) (by linarith)))

end

end DomainsTest.Biology.Epidemiology.AgeStructuredSIRDSirdGainInvariance
