/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all Domains.Biology.Epidemiology.AgeStructuredSIRD
import Domains.Biology.Epidemiology.AgeStructuredSIRDSirdInputInvariance
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FinCases

/-!
# Tests for the invariance of the population box under nonnegative vaccination

* An explicit solution with infections, deaths and vaccination in two classes with different
  contacts, recovery and mortality rates, and efficacies. Its input is nonnegative on `[0, 1/2]`, so
  `WantedExt.Biology.Epidemiology.AgeStructuredSIRDWanted.sird_input_invariance` applies there.
  The same formulas are outside the box at time `2`.
* An explicit solution with a negative input that starts in the box and leaves it, so the sign
  hypothesis on the input cannot be dropped.
* Two consequences: bounds on the counts under a discontinuous input that vaccinates only one
  class, and invariance on the whole half-line.
-/

namespace DomainsTest.Biology.Epidemiology.AgeStructuredSIRDSirdInputInvariance

open Domains.Biology.Epidemiology.AgeStructuredSIRD MeasureTheory Set
open WantedExt.Biology.Epidemiology.AgeStructuredSIRDWanted

noncomputable section

/-- Two classes of size `4`. Class `0` meets both classes, and class `1` meets only itself.
Nobody dies in class `1`. -/
private def twoClasses : Parameters 2 where
  classes := two_pos
  size _ := 4
  contact := ![![2, 2], ![0, 2]]
  transmission := 1
  recovery := ![1, 2]
  mortality := ![1, 0]
  efficacy := ![1, 1 / 2]
  size_pos _ := four_pos
  contact_nonneg k j := by fin_cases k <;> fin_cases j <;> norm_num
  transmission_mem := ⟨zero_lt_one, le_rfl⟩
  recovery_nonneg k := by fin_cases k <;> norm_num
  mortality_nonneg k := by fin_cases k <;> norm_num
  removal_pos k := by fin_cases k <;> norm_num
  efficacy_mem k := by fin_cases k <;> norm_num

/-- The infected count of either class. -/
private def infected (t : ℝ) : ℝ := Real.exp (-t - t ^ 2 / 2)

/-- The vaccination rates, nonnegative and bounded on `[0, 1/2]`. -/
private def rate (t : ℝ) : Fin 2 → ℝ := ![1 / (1 - t) - infected t, 2 / (1 - t) - infected t]

/-- The deaths in class `0`. -/
private def deaths (t : ℝ) : ℝ := ∫ s in (0 : ℝ)..t, infected s

/-- The trajectory, with susceptible counts `1 - t` and `2 (1 - t)`. -/
private def trajectory (t : ℝ) : State 2 :=
  ((![1 - t, 2 * (1 - t)], ![infected t, infected t]),
    (![3 + t - infected t - deaths t, 2 + 2 * t - infected t], ![deaths t, 0]))

/-- The derivative of the trajectory. -/
private def velocity (t : ℝ) : State 2 :=
  ((![-1, -2], ![-((1 + t) * infected t), -((1 + t) * infected t)]),
    (![1 + t * infected t, 2 + (1 + t) * infected t], ![infected t, 0]))

private theorem continuous_infected : Continuous infected := by
  unfold infected
  fun_prop

private theorem hasDerivAt_infected (t : ℝ) :
    HasDerivAt infected (-((1 + t) * infected t)) t := by
  have h : HasDerivAt (fun s : ℝ => -s - s ^ 2 / 2) (-1 - t) t :=
    ((hasDerivAt_id' t).neg.sub ((hasDerivAt_pow 2 t).div_const 2)).congr_deriv (by norm_num)
  refine h.exp.congr_deriv ?_
  change infected t * (-1 - t) = _
  ring

private theorem hasDerivAt_trajectory (t : ℝ) : HasDerivAt trajectory (velocity t) t := by
  have hI := hasDerivAt_infected t
  have hD : HasDerivAt deaths (infected t) t :=
    (continuous_infected.integral_hasStrictDerivAt 0 t).hasDerivAt
  have hS : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := by
    simpa using (hasDerivAt_id' t).const_sub 1
  refine ((hasDerivAt_pi.mpr fun k => ?_).prodMk (hasDerivAt_pi.mpr fun k => ?_)).prodMk
    ((hasDerivAt_pi.mpr fun k => ?_).prodMk (hasDerivAt_pi.mpr fun k => ?_)) <;>
    fin_cases k
  · exact hS
  · simpa using hS.const_mul 2
  · exact hI
  · exact hI
  · refine ((((hasDerivAt_id' t).const_add 3).sub hI).sub hD).congr_deriv ?_
    change _ = 1 + t * infected t
    ring
  · refine ((((hasDerivAt_id' t).const_mul 2).const_add 2).sub hI).congr_deriv ?_
    change _ = 2 + (1 + t) * infected t
    ring
  · exact hD
  · exact hasDerivAt_const t 0

private theorem field_trajectory {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (1 / 2)) :
    twoClasses.field (trajectory t) (rate t) = velocity t := by
  have h : 1 - t ≠ 0 := by linarith [ht.2]
  ext k <;> fin_cases k <;>
    simp [Parameters.field, Parameters.slope, Parameters.force, Parameters.removal, twoClasses,
      trajectory, rate, velocity, Fin.sum_univ_two] <;>
    field_simp <;> ring

private theorem trajectory_isSolutionOn :
    twoClasses.IsSolutionOn rate trajectory (Icc 0 (1 / 2)) := by
  intro t ht
  have heq : EqOn velocity (fun s => twoClasses.field (trajectory s) (rate s)) (uIcc 0 t) := by
    intro s hs
    rw [uIcc_of_le ht.1] at hs
    exact (field_trajectory ⟨hs.1, hs.2.trans ht.2⟩).symm
  have hc : Continuous velocity := by
    have := continuous_infected
    unfold velocity
    fun_prop
  have hi := hc.intervalIntegrable (μ := volume) 0 t
  refine ⟨hi.congr (heq.mono uIoc_subset_uIcc), ?_⟩
  rw [← intervalIntegral.integral_congr heq,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hasDerivAt_trajectory s) hi,
    add_sub_cancel]

private theorem infected_le_one {t : ℝ} (ht : 0 ≤ t) : infected t ≤ 1 :=
  Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg t])

private theorem rate_nonneg {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (1 / 2)) (k : Fin 2) :
    0 ≤ rate t k := by
  have hI := infected_le_one ht.1
  have h : 0 < 1 - t := by linarith [ht.2]
  have h₁ : 1 ≤ 1 / (1 - t) := (one_le_div h).mpr (by linarith [ht.1])
  have h₂ : 1 ≤ 2 / (1 - t) := (one_le_div h).mpr (by linarith [ht.1])
  fin_cases k
  · exact sub_nonneg.mpr (hI.trans h₁)
  · exact sub_nonneg.mpr (hI.trans h₂)

private theorem intervalIntegrable_rate : IntervalIntegrable rate volume 0 (1 / 2) := by
  refine ContinuousOn.intervalIntegrable fun t ht => ContinuousAt.continuousWithinAt ?_
  rw [uIcc_of_le (by norm_num)] at ht
  have h : 1 - t ≠ 0 := by linarith [ht.2]
  have hI : ContinuousAt infected t := continuous_infected.continuousAt
  refine continuousAt_pi.mpr fun k => ?_
  fin_cases k
  · exact (continuousAt_const.div (continuousAt_const.sub continuousAt_id) h).sub hI
  · exact (continuousAt_const.div (continuousAt_const.sub continuousAt_id) h).sub hI

private theorem trajectory_zero_mem_box : trajectory 0 ∈ twoClasses.box := by
  intro k
  fin_cases k <;> norm_num [trajectory, twoClasses, infected, deaths]

/-- The theorem applies to the explicit solution on `[0, 1/2]`. -/
private theorem trajectory_mem_box : ∀ t ∈ Icc (0 : ℝ) (1 / 2), trajectory t ∈ twoClasses.box :=
  sird_input_invariance twoClasses (1 / 2) (by norm_num) rate (fun _ ht => rate_nonneg ht)
    intervalIntegrable_rate trajectory trajectory_zero_mem_box trajectory_isSolutionOn

-- The recovered count of class `0` gives a bound on the integral that counts its deaths.
example : ∫ s in (0 : ℝ)..(1 / 2), Real.exp (-s - s ^ 2 / 2) ≤ 7 / 2 := by
  have h : 0 ≤ 3 + 1 / 2 - infected (1 / 2) - deaths (1 / 2) :=
    (trajectory_mem_box (1 / 2) (by norm_num) 0).2.2.1
  have hI : 0 < infected (1 / 2) := Real.exp_pos _
  change deaths (1 / 2) ≤ 7 / 2
  linarith

-- Both classes have infections at all times, and both are being vaccinated at time `1/2`.
example : (∀ t k, 0 < (trajectory t).1.2 k) ∧ ∀ k, 0 < rate (1 / 2) k := by
  refine ⟨fun t k => by fin_cases k <;> exact Real.exp_pos _, fun k => ?_⟩
  have hI : infected (1 / 2) ≤ 1 := infected_le_one (by norm_num)
  fin_cases k
  · exact sub_pos.mpr (hI.trans_lt (by norm_num))
  · exact sub_pos.mpr (hI.trans_lt (by norm_num))

-- The conclusion is confined to the interval: later the same formulas leave the box.
example : trajectory 2 ∉ twoClasses.box := by
  intro h
  have h₀ : (0 : ℝ) ≤ 1 - 2 := (h 0).1
  norm_num at h₀

/-- A trajectory without infections and with the vaccination rate `-1` in one class. -/
private def signedTrajectory (t : ℝ) : State 1 :=
  ((fun _ => 2 * Real.exp t, 0), (fun _ => 4 - 2 * Real.exp t, 0))

-- The sign hypothesis is needed: at rate `-1` a solution on `[0, 1]` starts in the box but has a
-- negative recovered count at time `1`.
example : ∃ p : Parameters 1, IntervalIntegrable (fun _ _ => -1 : ℝ → Fin 1 → ℝ) volume 0 1 ∧
    signedTrajectory 0 ∈ p.box ∧
    p.IsSolutionOn (fun _ _ => -1) signedTrajectory (Icc 0 1) ∧ signedTrajectory 1 ∉ p.box := by
  let p : Parameters 1 :=
    { classes := one_pos
      size := fun _ => 4
      contact := fun _ _ => 1
      transmission := 1
      recovery := fun _ => 1
      mortality := fun _ => 1
      efficacy := fun _ => 1
      size_pos := fun _ => four_pos
      contact_nonneg := fun _ _ => zero_le_one
      transmission_mem := ⟨zero_lt_one, le_rfl⟩
      recovery_nonneg := fun _ => zero_le_one
      mortality_nonneg := fun _ => zero_le_one
      removal_pos := fun _ => add_pos one_pos one_pos
      efficacy_mem := fun _ => ⟨zero_lt_one, le_rfl⟩ }
  refine ⟨p, intervalIntegrable_const, fun k => ?_, fun t _ => ?_, fun h => ?_⟩
  · norm_num [signedTrajectory, p]
  · let v : ℝ → State 1 := fun s => ((fun _ => 2 * Real.exp s, 0), (fun _ => -(2 * Real.exp s), 0))
    have hf (s : ℝ) : p.field (signedTrajectory s) (fun _ => -1) = v s := by
      ext <;> simp [Parameters.field, Parameters.slope, Parameters.force, signedTrajectory, v, p]
    have hv : IntervalIntegrable v volume 0 t := by
      apply Continuous.intervalIntegrable
      unfold v
      fun_prop
    have hd (s : ℝ) : HasDerivAt signedTrajectory (v s) s := by
      have he := (Real.hasDerivAt_exp s).const_mul 2
      exact ((hasDerivAt_pi.mpr fun _ => he).prodMk (hasDerivAt_const s 0)).prodMk
        ((hasDerivAt_pi.mpr fun _ => he.const_sub 4).prodMk (hasDerivAt_const s 0))
    simp only [hf]
    exact ⟨hv, by rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s) hv,
      add_sub_cancel]⟩
  · have h₀ : 0 ≤ 4 - 2 * Real.exp 1 := (h 0).2.2.1
    linarith [Real.add_one_lt_exp one_ne_zero]

/-- A campaign that vaccinates class `0` at rate `3` until time `1`, and never class `1`. -/
private def campaign (t : ℝ) : Fin 2 → ℝ := (Iic (1 : ℝ)).indicator (fun _ => ![3, 0]) t

-- The input may jump. Infections and deaths in each class then stay at most the class size.
example (x : ℝ → State 2) (h₀ : x 0 ∈ twoClasses.box)
    (hx : twoClasses.IsSolutionOn campaign x (Icc 0 5)) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 5)
    (k : Fin 2) : (x t).1.2 k + (x t).2.2 k ≤ 4 := by
  have hnn : ∀ t ∈ Icc (0 : ℝ) 5, ∀ k, 0 ≤ campaign t k := by
    intro t _ k
    refine indicator_nonneg (s := Iic (1 : ℝ)) (f := fun _ => (![3, 0] : Fin 2 → ℝ)) ?_ t k
    intro _ _ k
    fin_cases k <;> norm_num
  have hint : IntervalIntegrable campaign volume 0 5 :=
    ⟨intervalIntegrable_const.1.indicator measurableSet_Iic,
      intervalIntegrable_const.2.indicator measurableSet_Iic⟩
  obtain ⟨hS, -, hR, -, hN⟩ :=
    sird_input_invariance twoClasses 5 (by norm_num) campaign hnn hint x h₀ hx t ht k
  change _ = (4 : ℝ) at hN
  linarith

-- For a nonnegative locally integrable input, any solution starting in the box stays in the box.
example {n : ℕ} (m : Parameters n) (u : ℝ → Fin n → ℝ) (hu : ∀ t ≥ 0, ∀ k, 0 ≤ u t k)
    (hint : ∀ T ≥ 0, IntervalIntegrable u volume 0 T) (x : ℝ → State n) (h₀ : x 0 ∈ m.box)
    (hx : m.IsSolutionOn u x (Ici 0)) : ∀ t ≥ 0, x t ∈ m.box := fun T hT =>
  sird_input_invariance m T hT u (fun t ht => hu t ht.1) (hint T hT) x h₀
    (fun t ht => hx t ht.1) T ⟨hT, le_rfl⟩

end

end DomainsTest.Biology.Epidemiology.AgeStructuredSIRDSirdInputInvariance
