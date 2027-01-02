/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.AgeStructuredSIRDSirdSaturatedAttraction
import all Domains.Biology.Epidemiology.AgeStructuredSIRD
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tests for attractivity under saturated vaccination feedback

The model has two classes of size `4` that infect each other and whose vaccines have the different
efficacies `1` and `1 / 2`. The controller vaccinates each class at half the positive part of the
smaller excess of its susceptible count over `1` and its infected count over `1 / 2`. It is a
Lipschitz saturation of the
quotient law for gains that satisfy the nonnegativity prescription, and both of its rates are
positive at the initial state, where both classes are infected. We check all these hypotheses and
derive from
`WantedExt.Biology.Epidemiology.AgeStructuredSIRDWanted.sird_saturated_attraction` that some global
solution starts there, that along every such solution both infections die out and the vaccination
rates tend to zero, and that the negated controller is not a saturation for any cutoffs and cap.
-/

noncomputable section

open Domains.Biology.Epidemiology.AgeStructuredSIRD Set Filter Topology
open WantedExt.Biology.Epidemiology.AgeStructuredSIRDWanted

namespace DomainsTest.Biology.Epidemiology.AgeStructuredSIRDSirdSaturatedAttraction

/-- Two mixing classes of size `4` with total removal rate `2` and unequal vaccine efficacies. -/
private def mixedModel : Parameters 2 where
  classes := Nat.zero_lt_two
  size _ := 4
  contact _ _ := 2
  transmission := 1
  recovery _ := 1
  mortality _ := 1
  efficacy := ![1, 1 / 2]
  size_pos _ := by norm_num
  contact_nonneg _ _ := by norm_num
  transmission_mem := ⟨zero_lt_one, le_rfl⟩
  recovery_nonneg _ := zero_le_one
  mortality_nonneg _ := zero_le_one
  removal_pos _ := by norm_num
  efficacy_mem k := by fin_cases k <;> norm_num

/-- Gains with `α₁ = 13 > 2 * 6` and `α₂ = 2 + 6`. -/
private def gains : Gains 2 :=
  ⟨fun _ => 13, fun _ => 8, fun _ => by norm_num, fun _ => by norm_num⟩

/-- The controller: half the smaller cutoff excess, or zero when a count is below its cutoff. -/
private def controller (y : State 2) (k : Fin 2) : ℝ :=
  1 / 2 * max 0 (min (y.1.1 k - 1) (y.1.2 k - 1 / 2))

/-- Susceptible counts `2, 3` and infected counts `2, 1`; nobody is removed yet. -/
private def start : State 2 := ((![2, 3], ![2, 1]), (0, 0))

private lemma start_mem : start ∈ mixedModel.box := by
  intro k
  fin_cases k <;> norm_num [mixedModel, start]

private lemma controller_start : controller start 0 = 1 / 2 ∧ controller start 1 = 1 / 4 := by
  norm_num [controller, start]

private lemma gainCondition : mixedModel.GainCondition gains := by
  have hrem : mixedModel.removal = fun _ => 2 := by
    funext k
    norm_num [Parameters.removal, mixedModel]
  intro k
  have hsup : Finset.univ.sup' ⟨⟨0, mixedModel.classes⟩, Finset.mem_univ _⟩
      mixedModel.removal = 2 :=
    Finset.sup'_eq_of_forall _ _ fun j _ => congrFun hrem j
  dsimp only
  rw [hsup, hrem]
  norm_num [mixedModel, gains]

private lemma lipschitz_controller : LipschitzWith 1 controller := by
  refine LipschitzWith.of_dist_le_mul fun x y => (dist_pi_le_iff (by positivity)).2 fun k => ?_
  have hS : |x.1.1 k - y.1.1 k| ≤ dist x y :=
    (dist_le_pi_dist x.1.1 y.1.1 k).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hI : |x.1.2 k - y.1.2 k| ≤ dist x y :=
    (dist_le_pi_dist x.1.2 y.1.2 k).trans ((le_max_right _ _).trans (le_max_left _ _))
  have h1 := abs_max_sub_max_le_max 0 (min (x.1.1 k - 1) (x.1.2 k - 1 / 2)) 0
    (min (y.1.1 k - 1) (y.1.2 k - 1 / 2))
  have h2 := abs_min_sub_min_le_max (x.1.1 k - 1) (x.1.2 k - 1 / 2) (y.1.1 k - 1)
    (y.1.2 k - 1 / 2)
  rw [sub_self, abs_zero] at h1
  rw [sub_sub_sub_cancel_right, sub_sub_sub_cancel_right] at h2
  have h3 := h1.trans (max_le dist_nonneg (h2.trans (max_le hS hI)))
  rw [Real.dist_eq, controller, controller, ← mul_sub, abs_mul, abs_of_pos one_half_pos,
    NNReal.coe_one, one_mul]
  linarith [dist_nonneg (x := x) (y := y)]

/-- On the population box with positive counts, the raw law is at least half the susceptible
count. -/
private lemma half_le_law {y : State 2} (hy : y ∈ mixedModel.box) {k : Fin 2} (hS : 0 < y.1.1 k)
    (hI : 0 < y.1.2 k) : 1 / 2 * y.1.1 k ≤ mixedModel.law gains y k := by
  obtain ⟨hS0, hI0, hR0, hD0, hN0⟩ := hy 0
  obtain ⟨hS1, hI1, hR1, hD1, hN1⟩ := hy 1
  change _ = (4 : ℝ) at hN0
  change _ = (4 : ℝ) at hN1
  have hsum : y.1.2 k ≤ y.1.2 0 + y.1.2 1 ∧ y.1.1 k ≤ y.1.1 0 + y.1.1 1 := by
    fin_cases k <;> constructor <;> simp <;> linarith
  have hF : 0 < (y.1.2 0 + y.1.2 1) / 2 := by linarith
  have heff : 0 < mixedModel.efficacy k ∧ mixedModel.efficacy k ≤ 1 := mixedModel.efficacy_mem k
  have hlaw : mixedModel.law gains y k = (4 - (y.1.2 0 + y.1.2 1) / 2 + (y.1.1 0 + y.1.1 1) / 2 +
      y.1.2 k / (y.1.1 k * ((y.1.2 0 + y.1.2 1) / 2))) / mixedModel.efficacy k := by
    have hforce (i : Fin 2 → ℝ) (j) : mixedModel.force i j = (i 0 + i 1) / 2 := by
      norm_num [Parameters.force, mixedModel, Fin.sum_univ_two]
      ring
    have hrem (j) : mixedModel.removal j = 2 := by norm_num [Parameters.removal, mixedModel]
    have hne : y.1.2 0 + y.1.2 1 ≠ 0 := by linarith
    simp only [Parameters.law, Parameters.drift, Parameters.coefficient, Parameters.slope, hforce,
      hrem, gains]
    field_simp [heff.1.ne', hS.ne']
    ring
  have hpos : 0 < y.1.2 k / (y.1.1 k * ((y.1.2 0 + y.1.2 1) / 2)) := by positivity
  rw [hlaw, le_div_iff₀ heff.1]
  exact (mul_le_of_le_one_right (by positivity) heff.2).trans (by linarith)

private lemma isSaturation :
    mixedModel.IsSaturation gains (fun _ => 1) (fun _ => 1 / 2) 4 controller := by
  refine ⟨fun _ => by norm_num [mixedModel], by norm_num, ⟨1, lipschitz_controller⟩,
    fun _ => 1 / 2, fun _ => 1, fun _ => ⟨by norm_num, zero_lt_one⟩, fun y hy k => ?_⟩
  obtain ⟨hS, hI, hR, hD, hN⟩ := hy k
  change _ = (4 : ℝ) at hN
  have h0 : 0 ≤ controller y k := mul_nonneg (by norm_num) (le_max_left _ _)
  have hforce : 1 / 2 * y.1.2 k ≤ mixedModel.force y.1.2 k := by
    have h1 := (hy 0).2.1
    have h2 := (hy 1).2.1
    fin_cases k <;> norm_num [Parameters.force, mixedModel, Fin.sum_univ_two] <;> linarith
  have hleI : controller y k ≤ 1 / 2 * y.1.2 k :=
    mul_le_mul_of_nonneg_left (max_le hI ((min_le_right _ _).trans (by linarith))) (by norm_num)
  have hcap : controller y k ≤ 4 := by linarith
  change controller y k = max (-min 4 (min (controller y k) (1 * mixedModel.force y.1.2 k)))
    (min (min 4 (min (controller y k) (1 * mixedModel.force y.1.2 k))) (mixedModel.law gains y k))
  rw [one_mul, min_eq_left (hleI.trans hforce), min_eq_right hcap]
  rcases h0.eq_or_lt with h | h
  · rw [← h, neg_zero, max_eq_left (min_le_left _ _)]
  · have hgap := (lt_max_iff.1 (pos_of_mul_pos_right h (by norm_num))).resolve_left (lt_irrefl _)
    obtain ⟨h1, h2⟩ := lt_min_iff.1 hgap
    have hleS : controller y k ≤ 1 / 2 * y.1.1 k :=
      mul_le_mul_of_nonneg_left (max_le hS ((min_le_left _ _).trans (by linarith))) (by norm_num)
    have hraw := hleS.trans (half_le_law hy (k := k) (by linarith) (by linarith))
    rw [min_eq_left hraw, max_eq_right (neg_le_self h0)]

-- The initial state is admissible, both classes are infected, and both are being vaccinated.
example : start ∈ mixedModel.box ∧ (∀ k, 0 < start.1.2 k) ∧ ∀ k, 0 < controller start k := by
  refine ⟨start_mem, fun k => ?_, fun k => ?_⟩
  · fin_cases k <;> norm_num [start]
  · fin_cases k
    · exact controller_start.1 ▸ by norm_num
    · exact controller_start.2 ▸ by norm_num

-- A global closed-loop solution starts there.
example : ∃ x : ℝ → State 2, x 0 = start ∧ mixedModel.IsSolutionOn (controller ∘ x) x (Ici 0) :=
  (sird_saturated_attraction mixedModel gains gainCondition _ _ _ _ isSaturation start
    start_mem).2.1

-- Along every such solution both infections die out and both vaccination rates tend to zero.
example (x : ℝ → State 2) (h₀ : x 0 = start)
    (hx : mixedModel.IsSolutionOn (controller ∘ x) x (Ici 0)) (k : Fin 2) :
    Tendsto (fun t => (x t).1.2 k) atTop (𝓝 0) ∧
      Tendsto (fun t => controller (x t) k) atTop (𝓝 0) := by
  obtain ⟨y, -, hy, hlim⟩ := (sird_saturated_attraction mixedModel gains gainCondition _ _ _ _
    isSaturation start start_mem).2.2 x h₀ hx
  have hI : Tendsto (fun t => (x t).1.2 k) atTop (𝓝 (y.1.2 k)) :=
    ((continuous_apply k).tendsto _).comp hlim.fst_nhds.snd_nhds
  have hθ : Tendsto (fun t => controller (x t) k) atTop (𝓝 (controller y k)) :=
    ((continuous_apply k).tendsto _).comp ((lipschitz_controller.continuous.tendsto y).comp hlim)
  have hzero : controller y k = 0 := by
    rw [controller, (hy k).1, max_eq_left ((min_le_right _ _).trans (by norm_num)), mul_zero]
  exact ⟨(hy k).1 ▸ hI, hzero ▸ hθ⟩

-- With the prescribed gains the sign cannot be reversed: the negated controller has a negative rate
-- at the initial state, so it is not a saturation, whatever the cutoffs and the cap.
example (s i : Fin 2 → ℝ) (cap : ℝ) :
    ¬ mixedModel.IsSaturation gains s i cap fun y k => -controller y k := by
  intro h
  have h1 := (sird_saturated_attraction mixedModel gains gainCondition _ _ _ _ h start start_mem).1
    start start_mem 0
  rw [controller_start.1] at h1
  norm_num at h1

end DomainsTest.Biology.Epidemiology.AgeStructuredSIRDSirdSaturatedAttraction
