/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.StatisticalGenetics.ExactWeightIVW
import Mathlib.Data.Fin.VecNotation
import Mathlib.Probability.Independence.Basic
import Mathlib.Tactic.NormNum

/-!
# Checks for exact weights and the generalized Q statistic

* For two variants with associations `(1, 2)` and `(3, 2)` and unit standard errors, the statistic
  at slope `1` is `2`.
* For the same data, the second-order weights are `1 / 10` and `2`.
* For the same associations and outcome standard errors, with exposure standard errors `(1, 0)`,
  the first two slopes of the iteration are `7 / 5` and `371 / 321`.
* For one variant with exposure association `0`, outcome association `1`, unit standard errors and
  slope `1`, the statistic is `0` and the residual form is `1 / 2`.
* If every exposure association is `0`, every real slope is an exact estimate.
* The coordinates of a product of four standard normal laws satisfy the error hypotheses of
  `exactWeightIVW_generalizedCochranQ` for two variants.
-/

open MeasureTheory ProbabilityTheory
open MathlibExt.Biology.StatisticalGenetics.MendelianRandomization
open Domains.Biology.StatisticalGenetics.ExactWeightIVW

example : generalizedCochranQ ![1, 2] ![3, 2] ![1, 1] ![1, 1] 1 = 2 := by
  norm_num [generalizedCochranQ, exactWeight, ratioEstimate, Fin.sum_univ_two]

example : secondOrderWeight ![1, 2] ![3, 2] ![1, 1] ![1, 1] 0 = 1 / 10 ∧
    secondOrderWeight ![1, 2] ![3, 2] ![1, 1] ![1, 1] 1 = 2 := by
  constructor <;> norm_num [secondOrderWeight, exactWeight, ratioEstimate]

example : iterativeIVW ![1, 2] ![3, 2] ![1, 0] ![1, 1] 0 = 7 / 5 ∧
    iterativeIVW ![1, 2] ![3, 2] ![1, 0] ![1, 1] 1 = 371 / 321 := by
  have h : iterativeIVW ![1, 2] ![3, 2] ![1, 0] ![1, 1] 0 = 7 / 5 := by
    norm_num [iterativeIVW, ivw, ivwWeight, Fin.sum_univ_two]
  refine ⟨h, ?_⟩
  change weightedMean (exactWeight ![1, 2] ![1, 0] ![1, 1]
    (iterativeIVW ![1, 2] ![3, 2] ![1, 0] ![1, 1] 0)) (ratioEstimate ![1, 2] ![3, 2]) = 371 / 321
  rw [h]
  norm_num [weightedMean, exactWeight, ratioEstimate, Fin.sum_univ_two]

example :
    generalizedCochranQ (ι := Fin 1) (fun _ => 0) (fun _ => 1) (fun _ => 1) (fun _ => 1) 1 = 0 ∧
      ∑ _j : Fin 1, ((1 : ℝ) - 1 * 0) ^ 2 / (1 ^ 2 + 1 ^ 2 * 1 ^ 2) = 1 / 2 := by
  constructor <;> norm_num [generalizedCochranQ, exactWeight, ratioEstimate]

example {ι : Type*} [Fintype ι] (y σX σY : ι → ℝ) (b : ℝ) :
    IsExactIVWEstimate (fun _ => 0) y σX σY b := by
  refine isMinOn_univ_iff.2 fun c => ?_
  simp [generalizedCochranQ, exactWeight]

example : ∃ ε η : Fin 2 → ((Fin 2 ⊕ Fin 2) → ℝ) → ℝ,
    (∀ j, HasLaw (ε j) (gaussianReal 0 1) (Measure.pi fun _ => gaussianReal 0 1)) ∧
      (∀ j, HasLaw (η j) (gaussianReal 0 1) (Measure.pi fun _ => gaussianReal 0 1)) ∧
      iIndepFun (Sum.elim ε η) (Measure.pi fun _ => gaussianReal 0 1) := by
  refine ⟨fun j ω => ω (Sum.inl j), fun j ω => ω (Sum.inr j),
    fun j => (measurePreserving_eval (fun _ => gaussianReal 0 1) (Sum.inl j)).hasLaw,
    fun j => (measurePreserving_eval (fun _ => gaussianReal 0 1) (Sum.inr j)).hasLaw, ?_⟩
  have h : iIndepFun (fun (i : Fin 2 ⊕ Fin 2) (ω : (Fin 2 ⊕ Fin 2) → ℝ) => ω i)
      (Measure.pi fun _ => gaussianReal 0 1) :=
    iIndepFun_pi (X := fun _ (z : ℝ) => z) fun _ => aemeasurable_id
  convert h using 1
  funext i
  cases i <;> rfl
