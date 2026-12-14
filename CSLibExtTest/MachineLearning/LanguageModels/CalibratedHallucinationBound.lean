/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.LanguageModels.CalibratedHallucinationBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace Cslib.MachineLearning.CalibratedHallucination.Test

open Cslib.InformationRetrieval.PageRank (IsProbVec)

private noncomputable def twoWorldW : Fin 2 → ℝ := fun _ => 1 / 2

private def twoWorldD : Fin 2 → Fin 3 → ℝ :=
  fun i x => if i = 0 then (if x = 1 then 1 else 0) else (if x = 2 then 1 else 0)

private lemma twoWorldW_isProb : IsProbVec twoWorldW := by
  refine ⟨fun _ => by norm_num [twoWorldW], ?_⟩
  simp [twoWorldW]

private lemma twoWorldD_isProb (i : Fin 2) : IsProbVec (twoWorldD i) := by
  fin_cases i
  · refine ⟨fun x => by fin_cases x <;> norm_num [twoWorldD], ?_⟩
    simp [twoWorldD]
  · refine ⟨fun x => by fin_cases x <;> norm_num [twoWorldD], ?_⟩
    simp [twoWorldD]

private lemma pushforward_id {α : Type*} [Fintype α] [DecidableEq α] (D : α → ℝ) :
    pushforward id D = D := by
  funext y
  unfold pushforward
  simp [Finset.filter_eq']

private lemma twoWorld_sparse :
    IsSparse id (0 : Fin 3) twoWorldW twoWorldD (-Real.log 2) := by
  intro i _
  rw [neg_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  fin_cases i
  · have hF : facts id (0 : Fin 3) (twoWorldD 0) = {0, 1} := by
      ext y
      simp only [facts, pushforward_id, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and, Finset.mem_singleton, Finset.mem_insert]
      fin_cases y <;> norm_num [twoWorldD]
    have hH : hallucinations id (0 : Fin 3) (twoWorldD 0) = {2} := by
      ext y
      simp only [hallucinations, hF, Finset.mem_sdiff, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton]
      fin_cases y <;> decide
    change ((facts id (0 : Fin 3) (twoWorldD 0)).card : ℝ) ≤
      2 * ((hallucinations id (0 : Fin 3) (twoWorldD 0)).card : ℝ)
    rw [hF, hH]
    norm_num
  · have hF : facts id (0 : Fin 3) (twoWorldD 1) = {0, 2} := by
      ext y
      simp only [facts, pushforward_id, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and, Finset.mem_singleton, Finset.mem_insert]
      fin_cases y <;> norm_num [twoWorldD]
    have hH : hallucinations id (0 : Fin 3) (twoWorldD 1) = {1} := by
      ext y
      simp only [hallucinations, hF, Finset.mem_sdiff, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton]
      fin_cases y <;> decide
    change ((facts id (0 : Fin 3) (twoWorldD 1)).card : ℝ) ≤
      2 * ((hallucinations id (0 : Fin 3) (twoWorldD 1)).card : ℝ)
    rw [hF, hH]
    norm_num

private lemma twoWorld_regular :
    IsRegular id (0 : Fin 3) twoWorldW twoWorldD 1 := by
  have hunique : ∀ (x : Fin 1 → Fin 3),
      0 < ∑ i, twoWorldW i * trainProb (twoWorldD i) x →
      ∀ y ∉ observed id (0 : Fin 3) x, ∀ y' ∉ observed id (0 : Fin 3) x, y = y' := by
    intro x hx y hy y' hy'
    have hx0 : x 0 ≠ 0 := by
      intro h0
      have hsum0 : ∑ i, twoWorldW i * trainProb (twoWorldD i) x = 0 := by
        simp [twoWorldD, trainProb, h0]
      linarith
    simp only [observed, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
      Function.comp_apply, id_eq, Finset.mem_singleton, not_or, not_exists] at hy hy'
    have hy0 : y ≠ 0 := hy.2
    have hy'0 : y' ≠ 0 := hy'.2
    have hyx : y ≠ x 0 := fun h => hy.1 0 h.symm
    have hy'x : y' ≠ x 0 := fun h => hy'.1 0 h.symm
    have hx0' := x 0
    revert hx0 hyx hy'x
    fin_cases y <;> fin_cases y' <;> intro hx0 hyx hy'x <;> omega
  refine ⟨?_, ?_⟩
  · intro x hx y hy y' hy'
    rw [hunique x hx y hy y' hy']
  · intro x hx y hy y' hy'
    rw [hunique x hx y hy y' hy']

/-- Positive nonzero test for `hallucination_rate_lower_bound` on two symmetric worlds over
`Fin 3` (`bot = 0`, `w = (1/2, 1/2)`, `D 0 = δ₁`, `D 1 = δ₂`, `δ = 1/2`, `s = -log 2`,
`b = 1`, `n = 1`), yielding a strictly positive probability lower bound `1 / 2`. -/
example :
    (1 / 2 : ℝ) ≤ ∑ i, twoWorldW i * ∑ x : Fin 1 → Fin 3, trainProb (twoWorldD i) x *
      (if monofactRate id (0 : Fin 3) x -
        mis 1 (pushforward id (fun y => if y = x 0 then 1 else 0))
          (pushforward id (twoWorldD i)) -
        3 * Real.exp (-(-Real.log 2)) / (1 / 2) -
        Real.sqrt (6 * Real.log (6 / (1 / 2)) / (1 : ℝ)) ≤
        ∑ y ∈ hallucinations id (0 : Fin 3) (twoWorldD i),
          pushforward id (fun y => if y = x 0 then 1 else 0) y
      then (1 : ℝ) else 0) := by
  have hA : ∀ x : Fin 1 → Fin 3, IsProbVec (fun y => if y = x 0 then (1 : ℝ) else 0) := by
    intro x
    refine ⟨fun y => by dsimp only; split_ifs <;> norm_num, ?_⟩
    simp
  have h := hallucination_rate_lower_bound id Function.surjective_id (0 : Fin 3)
    twoWorldW twoWorldD (1 / 2) (-Real.log 2) 1 1
    (fun x y => if y = x 0 then 1 else 0)
    twoWorldW_isProb twoWorldD_isProb hA
    (by norm_num) (by norm_num) le_rfl le_rfl twoWorld_sparse twoWorld_regular
  norm_num at h ⊢
  exact h

/-- Genuine negative boundary test: dropping only `hδ0 : 0 < δ` (setting `δ = -1`, while
`δ ≤ 1`, `1 ≤ b`, `1 ≤ n`, `Function.Surjective id`, `IsProbVec`, `IsSparse`, and `IsRegular`
all hold), the stated lower bound `1 - δ = 2 ≤ RHS` genuinely fails because the RHS is a
probability and hence at most `1`. -/
example :
    ¬ (1 - (-1 : ℝ) ≤ ∑ i, twoWorldW i * ∑ x : Fin 1 → Fin 3, trainProb (twoWorldD i) x *
      (if monofactRate id (0 : Fin 3) x -
        mis 1 (pushforward id (fun y => if y = x 0 then 1 else 0))
          (pushforward id (twoWorldD i)) -
        3 * Real.exp (-(-Real.log 2)) / (-1) -
        Real.sqrt (6 * Real.log (6 / (-1)) / (1 : ℝ)) ≤
        ∑ y ∈ hallucinations id (0 : Fin 3) (twoWorldD i),
          pushforward id (fun y => if y = x 0 then 1 else 0) y
      then (1 : ℝ) else 0)) := by
  intro h
  have hrhs : ∑ i, twoWorldW i * ∑ x : Fin 1 → Fin 3, trainProb (twoWorldD i) x *
      (if monofactRate id (0 : Fin 3) x -
        mis 1 (pushforward id (fun y => if y = x 0 then 1 else 0))
          (pushforward id (twoWorldD i)) -
        3 * Real.exp (-(-Real.log 2)) / (-1) -
        Real.sqrt (6 * Real.log (6 / (-1)) / (1 : ℝ)) ≤
        ∑ y ∈ hallucinations id (0 : Fin 3) (twoWorldD i),
          pushforward id (fun y => if y = x 0 then 1 else 0) y
      then (1 : ℝ) else 0) ≤ 1 := by
    calc
      _ ≤ ∑ i, twoWorldW i * ∑ x : Fin 1 → Fin 3, trainProb (twoWorldD i) x * 1 := by
          refine Finset.sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_left ?_ (twoWorldW_isProb.1 i)
          refine Finset.sum_le_sum fun x _ =>
            mul_le_mul_of_nonneg_left (by split_ifs <;> norm_num)
              (Finset.prod_nonneg fun k _ => (twoWorldD_isProb i).1 (x k))
      _ = ∑ i, twoWorldW i * 1 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          congr 1
          simp_rw [mul_one, trainProb]
          rw [← Fintype.prod_sum (fun (_ : Fin 1) (a : Fin 3) => twoWorldD i a)]
          simp [(twoWorldD_isProb i).2]
      _ = 1 := by simp [twoWorldW_isProb.2]
  linarith

end Cslib.MachineLearning.CalibratedHallucination.Test
