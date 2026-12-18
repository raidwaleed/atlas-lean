/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Neuroscience.PulseCoupledReturnMap
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for `mapsTo_injOn_returnMap`
-/

namespace DomainsTest.Biology.Neuroscience.PulseCoupledReturnMap

open WantedExt.Biology.Neuroscience.PulseCoupledSynchronyWanted
open WantedExt.Biology.Neuroscience.PulseCoupledReturnMapWanted

private noncomputable def testF (x : ℝ) : ℝ := (3 * x - x ^ 2) / 2
private noncomputable def testG (y : ℝ) : ℝ := (3 - Real.sqrt (9 - 8 * y)) / 2

private lemma testStateFunction : StateFunction testF testG where
  contDiffOn := by
    have h : ContDiff ℝ (⊤ : ℕ∞) testF := by
      unfold testF
      exact ((contDiff_const.mul contDiff_id).sub (contDiff_id.pow 2)).div_const 2
    exact h.contDiffOn
  map_zero := by norm_num [testF]
  map_one := by norm_num [testF]
  deriv_pos := fun x hx => by
    have hd : HasDerivAt testF ((3 - 2 * x) / 2) x := by
      unfold testF
      have h1 : HasDerivAt (fun t : ℝ => 3 * t) 3 x := by
        simpa using (hasDerivAt_id x).const_mul 3
      have h2 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x :=
        ((hasDerivAt_id x).pow 2).congr_deriv (by simp [mul_comm])
      exact (h1.sub h2).div_const 2
    rw [hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc_zero_one x hx)]
    linarith [hx.2]
  deriv2_neg := fun x hx => by
    have hd1 : ∀ t : ℝ, HasDerivAt testF ((3 - 2 * t) / 2) t := fun t => by
      unfold testF
      have h1 : HasDerivAt (fun u : ℝ => 3 * u) 3 t := by
        simpa using (hasDerivAt_id t).const_mul 3
      have h2 : HasDerivAt (fun u : ℝ => u ^ 2) (2 * t) t :=
        ((hasDerivAt_id t).pow 2).congr_deriv (by simp [mul_comm])
      exact (h1.sub h2).div_const 2
    have hdw1 : Set.EqOn (derivWithin testF (Set.Icc 0 1)) (fun t => (3 - 2 * t) / 2)
        (Set.Icc 0 1) := fun t ht =>
      (hd1 t).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc_zero_one t ht)
    have hd2 : HasDerivAt (fun t : ℝ => (3 - 2 * t) / 2) (-1) x := by
      have h1 : HasDerivAt (fun t : ℝ => 3 - 2 * t) (-2) x := by
        have h := ((hasDerivAt_id x).const_mul (2 : ℝ)).const_sub (3 : ℝ)
        exact h.congr_deriv (by ring)
      exact (h1.div_const 2).congr_deriv (by ring)
    rw [iteratedDerivWithin_succ, iteratedDerivWithin_one,
      derivWithin_congr hdw1 (hdw1 hx),
      hd2.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc_zero_one x hx)]
    norm_num
  inv_mem := fun y hy => by
    unfold testG
    have h1 : (1 : ℝ) ≤ Real.sqrt (9 - 8 * y) := by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]
      exact Real.sqrt_le_sqrt (by linarith [hy.2])
    have h2 : Real.sqrt (9 - 8 * y) ≤ 3 := by
      rw [show (3 : ℝ) = Real.sqrt (3 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by linarith [hy.1])
    exact ⟨by linarith, by linarith⟩
  f_g := fun y hy => by
    unfold testF testG
    have hsq : Real.sqrt (9 - 8 * y) ^ 2 = 9 - 8 * y := Real.sq_sqrt (by linarith [hy.2])
    nlinarith
  g_f := fun x hx => by
    unfold testF testG
    have harg : 9 - 8 * ((3 * x - x ^ 2) / 2) = (3 - 2 * x) ^ 2 := by ring
    rw [harg, Real.sqrt_sq (by linarith [hx.2])]
    ring

/-- Positive nonzero test for `N = 2, K = 2`, `part = id`, `c₀ = 0`, `s _ = 1 / 10`:
verifies `mapsTo_injOn_returnMap` and shows `![0, 1 / 2]` lies in the non-absorbing domain. -/
theorem returnMap_positive_test_n2 :
    let s : ℕ → ℝ := fun _ => 1 / 10
    Set.MapsTo (returnMap (N := 2) testF testG s 2)
      (noAbsorptionSet testF testG s id 0) (firingSection id 0) ∧
    Set.InjOn (returnMap (N := 2) testF testG s 2)
      (noAbsorptionSet testF testG s id 0) ∧
    (![(0 : ℝ), 1 / 2] : Fin 2 → ℝ) ∈ firingSection id 0 := by
  intro s
  have hmain := mapsTo_injOn_returnMap (hN := le_rfl) (hK := le_rfl)
    testF testG testStateFunction s (fun _ _ => by norm_num [s]) id Function.surjective_id 0
  refine ⟨hmain.1, hmain.2, ?_, ?_, ?_⟩
  · intro i hi
    have : i = 0 := hi
    subst this; simp
  · intro i hi
    fin_cases i
    · exact absurd rfl hi
    · norm_num
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num

/-- Negative boundary test when the non-absorption hypothesis is dropped: with `N = 2, K = 2`,
`s _ = 1 / 2`, two distinct configurations `![0, 1 / 4]` and `![0, 1 / 3]` in `firingSection id 0`
are both absorbed to `![0, 0]` on the first firing step, so `returnMap` is not injective on
`firingSection id 0`. -/
theorem returnMap_not_injOn_firingSection_with_absorption :
    let s : ℕ → ℝ := fun _ => 1 / 2
    ¬ Set.InjOn (returnMap (N := 2) testF testG s 2) (firingSection id 0) := by
  intro s hinj
  let φ₁ : Fin 2 → ℝ := ![0, 1 / 4]
  let φ₂ : Fin 2 → ℝ := ![0, 1 / 3]
  have hφ₁ : φ₁ ∈ firingSection id 0 := by
    refine ⟨fun i hi => by subst hi; simp [φ₁], fun i hi => ?_, fun i j => ?_⟩
    · fin_cases i
      · exact absurd rfl hi
      · norm_num [φ₁]
    · fin_cases i <;> fin_cases j <;> norm_num [φ₁]
  have hφ₂ : φ₂ ∈ firingSection id 0 := by
    refine ⟨fun i hi => by subst hi; simp [φ₂], fun i hi => ?_, fun i j => ?_⟩
    · fin_cases i
      · exact absurd rfl hi
      · norm_num [φ₂]
    · fin_cases i <;> fin_cases j <;> norm_num [φ₂]
  have hfire₁ : fire (N := 2) testF testG s φ₁ = fun _ => 0 := by
    have hsup : (⨆ j : Fin 2, φ₁ j) = 1 / 4 := by
      apply le_antisymm
      · refine ciSup_le fun j => ?_
        fin_cases j <;> norm_num [φ₁]
      · exact le_ciSup_of_le (Set.finite_range φ₁).bddAbove 1 (by norm_num [φ₁])
    funext i
    unfold fire
    dsimp only
    rw [hsup]
    fin_cases i
    · have hge : ∀ k, (1 : ℝ) ≤ testF (0 + (1 - 1 / 4)) + s k := fun _ => by norm_num [testF, s]
      simp only [Fin.zero_eta, φ₁, Matrix.cons_val_zero]
      split_ifs with h
      · rfl
      · exfalso; exact h (Or.inr (hge 0))
    · simp [φ₁]
  have hfire₂ : fire (N := 2) testF testG s φ₂ = fun _ => 0 := by
    have hsup : (⨆ j : Fin 2, φ₂ j) = 1 / 3 := by
      apply le_antisymm
      · refine ciSup_le fun j => ?_
        fin_cases j <;> norm_num [φ₂]
      · exact le_ciSup_of_le (Set.finite_range φ₂).bddAbove 1 (by norm_num [φ₂])
    funext i
    unfold fire
    dsimp only
    rw [hsup]
    fin_cases i
    · have hge : ∀ k, (1 : ℝ) ≤ testF (0 + (1 - 1 / 3)) + s k := fun _ => by norm_num [testF, s]
      simp only [Fin.zero_eta, φ₂, Matrix.cons_val_zero]
      split_ifs with h
      · rfl
      · exfalso; exact h (Or.inr (hge 0))
    · simp [φ₂]
  have hret : returnMap (N := 2) testF testG s 2 φ₁ = returnMap (N := 2) testF testG s 2 φ₂ := by
    unfold returnMap
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq,
      hfire₁, hfire₂]
  have hEq := hinj hφ₁ hφ₂ hret
  have h1 := congrFun hEq 1
  norm_num [φ₁, φ₂] at h1

end DomainsTest.Biology.Neuroscience.PulseCoupledReturnMap
