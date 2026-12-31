/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.PublicFinance.GrovesLedyard
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for the Groves–Ledyard mechanism

Throughout, there are three agents, and the public good costs `3` per unit.

* For the parameter `γ = 2` and the messages `0`, `1` and `5`, the payments sum to `18`.
* The agents have the endowment `2` and the utility `x + 2 * √y`, and `γ = 2`. The messages `1/3`
  are a Nash equilibrium in which each agent consumes `1` of the private good and the level of the
  public good is `1`. This allocation is Pareto optimal.
-/

namespace DomainsTest.Economics.PublicFinance.GrovesLedyard

open Domains.Economics.GrovesLedyard

example : ∑ i, payment 3 2 (![0, 1, 5] : Fin 3 → ℝ) i = 18 := by
  rw [sum_payment (by simp), Fin.sum_univ_three]
  norm_num

private noncomputable def u (_ : Fin 3) (z : ℝ × ℝ) : ℝ := z.1 + 2 * √z.2
private noncomputable def m : Fin 3 → ℝ := fun _ => 1 / 3

/-- In the example, the bundle of an agent who sends `a` when the others send `1/3`. -/
private theorem bundle_update (i : Fin 3) (a : ℝ) :
    bundle 3 2 (fun _ => 2) (Function.update m i a) i =
      (2 - (a + 2 / 3) - 2 / 3 * (a - 1 / 3) ^ 2, a + 2 / 3) := by
  have h1 : ∀ f : Fin 3 → ℝ, ∑ j ∈ Finset.univ.erase i, f j = ∑ j, f j - f i := fun f => by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    ring
  have h2 : ∑ j ∈ Finset.univ.erase i, Function.update m i a j = 2 / 3 := by
    rw [Finset.sum_congr rfl fun j hj => Function.update_of_ne (Finset.ne_of_mem_erase hj) a m, h1]
    norm_num [m]
  have h3 : ∑ j, Function.update m i a j = a + 2 / 3 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), h2, Function.update_self]
  have h4 : meanOthers (Function.update m i a) i = 1 / 3 := by
    rw [meanOthers, h2]
    norm_num
  have h5 : varianceOthers (Function.update m i a) i = 0 := by
    rw [varianceOthers, h4, Finset.sum_eq_zero, zero_div]
    intro j hj
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    norm_num [m]
  rw [bundle, payment, h3, h4, h5, Function.update_self]
  norm_num
  ring

private theorem bundle_eq (i : Fin 3) : bundle 3 2 (fun _ => 2) m i = (1, 1) := by
  have h := bundle_update i (1 / 3)
  rw [show Function.update m i (1 / 3) = m from Function.update_eq_self i m] at h
  rw [h]
  norm_num

private theorem isNash : IsNash 3 2 (fun _ => 2) u m := by
  intro i
  rw [bundle_eq]
  refine ⟨⟨zero_le_one, zero_le_one⟩, fun a _ h2 => ?_⟩
  rw [bundle_update] at h2 ⊢
  have h2 : 0 ≤ a + 2 / 3 := h2
  simp only [u, Real.sqrt_one]
  nlinarith [Real.sq_sqrt h2, sq_nonneg (√(a + 2 / 3) - 1), sq_nonneg (a - 1 / 3)]

private theorem concave (i : Fin 3) : ConcaveOn ℝ (Set.Ici 0 ×ˢ Set.Ici 0) (u i) := by
  refine ⟨(convex_Ici 0).prod (convex_Ici 0), fun z hz z' hz' a b ha hb hab => ?_⟩
  have h := Real.strictConcaveOn_sqrt.concaveOn.2 hz.2 hz'.2 ha hb hab
  simp only [u, smul_eq_mul, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd] at h ⊢
  linarith

private theorem sum_m : ∑ j, m j = 1 := by
  rw [Fin.sum_univ_three]
  norm_num [m]

example : ¬ ∃ (x : Fin 3 → ℝ) (y : ℝ), (∀ i, 0 ≤ x i) ∧ 0 ≤ y ∧ ∑ i, x i + 3 * y ≤ 6 ∧
    (∀ i, 3 ≤ x i + 2 * √y) ∧ ∃ i, 3 < x i + 2 * √y := by
  have hcont : ∀ i, Continuous (u i) := fun i =>
    (by fun_prop : Continuous fun z : ℝ × ℝ => z.1 + 2 * √z.2)
  have h := ((samuelson_and_pareto (u := u) (by simp) (fun i => (hcont i).continuousOn)
    (fun i => (concave i).quasiconcaveOn)).2 m isNash (by rw [sum_m]; exact one_pos)
    (fun i => by rw [bundle_eq]; exact one_pos) (fun i => ?_) (fun i => ?_)).2.2
  · simp only [bundle_eq, u, Real.sqrt_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      at h
    norm_num at h
    simpa using h
  · rw [bundle_eq]
    have h1 : DifferentiableAt ℝ (fun z : ℝ × ℝ => √z.2) (1, 1) :=
      (Real.hasDerivAt_sqrt one_ne_zero).differentiableAt.comp (1, 1) differentiableAt_snd
    exact differentiableAt_fst.add (h1.const_mul 2)
  · have h1 : HasDerivAt (fun x : ℝ => u i (x, ∑ j, m j)) 1 (bundle 3 2 (fun _ => 2) m i).1 :=
      (hasDerivAt_id' (bundle 3 2 (fun _ => 2) m i).1).add_const (2 * √(∑ j, m j))
    rw [h1.deriv]
    exact one_pos

end DomainsTest.Economics.PublicFinance.GrovesLedyard
