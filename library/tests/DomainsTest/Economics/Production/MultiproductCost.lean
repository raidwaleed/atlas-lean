/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.Production.MultiproductCost
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open Domains.Economics.MultiproductCost Set

namespace DomainsTest.Economics.MultiproductCost

noncomputable section

private def fixedLinear : Model (Fin 2) where
  fixed := 1
  fixed_nonneg := zero_le_one
  variableCost x := x 0 + x 1
  zero := by simp
  nonneg x hx _ := add_nonneg zero_le_one (add_nonneg (hx 0) (hx 1))

private theorem fixedLinear_subadditive {y : Fin 2 → ℝ} (hy : 0 ≤ y) (hp : 0 < y 0 + y 1) :
    fixedLinear.SubadditiveAt y := by
  let w : Fin 2 → ℝ := fun _ => 1
  have hw (x : Fin 2 → ℝ) : w ⬝ᵥ x = x 0 + x 1 := by simp [w, dotProduct, Fin.sum_univ_two]
  have hne : y ≠ 0 := by rintro rfl; simp at hp
  have hz {z} (h : z ∈ plane w (w ⬝ᵥ y)) : z ≠ 0 := by
    have he := h.2
    rw [hw, hw] at he
    rintro rfl
    simp at he
    exact hp.ne he
  apply fixedLinear.baumol_subadditivity hy hne (w := w) (fun i => zero_lt_one)
  · have hl : IsLinearMap ℝ (fun x => w ⬝ᵥ x) :=
      ⟨dotProduct_add w, fun c x => dotProduct_smul c w x⟩
    have hc : Convex ℝ (plane w (w ⬝ᵥ y)) :=
      (convex_Ici _).inter (convex_hyperplane hl _)
    apply (convexOn_const (1 + (w ⬝ᵥ y)) hc).congr
    intro z h
    rw [← h.2, hw]
    simp [Model.cost, fixedLinear, hz h]
  · intro z h t ht _
    have ht0 := ht.1
    have ht1 := ht.2
    rw [Model.ray, lt_div_iff₀ ht0]
    simp only [Model.cost, ite_eq_right (hz h), ite_eq_right (smul_ne_zero ht0.ne' (hz h)),
      fixedLinear, Pi.smul_apply, smul_eq_mul]
    linarith

/-- A single fixed charge gives strict savings from combining two active product lines. -/
example : fixedLinear.Scope ![1, 1] {0} := by
  have hs := fixedLinear_subadditive (y := ![1, 1]) (by intro i; fin_cases i <;> norm_num)
    (by norm_num)
  rw [hs.scope_iff]
  constructor
  · intro h; simpa using congrFun h 0
  · intro h; simpa using congrFun h 1

/-- A nontrivial partition need not save money when one of its two outputs is zero. -/
example : ¬ fixedLinear.Scope ![1, 0] {0} := by
  have hs := fixedLinear_subadditive (y := ![1, 0]) (by intro i; fin_cases i <;> norm_num)
    (by norm_num)
  intro h
  apply ((hs.scope_iff _).mp h).2
  funext i
  fin_cases i <;> simp

private theorem fixedLinear_deriv (x : Fin 2 → ℝ) :
    HasFDerivAt fixedLinear.variableCost
      ((ContinuousLinearMap.proj (0 : Fin 2) : (Fin 2 → ℝ) →L[ℝ] ℝ) +
        ContinuousLinearMap.proj (1 : Fin 2)) x :=
  (hasFDerivAt_apply (𝕜 := ℝ) 0 x).add (hasFDerivAt_apply 1 x)

/-- The variable cost has zero mixed partials throughout the box, including the origin. -/
example : fixedLinear.Complementary ![1, 1] := by
  have he := funext fun x => (fixedLinear_deriv x).fderiv
  refine ⟨by intro i; fin_cases i <;> norm_num, fun x _ => ?_⟩
  refine ⟨(fixedLinear_deriv x).differentiableAt, ?_⟩
  rw [he]
  exact ⟨differentiableAt_const _, fun _ _ _ => by simp⟩

/-- At one unit of each good, total cost is three and marginal payments sum to two. -/
example : fixedLinear.ScaleAt ![1, 1] (3 / 2) := by
  have hd := fixedLinear_deriv ![1, 1]
  have hne : (![1, 1] : Fin 2 → ℝ) ≠ 0 := fun h => by simpa using congrFun h 0
  refine ⟨by intro i; fin_cases i <;> norm_num, hne, hd.differentiableAt, ?_, ?_⟩ <;>
    simp only [dotProduct, Fin.sum_univ_two, Model.marginalCost, hd.fderiv] <;>
    norm_num [Model.cost, fixedLinear, Pi.single_apply, hne]

private def flatCost : Model Unit where
  fixed := 1
  fixed_nonneg := zero_le_one
  variableCost _ := 0
  zero := rfl
  nonneg _ _ _ := by norm_num

/-- Even with a positive operating charge, zero marginal payment precludes a scale degree. -/
example (s : ℝ) : ¬ flatCost.ScaleAt (fun _ => 1) s := by
  rintro ⟨_, _, _, h, _⟩
  have hd := hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) (fun _ : Unit => (1 : ℝ))
  simp [Model.marginalCost, flatCost, hd.fderiv, dotProduct] at h

end

end DomainsTest.Economics.MultiproductCost
