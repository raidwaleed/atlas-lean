/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.ProperClauseSatisfiabilityProbabilityComplete
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

namespace MathlibExt.Combinatorics.ProperClauseSatisfiabilityProbabilityCompleteTest

open scoped BigOperators
open Cslib.Combinatorics.RandomKSat
open MathlibExt.Combinatorics.ProperClauseSatisfiabilityProbabilityWanted

/-- Positive nonzero test: for `n = 1, k = 1, m = 1`, the universal event `fun _ => True`
has counting probability `1` via `formulaProbability_eq_support_sign_product`. -/
theorem test_support_sign_product_true_1_1_1 :
    formulaProbability 1 1 1 (fun _ => True) = 1 := by
  rw [formulaProbability_eq_support_sign_product 1 1 1 (by norm_num)]
  have hinner :
      ∀ F : Fin 1 → (Σ s : {s : Finset (Fin 1) // s.card = 1}, ↥s.val → Bool),
        (∏ j : Fin 1, ((1 / ((1 : ℕ).choose 1 : ℝ)) * ∏ _i : (F j).1.val, (1 / 2 : ℝ))) =
          (1 / 2 : ℝ) := by
    intro F
    have h1 : ∀ j : Fin 1, (∏ _i : (F j).1.val, (1 / 2 : ℝ)) = 1 / 2 := fun j => by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe, (F j).1.property, pow_one]
    simp only [h1, Nat.choose_self, Nat.cast_one, div_one, one_mul, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, pow_one]
  simp only [ite_true, hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcard :
      Fintype.card (Fin 1 → (Σ s : {s : Finset (Fin 1) // s.card = 1}, ↥s.val → Bool)) = 2 := by
    rw [Fintype.card_fun, Fintype.card_fin, pow_one, Fintype.card_sigma]
    have hfun : ∀ s : {s : Finset (Fin 1) // s.card = 1},
        Fintype.card (↥s.val → Bool) = 2 := fun s => by
      rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, s.property, pow_one]
    have h1 : Fintype.card {s : Finset (Fin 1) // s.card = 1} = 1 := by
      have : Fintype.card {s : Finset (Fin 1) // s.card = 1} =
          ((Finset.univ : Finset (Fin 1)).powersetCard 1).card := by
        rw [Fintype.card_subtype]
        congr 1
      rw [this, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      norm_num
    simp only [hfun, Finset.sum_const, Finset.card_univ, h1, smul_eq_mul, one_mul]
  rw [hcard]
  norm_num

/-- Positive nonzero test: for `n = 1, k = 1, m = 2`, the `Satisfiable` event has probability
`1 / 2` (2 of the 4 formulas are satisfiable). -/
theorem test_support_sign_product_sat_1_1_2 :
    formulaProbability 1 1 2 Satisfiable = 1 / 2 := by
  classical
  have h := formulaProbability_eq_support_sign_product 1 1 2 (by norm_num) Satisfiable
  rw [h]
  let S := Σ s : {s : Finset (Fin 1) // s.card = 1}, ↥s.val → Bool
  let eB : Bool ≃ S :=
    { toFun := fun b => ⟨⟨{0}, by simp⟩, fun _ => b⟩
      invFun := fun x => x.2 ⟨0, by
        have h1 : x.1.val = {0} := by
          have hsub : x.1.val ⊆ {0} := fun i _ => by fin_cases i; simp
          exact Finset.eq_of_subset_of_card_le hsub (by rw [x.1.property]; simp)
        rw [h1]; simp⟩
      left_inv := fun b => rfl
      right_inv := fun ⟨⟨s, hs⟩, q⟩ => by
        have h1 : s = {0} := by
          have hsub : s ⊆ {0} := fun i _ => by fin_cases i; simp
          exact Finset.eq_of_subset_of_card_le hsub (by rw [hs]; simp)
        subst h1
        refine Sigma.ext rfl (heq_of_eq (funext fun ⟨i, hi⟩ => ?_))
        have : i = 0 := Finset.mem_singleton.mp hi
        subst this; rfl }
  let eF : (Fin 2 → Bool) ≃ (Fin 2 → S) := Equiv.piCongrRight fun _ => eB
  rw [← Equiv.sum_comp eF]
  have hterm : ∀ f : Fin 2 → Bool,
      (∏ j : Fin 2, ((1 / ((1 : ℕ).choose 1 : ℝ)) * ∏ _i : (eF f j).1.val, (1 / 2 : ℝ))) =
        (1 / 4 : ℝ) := by
    intro f
    have h1 : ∀ j : Fin 2, (∏ _i : (eF f j).1.val, (1 / 2 : ℝ)) = (1 / 2 : ℝ) := fun j => by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe, (eF f j).1.property, pow_one]
    simp only [h1, Nat.choose_self, Nat.cast_one, div_one, one_mul, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
    norm_num
  have hsat : ∀ f : Fin 2 → Bool,
      Satisfiable (fun j => (clauseEquiv 1 1).symm (eF f j)) ↔ f 0 = f 1 := by
    intro f
    constructor
    · rintro ⟨a, ha⟩
      have h0 := (clauseSat_iff_exists_sign a _).mp (ha 0)
      have h1 := (clauseSat_iff_exists_sign a _).mp (ha 1)
      obtain ⟨⟨i0, hi0⟩, h0'⟩ := h0
      obtain ⟨⟨i1, hi1⟩, h1'⟩ := h1
      have hi0' : i0 = 0 := Finset.mem_singleton.mp hi0
      have hi1' : i1 = 0 := Finset.mem_singleton.mp hi1
      subst hi0'; subst hi1'
      exact h0'.symm.trans h1'
    · intro heq
      refine ⟨fun _ => f 0, fun j => (clauseSat_iff_exists_sign _ _).mpr ?_⟩
      refine ⟨⟨0, by simp [eF, eB]⟩, ?_⟩
      fin_cases j
      · rfl
      · exact heq
  simp only [hterm, hsat, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
    nsmul_eq_mul]
  have h2 : (Finset.univ.filter fun f : Fin 2 → Bool => f 0 = f 1).card = 2 := by decide
  rw [h2]
  norm_num

/-- Genuine negative boundary test: when `k > n` (`n = 1, k = 2, m = 1`, dropping `k ≤ n`),
`Formula 1 2 1` is empty so the universal event `fun _ => True` has probability `0 ≠ 1`. -/
theorem test_negative_boundary_k_gt_n :
    formulaProbability 1 2 1 (fun _ => True) ≠ 1 := by
  unfold formulaProbability
  have hempty : IsEmpty (Formula 1 2 1) := by
    refine ⟨fun F => ?_⟩
    have hcard := (F 0).property
    have hle : (Finset.univ.filter fun i : Fin 1 => ((F 0).val i).isSome).card ≤ 1 :=
      (Finset.card_filter_le _ _).trans (by simp)
    omega
  rw [Fintype.card_eq_zero]
  norm_num

end MathlibExt.Combinatorics.ProperClauseSatisfiabilityProbabilityCompleteTest
