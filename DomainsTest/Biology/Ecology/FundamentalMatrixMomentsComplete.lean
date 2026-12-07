/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Ecology.FundamentalMatrixMomentsComplete
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Tactic

open WantedExt.Biology.Ecology.FundamentalMatrixMomentsWanted

namespace DomainsTest.Biology.Ecology.FundamentalMatrixMomentsComplete

private noncomputable def Uhalf : Matrix Unit Unit ℝ := Matrix.of fun _ _ => (1 / 2 : ℝ)

private lemma Uhalf_nonneg : ∀ i j : Unit, 0 ≤ Uhalf i j := fun _ _ => by
  simp [Uhalf]

private lemma Uhalf_sub : ∀ j : Unit, ∑ i : Unit, Uhalf i j ≤ 1 := fun _ => by
  simp [Uhalf]; norm_num

private lemma Uhalf_spectralRadius_lt_one :
    spectralRadius ℂ (Uhalf.map (algebraMap ℝ ℂ)) < 1 := by
  have hmap : Uhalf.map (algebraMap ℝ ℂ) = ((1 / 2 : ℝ) • (1 : Matrix Unit Unit ℝ)).map
      (algebraMap ℝ ℂ) := by
    ext i j; cases i; cases j; simp [Uhalf]
  rw [hmap, spectralRadius]
  have hspec : spectrum ℂ (((1 / 2 : ℝ) • (1 : Matrix Unit Unit ℝ)).map (algebraMap ℝ ℂ)) =
      {((1 / 2 : ℝ) : ℂ)} := Matrix.spectrum_smul_one (1 / 2 : ℝ)
  have hle : (⨆ x ∈ quasispectrum ℂ (((1 / 2 : ℝ) • (1 : Matrix Unit Unit ℝ)).map
      (algebraMap ℝ ℂ)), (‖x‖₊ : ENNReal)) ≤ (1 / 2 : NNReal) := by
    refine iSup₂_le fun x hx => ?_
    rw [quasispectrum_eq_spectrum_union_zero, Set.mem_union, hspec, Set.mem_singleton_iff,
      Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · norm_num
    · simp
  exact lt_of_le_of_lt hle (by norm_num)

private lemma fundamentalMatrix_Uhalf :
    fundamentalMatrix Uhalf () () = 2 := by
  have h1 : (1 - Uhalf) = ((1 / 2 : ℝ) • (1 : Matrix Unit Unit ℝ)) := by
    ext i j; cases i; cases j; simp [Uhalf]; norm_num
  have hmul : (1 - Uhalf) * ((2 : ℝ) • (1 : Matrix Unit Unit ℝ)) = 1 := by
    rw [h1, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]; norm_num
  have hdet : IsUnit (1 - Uhalf).det := by
    rw [h1]; simp
  have hinv : fundamentalMatrix Uhalf = (2 : ℝ) • (1 : Matrix Unit Unit ℝ) := by
    rw [fundamentalMatrix]
    have := congrArg (fun M => (1 - Uhalf)⁻¹ * M) hmul
    rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul, Matrix.mul_one] at this
    exact this.symm
  rw [hinv]; simp

/-! ### Positive tests for all 4 public theorems on `Uhalf = !![1/2]` -/

example :
    (∑' l : List Unit, pathWeight Uhalf () l * (occCount () l () : ℝ)) = 2 := by
  rw [fundamentalMatrix_occupancy_mean Uhalf Uhalf_nonneg Uhalf_sub Uhalf_spectralRadius_lt_one,
    fundamentalMatrix_Uhalf]

example :
    (∑' l : List Unit, pathWeight Uhalf () l * (occCount () l () : ℝ) ^ 2) -
      (∑' l : List Unit, pathWeight Uhalf () l * (occCount () l () : ℝ)) ^ 2 = 2 := by
  rw [occVarMatrix_occupancy_variance Uhalf Uhalf_nonneg Uhalf_sub Uhalf_spectralRadius_lt_one,
    occVarMatrix]
  simp [Matrix.mul_apply, fundamentalMatrix_Uhalf]
  norm_num

example :
    (∑' l : List Unit, pathWeight Uhalf () l * (longevity l : ℝ)) = 2 := by
  rw [longMean_longevity_mean Uhalf Uhalf_nonneg Uhalf_sub Uhalf_spectralRadius_lt_one,
    longMean, Matrix.vecMul, dotProduct]
  simp [fundamentalMatrix_Uhalf]

example :
    (∑' l : List Unit, pathWeight Uhalf () l * (longevity l : ℝ) ^ 2) -
      (∑' l : List Unit, pathWeight Uhalf () l * (longevity l : ℝ)) ^ 2 = 2 := by
  rw [longVar_longevity_variance Uhalf Uhalf_nonneg Uhalf_sub Uhalf_spectralRadius_lt_one,
    longVar, longMean]
  simp [Matrix.vecMul, dotProduct, Matrix.mul_apply, fundamentalMatrix_Uhalf]
  norm_num

/-! ### Negative boundary test: `hρ < 1` fails while `hU0` and `hUsub` hold -/

private noncomputable def Usingular : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j => if i = 0 ∧ j = 0 then 1 else if i = 1 ∧ j = 1 then (1 / 2 : ℝ) else 0

example :
    (∀ i j, 0 ≤ Usingular i j) ∧ (∀ j, ∑ i, Usingular i j ≤ 1) ∧
    (∑' l : List (Fin 2), pathWeight Usingular 1 l * (occCount 1 l 1 : ℝ)) ≠
      fundamentalMatrix Usingular 1 1 := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j; fin_cases i <;> fin_cases j <;> simp [Usingular]
  · intro j; fin_cases j <;> simp [Usingular]; norm_num
  · have hdet0 : (1 - Usingular).det = 0 := by
      simp [Matrix.det_fin_two, Usingular]
    have hfun0 : fundamentalMatrix Usingular 1 1 = 0 := by
      rw [fundamentalMatrix, Matrix.inv_def, Ring.inverse_non_unit _ (by simp [hdet0])]
      simp
    rw [hfun0]
    -- Show the tsum over `List (Fin 2)` equals the tsum over `List Unit` for `Uhalf` (which is 2).
    let emb : List Unit → List (Fin 2) := List.map fun _ => (1 : Fin 2)
    have hemb_inj : Function.Injective emb :=
      List.map_injective_iff.mpr fun a b _ => Subsingleton.elim a b
    have hpw_eq : ∀ l : List Unit, pathWeight Usingular 1 (emb l) = pathWeight Uhalf () l := by
      intro l
      induction l with
      | nil => simp [emb, pathWeight, Usingular, Uhalf]
      | cons x l ih =>
        cases x
        simp only [emb, List.map_cons, pathWeight, ih]
        simp [Usingular, Uhalf]
    have hocc_eq : ∀ l : List Unit, occCount 1 (emb l) 1 = occCount () l () := by
      intro l
      induction l with
      | nil => simp [emb, occCount]
      | cons x l ih =>
        cases x
        simp only [emb, List.map_cons, occCount, List.count_cons, beq_self_eq_true] at ih ⊢
        omega
    have hpw_zero : ∀ l : List (Fin 2), l ∉ Set.range emb → pathWeight Usingular 1 l = 0 := by
      intro l hl
      induction l with
      | nil => exact absurd ⟨[], rfl⟩ hl
      | cons x l ih =>
        by_cases hx : x = 1
        · subst hx
          have hl' : l ∉ Set.range emb := fun ⟨u, hu⟩ => hl ⟨() :: u, by simp [emb, hu]⟩
          simp [pathWeight, ih hl']
        · have hx0 : x = 0 := by fin_cases x <;> simp_all
          subst hx0
          simp [pathWeight, Usingular]
    have htsum_eq : (∑' l : List (Fin 2), pathWeight Usingular 1 l * (occCount 1 l 1 : ℝ)) =
        ∑' l : List Unit, pathWeight Uhalf () l * (occCount () l () : ℝ) := by
      refine tsum_eq_tsum_of_ne_zero_bij (fun x => emb x.1)
        (fun a b h => Subtype.ext (hemb_inj h))
        (fun l hl => ?_)
        (fun x => by rw [hpw_eq x.1, hocc_eq x.1])
      by_contra hnot
      exact hl (by
        dsimp only
        rw [hpw_zero l (fun ⟨u, hu⟩ => hnot ⟨⟨u, by
          simp only [Function.mem_support, ne_eq] at hl ⊢
          rwa [← hpw_eq u, ← hocc_eq u, hu]⟩, hu⟩), zero_mul])
    rw [htsum_eq,
      fundamentalMatrix_occupancy_mean Uhalf Uhalf_nonneg Uhalf_sub Uhalf_spectralRadius_lt_one,
      fundamentalMatrix_Uhalf]
    norm_num

end DomainsTest.Biology.Ecology.FundamentalMatrixMomentsComplete
