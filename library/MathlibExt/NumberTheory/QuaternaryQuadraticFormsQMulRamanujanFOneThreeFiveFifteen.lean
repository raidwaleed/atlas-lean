/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Set.Card
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import MathlibExt.Analysis.SpecialFunctions.QPochhammer
public import MathlibExt.NumberTheory.ModularForms.JacobiTheta.Ramanujan
public import MathlibExt.NumberTheory.ModularForms.JacobiTheta.PhiSqMulPhiSqTenEisenstein
public import MathlibExt.NumberTheory.QuaternaryQuadraticFormsPhiSqTwoMulPhiSqFiveEisenstein

import Mathlib.NumberTheory.ModularForms.Discriminant
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.LinearAlgebra.Matrix.FixedDetMatrices
import MathlibExt.NumberTheory.ModularForms.OldForms
import MathlibExt.GroupTheory.CyclicSubgroupsZModSquare
import MathlibExt.NumberTheory.ModularForms.SturmBoundGamma0
import MathlibExt.NumberTheory.ModularForms.QParamProduct
import MathlibExt.NumberTheory.ModularForms.JacobiTheta.RamanujanPsiFChi
import Mathlib.Combinatorics.Enumerative.Pentagonal.EulerFunction
import all Mathlib.Combinatorics.Enumerative.Pentagonal.Basic
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# A product identity for Ramanujan's function

We prove `MetaMathlibExt.q_mul_ramanujanF_one_three_five_fifteen`.
Clearing denominators gives a cubic in three eta products. Multiplying its
four sign variants gives a form of weight 24 on Γ₀(60). We check the cubic
through the Sturm bound and distinguish the factors by their leading terms.
-/

open scoped MatrixGroups ModularForm Real UpperHalfPlane BigOperators Manifold
open Complex Matrix.SpecialLinearGroup ModularGroup ModularForm
open UpperHalfPlane hiding I

namespace MetaMathlibExt

@[expose] public section

/-- `f_k = (x;x)_∞` at `x = q^k`. -/
local notation "𝔣" x:max => QPochhammer.qPochhammerInfRaw x x

local notation "𝕢" => Function.Periodic.qParam 1

section Helpers

-- Adapt the eta-square and coefficient arguments of the level-40 theta product
-- to the twelve divisors of 60, grouped by their 2-adic valuations.
-- The two components of the eta-squared multiplier are determined by
-- the reductions of the matrix modulo 3 and modulo 4.
private def phase3 (a b c d : ZMod 3) : ZMod 3 :=
  if a = 0 then c * (d + a) else a * (b - c)

private def phase4 (a b c d : ZMod 4) : ZMod 4 :=
  if a = 1 ∨ a = -1 then a * (b - c) + (a - 1) else c * (d + a + 1)

private lemma phase3_mulT : ∀ a b c d : ZMod 3, a * d - b * c = 1 →
    phase3 a (a + b) c (c + d) = phase3 a b c d + 1 := by decide

private lemma phase3_mulS : ∀ a b c d : ZMod 3, a * d - b * c = 1 →
    phase3 b (-a) d (-c) = phase3 a b c d := by decide

private lemma phase4_mulT : ∀ a b c d : ZMod 4, a * d - b * c = 1 →
    phase4 a (a + b) c (c + d) = phase4 a b c d + 1 := by decide

private lemma phase4_mulS : ∀ a b c d : ZMod 4, a * d - b * c = 1 →
    phase4 b (-a) d (-c) = phase4 a b c d + 1 := by decide

private def phase (γ : SL(2, ℤ)) : ZMod 3 × ZMod 4 :=
  (phase3 (γ 0 0) (γ 0 1) (γ 1 0) (γ 1 1), phase4 (γ 0 0) (γ 0 1) (γ 1 0) (γ 1 1))

private lemma phase_one : phase 1 = 0 := by
  norm_num [phase, phase3, phase4]

private lemma phase_T (γ : SL(2, ℤ)) : phase (γ * T) = phase γ + (1, 1) := by
  have hd : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
    rw [← Matrix.det_fin_two]; exact γ.2
  have h3 := congrArg (fun x : ℤ => (x : ZMod 3)) hd
  have h4 := congrArg (fun x : ℤ => (x : ZMod 4)) hd
  push_cast at h3 h4
  exact Prod.ext
    (by simpa [phase, T, Matrix.mul_apply, Fin.sum_univ_two] using phase3_mulT _ _ _ _ h3)
    (by simpa [phase, T, Matrix.mul_apply, Fin.sum_univ_two] using phase4_mulT _ _ _ _ h4)

private lemma phase_S (γ : SL(2, ℤ)) : phase (γ * S) = phase γ + (0, 1) := by
  have hd : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
    rw [← Matrix.det_fin_two]; exact γ.2
  have h3 := congrArg (fun x : ℤ => (x : ZMod 3)) hd
  have h4 := congrArg (fun x : ℤ => (x : ZMod 4)) hd
  push_cast at h3 h4
  exact Prod.ext
    (by simpa [phase, S, Matrix.mul_apply, Fin.sum_univ_two] using phase3_mulS _ _ _ _ h3)
    (by simpa [phase, S, Matrix.mul_apply, Fin.sum_univ_two] using phase4_mulS _ _ _ _ h4)

private lemma phase_mul (γ δ : SL(2, ℤ)) : phase (γ * δ) = phase γ + phase δ := by
  have hδ : δ ∈ Subgroup.closure {S, T} := by simp [SpecialLinearGroup.SL2Z_generators]
  induction hδ using Subgroup.closure_induction_right with
  | one => simp [phase_one]
  | mul_right a _ b hbmem hb =>
    rcases (by simpa using hbmem : b = S ∨ b = T) with rfl | rfl
    · rw [← mul_assoc, phase_S, phase_S, hb, add_assoc]
    · rw [← mul_assoc, phase_T, phase_T, hb, add_assoc]
  | mul_inv_cancel a _ b hbmem hb =>
    rcases (by simpa using hbmem : b = S ∨ b = T) with rfl | rfl
    · apply add_right_cancel (b := (0, 1))
      rw [← phase_S, mul_assoc, inv_mul_cancel_right,
        add_assoc, ← phase_S, inv_mul_cancel_right]
      exact hb
    · apply add_right_cancel (b := (1, 1))
      rw [← phase_T, mul_assoc, inv_mul_cancel_right,
        add_assoc, ← phase_T, inv_mul_cancel_right]
      exact hb

private noncomputable def multiplier (x : ZMod 3 × ZMod 4) : ℂ :=
  ZMod.stdAddChar x.1 * ZMod.stdAddChar (-x.2)

private lemma multiplier_zero : multiplier 0 = 1 := by simp [multiplier]

private lemma multiplier_add (x y : ZMod 3 × ZMod 4) :
    multiplier (x + y) = multiplier x * multiplier y := by
  simp only [multiplier, Prod.fst_add, Prod.snd_add, neg_add,
    AddChar.map_add_eq_mul]
  ring

private lemma multiplier_T : multiplier (1, 1) = exp (π * I / 6) := by
  simp only [multiplier]
  rw [show (1 : ZMod 3) = ((1 : ℤ) : ZMod 3) by rfl,
      show -(1 : ZMod 4) = ((-1 : ℤ) : ZMod 4) by simp,
      ZMod.stdAddChar_coe, ZMod.stdAddChar_coe, ← exp_add]
  congr 1
  push_cast
  ring

private lemma multiplier_S : multiplier (0, 1) = -I := by
  simp only [multiplier, AddChar.map_zero_eq_one, one_mul]
  rw [show -(1 : ZMod 4) = ((-1 : ℤ) : ZMod 4) by simp, ZMod.stdAddChar_coe]
  norm_num only [Int.cast_ofNat]
  rw [show 2 * π * I * (-1 : ℂ) / 4 = -(π / 2 * I) by ring, exp_neg]
  simp [exp_pi_div_two_mul_I, inv_I]

private noncomputable def etaSquare (z : ℍ) : ℂ := η z ^ 2

private lemma etaSquare_T : etaSquare ∣[(1 : ℤ)] T = multiplier (phase T) • etaSquare := by
  ext z
  have h := phase_T 1
  rw [one_mul, phase_one, zero_add] at h
  rw [h, multiplier_T]
  simp only [SL_slash_apply, modular_T_smul, coe_vadd, Complex.ofReal_one,
    Pi.smul_apply, smul_eq_mul, etaSquare, ModularForm.eta]
  have hdenom : denom T z = 1 := by simp [ModularGroup.denom_apply, T]
  rw [hdenom, one_zpow, mul_one, add_comm (1 : ℂ), show Function.Periodic.qParam 24 ((z : ℂ) + 1) =
    exp (π * I / 12) * Function.Periodic.qParam 24 z by
      simp only [Function.Periodic.qParam, ofReal_ofNat]
      rw [show 2 * π * I * ((z : ℂ) + 1) / 24 = π * I / 12 + 2 * π * I * z / 24 by ring]
      rw [exp_add]]
  have hper : Function.Periodic (Function.Periodic.qParam 1 : ℂ → ℂ) 1 := by
    intro z
    simp [Function.Periodic.qParam, mul_add, exp_add]
  simp only [eta_q, show ∀ w, Function.Periodic.qParam 1 (w + 1) =
    Function.Periodic.qParam 1 w from hper, mul_pow, ← exp_nat_mul]
  push_cast
  ring_nf

private lemma etaSquare_S : etaSquare ∣[(1 : ℤ)] S = multiplier (phase S) • etaSquare := by
  ext z
  have h := phase_S 1
  rw [one_mul, phase_one, zero_add] at h
  rw [h, multiplier_S]
  simp only [SL_slash_apply, ModularGroup.denom_S, zpow_neg_one, modular_S_smul,
    Pi.smul_apply, smul_eq_mul, etaSquare]
  have he := eta_comp_eq_csqrt_I_inv z.2
  simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul, Pi.mul_apply, neg_div, one_div] at he
  rw [inv_neg, he]
  have hs (w : ℂ) : w.sqrt ^ 2 = w := by
    exact Complex.cpow_nat_inv_pow w two_ne_zero
  rw [mul_pow, mul_pow, inv_pow, hs, hs, inv_I]
  field_simp [z.ne_zero]

private lemma etaSquare_slash (γ : SL(2, ℤ)) :
    etaSquare ∣[(1 : ℤ)] γ = multiplier (phase γ) • etaSquare := by
  have hγ : γ ∈ Subgroup.closure {S, T} := by simp [SpecialLinearGroup.SL2Z_generators]
  induction hγ using Subgroup.closure_induction with
  | mem a ha =>
    rcases (by simpa using ha : a = S ∨ a = T) with rfl | rfl
    · exact etaSquare_S
    · exact etaSquare_T
  | one => simp [phase_one, multiplier_zero, SlashAction.slash_one]
  | mul a b _ _ ha hb =>
    rw [SlashAction.slash_mul, ha, phase_mul, multiplier_add, SL_smul_slash, hb, smul_smul]
  | inv a _ ha =>
    have h := congrArg (fun f : ℍ → ℂ => f ∣[(1 : ℤ)] a⁻¹) ha
    rw [← SlashAction.slash_mul, mul_inv_cancel, SlashAction.slash_one, SL_smul_slash] at h
    have hm : multiplier (phase a⁻¹) * multiplier (phase a) = 1 := by
      rw [← multiplier_add, ← phase_mul, inv_mul_cancel, phase_one, multiplier_zero]
    have h' := congrArg (multiplier (phase a⁻¹) • ·) h
    rwa [smul_smul, hm, one_smul, eq_comm] at h'

private def level (i : Fin 12) : ℕ := ![1, 3, 5, 15, 2, 6, 10, 30, 4, 12, 20, 60] i

private def colevel (i : Fin 12) : ℕ := 60 / level i

private lemma level_pos (i : Fin 12) : 0 < level i := by
  fin_cases i <;> decide

private lemma level_dvd (i : Fin 12) : level i ∣ 60 := by
  fin_cases i <;> decide

private noncomputable def dilate (i : Fin 12) : GL (Fin 2) ℝ := heckeDiagMatrix (level i)

private lemma dilate_apply (i : Fin 12) (z : ℍ) :
    ((dilate i • z : ℍ) : ℂ) = (level i : ℂ) * (z : ℂ) :=
  coe_heckeDiagMatrix_smul (level_pos i).ne' z

private def rescale (i : Fin 12) (γ : SL(2, ℤ)) (k : ℤ)
    (hc : γ 1 0 = 60 * k) : SL(2, ℤ) :=
  ⟨!![γ 0 0, (level i : ℤ) * γ 0 1; ((colevel i : ℕ) : ℤ) * k, γ 1 1], by
    have hdet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
      rw [← Matrix.det_fin_two]; exact γ.2
    have hm : (level i : ℤ) * ((colevel i : ℕ) : ℤ) = 60 := by
      exact_mod_cast (Nat.mul_div_cancel' (level_dvd i) : level i * colevel i = 60)
    rw [hc] at hdet
    rw [Matrix.det_fin_two_of]
    linear_combination hdet - γ 0 1 * k * hm⟩

private lemma rescale_denom (i : Fin 12) (γ : SL(2, ℤ)) (k : ℤ)
    (hc : γ 1 0 = 60 * k) (z : ℍ) :
    denom (rescale i γ k hc) ((dilate i • z : ℍ) : ℂ) = denom γ z := by
  have hm : (level i : ℂ) * ((colevel i : ℕ) : ℂ) = 60 := by
    exact_mod_cast (Nat.mul_div_cancel' (level_dvd i) : level i * colevel i = 60)
  rw [ModularGroup.denom_apply, ModularGroup.denom_apply, dilate_apply, hc]
  change (↑(((colevel i : ℕ) : ℤ) * k) : ℂ) * (↑(level i) * z) + ↑(γ 1 1) =
    ↑(60 * k : ℤ) * z + ↑(γ 1 1)
  push_cast
  linear_combination (k : ℂ) * (z : ℂ) * hm

private lemma rescale_smul (i : Fin 12) (γ : SL(2, ℤ)) (k : ℤ)
    (hc : γ 1 0 = 60 * k) (z : ℍ) :
    rescale i γ k hc • (dilate i • z) = dilate i • (γ • z) := by
  apply UpperHalfPlane.ext
  rw [dilate_apply, coe_specialLinearGroup_apply, coe_specialLinearGroup_apply]
  change ((γ 0 0 : ℂ) * ((dilate i • z : ℍ) : ℂ) + ↑((level i : ℤ) * γ 0 1)) /
    denom (rescale i γ k hc) ((dilate i • z : ℍ) : ℂ) =
    (level i : ℂ) * (((γ 0 0 : ℂ) * z + (γ 0 1 : ℂ)) / denom γ z)
  rw [rescale_denom, dilate_apply]
  push_cast
  ring

private lemma phase_rescale_fst (i : Fin 12) (γ : SL(2, ℤ)) (k : ℤ)
    (hc : γ 1 0 = 60 * k) :
    (phase (rescale i γ k hc)).1 =
      (γ 0 0 : ZMod 3) * ((level i : ZMod 3) * (γ 0 1 : ZMod 3) -
        ((colevel i : ℕ) : ZMod 3) * (k : ZMod 3)) := by
  have hd : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
    rw [← Matrix.det_fin_two]; exact γ.2
  have he := congrArg (fun n : ℤ => (n : ZMod 3)) hd
  rw [hc] at he
  push_cast at he
  have ha : (γ 0 0 : ZMod 3) ≠ 0 := by
    intro h
    rw [h, show (60 : ZMod 3) = 0 by decide] at he
    simp at he
  change phase3 (γ 0 0) (↑((level i : ℤ) * γ 0 1)) (↑(((colevel i : ℕ) : ℤ) * k))
    (γ 1 1) = _
  simp [phase3, ha]

private lemma mod4_first (γ : SL(2, ℤ)) {k : ℤ} (hc : γ 1 0 = 60 * k) :
    (γ 0 0 : ZMod 4) = 1 ∨ (γ 0 0 : ZMod 4) = -1 := by
  have hdet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
    rw [← Matrix.det_fin_two]; exact γ.2
  have hdet4 := congrArg (fun n : ℤ => (n : ZMod 4)) hdet
  rw [hc] at hdet4
  push_cast at hdet4
  rw [show (60 : ZMod 4) = 0 by decide, zero_mul, mul_zero, sub_zero] at hdet4
  exact (by decide : ∀ a d : ZMod 4, a * d = 1 → a = 1 ∨ a = -1) _ _ hdet4

private lemma phase_rescale_snd (i : Fin 12) (γ : SL(2, ℤ)) (k : ℤ)
    (hc : γ 1 0 = 60 * k) :
    (phase (rescale i γ k hc)).2 =
      (γ 0 0 : ZMod 4) * ((level i : ZMod 4) * (γ 0 1 : ZMod 4) -
        ((colevel i : ℕ) : ZMod 4) * (k : ZMod 4)) + ((γ 0 0 : ZMod 4) - 1) := by
  change phase4 (γ 0 0) (↑((level i : ℤ) * γ 0 1)) (↑(((colevel i : ℕ) : ℤ) * k))
    (γ 1 1) = _
  simp only [phase4, mod4_first γ hc, ite_true]
  push_cast
  rfl

private lemma multiplier_sum_pow (r : Fin 12 → ℕ) (p : Fin 12 → ZMod 3 × ZMod 4) :
    multiplier (∑ i, r i • p i) = ∏ i, multiplier (p i) ^ r i := by
  have hp (n : ℕ) (x : ZMod 3 × ZMod 4) : multiplier (n • x) = multiplier x ^ n := by
    induction n with
    | zero => simp [multiplier_zero]
    | succ n ih => rw [succ_nsmul, multiplier_add, ih, pow_succ]
  have h : ∀ s : Finset (Fin 12),
      multiplier (∑ i ∈ s, r i • p i) = ∏ i ∈ s, multiplier (p i) ^ r i := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [multiplier_zero]
    | insert i s hi ih =>
      simp only [Finset.sum_insert hi, Finset.prod_insert hi, multiplier_add, hp, ih]
  exact h Finset.univ

private lemma phases_cancel (r : Fin 12 → ℕ) (γ : SL(2, ℤ)) (k : ℤ)
    (hc : γ 1 0 = 60 * k) (hT : 12 ∣ ∑ i, level i * r i)
    (hS : 12 ∣ ∑ i, (colevel i) * r i)
    (hW : 2 ∣ ∑ i, r i) :
    ∑ i, r i • phase (rescale i γ k hc) = 0 := by
  have castT (m : ℕ) (hm : m ∣ 12) : (↑(∑ i, level i * r i) : ZMod m) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr (dvd_trans hm hT)
  have castS (m : ℕ) (hm : m ∣ 12) : (↑(∑ i, colevel i * r i) : ZMod m) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr (dvd_trans hm hS)
  have hW' : (↑(∑ i, r i) : ZMod 4) * ((γ 0 0 : ZMod 4) - 1) = 0 := by
    obtain ⟨x, hx⟩ := hW
    rw [hx, Nat.cast_mul]
    rcases mod4_first γ hc with ha | ha
    · simp [ha]
    · rw [ha, mul_comm, ← mul_assoc]
      have hz : (-(1 : ZMod 4) - 1) * ((2 : ℕ) : ZMod 4) = 0 := by decide
      rw [hz, zero_mul]
  apply Prod.ext
  · have ht := castT 3 (by decide)
    have hs := castS 3 (by decide)
    push_cast at ht hs
    simp only [Prod.fst_sum, nsmul_eq_mul, Prod.fst_mul, Prod.fst_natCast,
      phase_rescale_fst, Prod.fst_zero]
    calc
      _ = (γ 0 0 : ZMod 3) *
        (((∑ i, (level i : ZMod 3) * (r i : ZMod 3))) * (γ 0 1 : ZMod 3) -
         ((∑ i, ((colevel i : ℕ) : ZMod 3) * (r i : ZMod 3))) * (k : ZMod 3)) := by
          simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro i _
          ring
      _ = 0 := by rw [ht, hs]; ring
  · have ht := castT 4 (by decide)
    have hs := castS 4 (by decide)
    push_cast at ht hs hW'
    simp only [Prod.snd_sum, nsmul_eq_mul, Prod.snd_mul, Prod.snd_natCast,
      phase_rescale_snd, Prod.snd_zero]
    calc
      _ = (γ 0 0 : ZMod 4) *
        (((∑ i, (level i : ZMod 4) * (r i : ZMod 4))) * (γ 0 1 : ZMod 4) -
         ((∑ i, ((colevel i : ℕ) : ZMod 4) * (r i : ZMod 4))) * (k : ZMod 4)) +
        (∑ i, (r i : ZMod 4)) * ((γ 0 0 : ZMod 4) - 1) := by
          simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib,
            ← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro i _
          ring
      _ = 0 := by rw [ht, hs, hW']; ring

-- The products only use nonnegative powers of eta squared. This lets
-- us verify boundedness at all cusps using the boundedness of Δ.
private noncomputable def etaProduct (r : Fin 12 → ℕ) (z : ℍ) : ℂ :=
  ∏ i, etaSquare (dilate i • z) ^ r i

private lemma etaProduct_slash (r : Fin 12 → ℕ) (hT : 12 ∣ ∑ i, level i * r i)
    (hS : 12 ∣ ∑ i, (colevel i) * r i) (hW : 2 ∣ ∑ i, r i)
    {γ : SL(2, ℤ)} (hγ : γ ∈ CongruenceSubgroup.Gamma0 60) :
    etaProduct r ∣[((∑ i, r i : ℕ) : ℤ)] γ = etaProduct r := by
  have hc : (60 : ℤ) ∣ γ 1 0 := by
    have h := CongruenceSubgroup.Gamma0_mem.mp hγ
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h
  obtain ⟨k, hk⟩ := hc
  ext z
  rw [SL_slash_apply]
  have he (i : Fin 12) : etaSquare (dilate i • (γ • z)) =
      multiplier (phase (rescale i γ k hk)) * etaSquare (dilate i • z) * denom γ z := by
    have h := congrFun (etaSquare_slash (rescale i γ k hk)) (dilate i • z)
    rw [SL_slash_apply, rescale_smul, rescale_denom, zpow_neg_one, Pi.smul_apply,
      smul_eq_mul, mul_inv_eq_iff_eq_mul₀ (denom_ne_zero γ z)] at h
    exact h
  simp only [etaProduct, he, mul_pow, Finset.prod_mul_distrib, ← Finset.prod_pow_eq_pow_sum,
    zpow_neg, zpow_natCast,
    ← multiplier_sum_pow, phases_cancel r γ k hk hT hS hW, multiplier_zero, one_mul]
  have hprod : (∏ i, denom γ z ^ r i) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (denom_ne_zero γ z)
  rw [mul_assoc, mul_inv_cancel₀ hprod, mul_one]

open Filter

private lemma dilate_rat (i : Fin 12) :
    (CuspForm.heckeDiagMatrixQ (level_pos i).ne').map (Rat.castHom ℝ) = dilate i := by
  apply Units.ext
  rw [dilate, val_heckeDiagMatrix (level_pos i).ne']
  unfold CuspForm.heckeDiagMatrixQ
  ext j k
  fin_cases j <;> fin_cases k <;> simp

private lemma bounded_dilate (i : Fin 12) (w : ℤ) {f : ℍ → ℂ}
    (hf : ∀ {c}, IsCusp c 𝒮ℒ → OnePoint.IsBoundedAt c f w)
    {c : OnePoint ℝ} (hc : IsCusp c 𝒮ℒ) :
    OnePoint.IsBoundedAt c (f ∣[w] dilate i) w :=
  OnePoint.IsBoundedAt.smul_iff.mp
    (hf (CuspForm.isCusp_smul_of_rat hc _ (dilate_rat i)))

private noncomputable def etaAt (i : Fin 12) : ℍ → ℂ :=
  fun z => etaSquare (dilate i • z)

private lemma etaAt_holo (i : Fin 12) : MDiff (etaAt i) := by
  rw [show etaAt i = etaSquare ∣[(1 : ℤ)] dilate i by
    ext z; simp [dilate, slash_heckeDiagMatrix_apply _ (level_pos i).ne', etaAt]]
  apply MDifferentiable.slash
  rw [UpperHalfPlane.mdifferentiable_iff]
  have h : DifferentiableOn ℂ (fun z => η z ^ 2) upperHalfPlaneSet :=
    fun z hz => ((differentiableAt_eta_of_mem_upperHalfPlaneSet hz).pow 2).differentiableWithinAt
  exact h.congr (fun z hz => by simp [etaSquare, ofComplex_apply_of_im_pos hz])

private lemma etaAt_bdd (i : Fin 12) {c : OnePoint ℝ} (hc : IsCusp c 𝒮ℒ) :
    OnePoint.IsBoundedAt c (etaAt i) 1 := by
  have hΔ := bounded_dilate i 12 (f := ModularForm.discriminant)
    (fun {d} hd => ModularFormClass.bdd_at_cusps CuspForm.discriminant hd) hc
  rw [OnePoint.isBoundedAt_iff_forall_SL2Z hc]
  intro γ hγ
  have hb := (OnePoint.isBoundedAt_iff_forall_SL2Z hc).mp hΔ γ hγ
  have he : (etaAt i) ^ 12 = ((level i : ℂ) ^ 11)⁻¹ •
      (ModularForm.discriminant ∣[(12 : ℤ)] dilate i) := by
    ext z
    simp only [etaAt, etaSquare, Pi.pow_apply, Pi.smul_apply,
      smul_eq_mul, ← pow_mul, dilate]
    rw [slash_heckeDiagMatrix_apply _ (level_pos i).ne']
    have hd : (level i : ℂ) ≠ 0 := by exact_mod_cast (level_pos i).ne'
    norm_num
    rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hd), one_mul]
    rfl
  have hb' : IsBoundedAtImInfty ((etaAt i ∣[(1 : ℤ)] γ) ^ 12) := by
    rw [← ModularForm.pow_slash_SL2, he, ModularForm.SL_smul_slash]
    exact Filter.BoundedAtFilter.smul _ hb
  obtain ⟨M, A, hMA⟩ := isBoundedAtImInfty_iff.mp hb'
  refine isBoundedAtImInfty_iff.mpr ⟨max 1 M, A, fun z hz => ?_⟩
  have h := hMA z hz
  rw [Pi.pow_apply, norm_pow] at h
  by_cases hn : ‖(etaAt i ∣[(1 : ℤ)] γ) z‖ ≤ 1
  · exact hn.trans (le_max_left ..)
  · calc
      _ ≤ ‖(etaAt i ∣[(1 : ℤ)] γ) z‖ ^ 12 := by
        simpa only [pow_one] using pow_le_pow_right₀ (le_of_not_ge hn)
          (show 1 ≤ (12 : ℕ) by decide)
      _ ≤ _ := h.trans (le_max_right ..)

private lemma etaProduct_bdd (r : Fin 12 → ℕ) {c : OnePoint ℝ} (hc : IsCusp c 𝒮ℒ) :
    OnePoint.IsBoundedAt c (etaProduct r) ((∑ i, r i : ℕ) : ℤ) := by
  rw [OnePoint.isBoundedAt_iff_forall_SL2Z hc]
  intro γ hγ
  have he : etaProduct r ∣[((∑ i, r i : ℕ) : ℤ)] γ =
      ∏ i, (etaAt i ∣[(1 : ℤ)] γ) ^ r i := by
    ext z
    simp only [SL_slash_apply, etaProduct, Finset.prod_apply, Pi.pow_apply, etaAt,
      mul_pow, Finset.prod_mul_distrib, zpow_neg, zpow_one, zpow_natCast,
      inv_pow, Finset.prod_inv_distrib, Finset.prod_pow_eq_pow_sum]
  rw [he]
  refine Filter.BoundedAtFilter.prod _ fun i _ => ?_
  exact (UpperHalfPlane.boundedAtImInftySubalgebra ℂ).pow_mem
    ((OnePoint.isBoundedAt_iff_forall_SL2Z hc).mp (etaAt_bdd i hc) γ hγ) _

private noncomputable def etaForm (r : Fin 12 → ℕ) (w : ℤ) (hw : ((∑ i, r i : ℕ) : ℤ) = w)
    (hT : 12 ∣ ∑ i, level i * r i) (hS : 12 ∣ ∑ i, colevel i * r i)
    (hW : 2 ∣ ∑ i, r i) : ModularForm (CongruenceSubgroup.Gamma0 60) w where
  toFun := etaProduct r
  slash_action_eq' g hg := by
    obtain ⟨γ, hγ, rfl⟩ := hg
    rw [← hw]
    exact etaProduct_slash r hT hS hW hγ
  holo' := by
    change MDiff (etaProduct r)
    rw [show etaProduct r = ∏ i, etaAt i ^ r i by ext z; simp [etaProduct, etaAt]]
    exact MDifferentiable.prod fun i _ => (etaAt_holo i).pow _
  bdd_at_cusps' hc := hw ▸ etaProduct_bdd r (hc.mono (by
    rintro _ ⟨γ, _, rfl⟩
    exact ⟨γ, rfl⟩))

-- Bound the index of Γ₀(60) using its cosets' first columns modulo 60.
private def reduction (γ : SL(2, ℤ)) : SL(2, ZMod 60) :=
  Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod 60)) γ

private lemma reduction_apply (γ : SL(2, ℤ)) (i j : Fin 2) :
    reduction γ i j = (γ i j : ZMod 60) := rfl

private lemma det_entries {R : Type*} [CommRing R] (A : SL(2, R)) :
    A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 := by
  rw [← Matrix.det_fin_two]
  exact A.2

private def firstColumn (A : SL(2, ZMod 60)) : ProjectiveLine (ZMod 60) :=
  ⟦⟨(A 0 0, A 1 0), ⟨A 1 1, -A 0 1, by linear_combination det_entries A⟩⟩⟧

private lemma inv_mul_lower_entry {R : Type*} [CommRing R] (A B : SL(2, R)) :
    (A⁻¹ * B : SL(2, R)) 1 0 = A 0 0 * B 1 0 - A 1 0 * B 0 0 := by
  simp [SL2_inv_expl, Matrix.mul_apply, Fin.sum_univ_two]
  ring

private lemma firstColumn_eq (A B : SL(2, ZMod 60)) :
    firstColumn A = firstColumn B ↔ (A⁻¹ * B : SL(2, ZMod 60)) 1 0 = 0 := by
  constructor
  · intro h
    obtain ⟨u, ha, hc⟩ := Quotient.exact h
    change (u : ZMod 60) * A 0 0 = B 0 0 at ha
    change (u : ZMod 60) * A 1 0 = B 1 0 at hc
    rw [inv_mul_lower_entry, ← ha, ← hc]
    ring
  · intro h
    let C := A⁻¹ * B
    change C 1 0 = 0 at h
    have hd := det_entries C
    rw [h, mul_zero, sub_zero] at hd
    have hAB : A * C = B := mul_inv_cancel_left A B
    have hC (i : Fin 2) : B i 0 = A i 0 * C 0 0 := by
      rw [← hAB]
      simp [Matrix.mul_apply, Fin.sum_univ_two, h]
    apply Quotient.sound
    refine ⟨⟨C 0 0, C 1 1, hd, (mul_comm (C 1 1) (C 0 0)).trans hd⟩, ?_, ?_⟩
    · change C 0 0 * A 0 0 = B 0 0
      rw [hC, mul_comm]
    · change C 0 0 * A 1 0 = B 1 0
      rw [hC, mul_comm]

private lemma index_bound : (CongruenceSubgroup.Gamma0 60).index ≤ 144 := by
  let K := CongruenceSubgroup.Gamma0 60
  have hrel (A B : SL(2, ℤ)) :
      firstColumn (reduction A) = firstColumn (reduction B) ↔ A⁻¹ * B ∈ K := by
    rw [firstColumn_eq, reduction, reduction, ← map_inv, ← map_mul]
    change reduction (A⁻¹ * B) 1 0 = 0 ↔ _
    rw [reduction_apply]
    exact CongruenceSubgroup.Gamma0_mem.symm
  let f : SL(2, ℤ) ⧸ K → ProjectiveLine (ZMod 60) :=
    Quotient.lift (fun A : SL(2, ℤ) => firstColumn (reduction A)) fun A B h =>
      (hrel A B).mpr (QuotientGroup.leftRel_apply.mp h)
  have hf : Function.Injective f := by
    intro a b
    induction a, b using Quotient.inductionOn₂ with
    | _ A B =>
      intro h
      exact Quotient.sound (QuotientGroup.leftRel_apply.mpr ((hrel A B).mp h))
  have hh := Nat.card_le_card_of_injective f hf
  rw [card_projectiveLine_zmod 60 (by decide)] at hh
  have hpsi : ArithmeticFunction.dedekindPsi 60 = 144 := by
    rw [show 60 = 2 ^ 2 * (3 * 5) by decide,
      ArithmeticFunction.isMultiplicative_dedekindPsi.map_mul_of_coprime (by decide),
      ArithmeticFunction.isMultiplicative_dedekindPsi.map_mul_of_coprime (by decide),
      ArithmeticFunction.dedekindPsi_prime_pow (by decide) (by decide),
      show ArithmeticFunction.dedekindPsi 3 = 4 by
        simpa using ArithmeticFunction.dedekindPsi_prime_pow (p := 3) (k := 1)
          (by decide) (by decide),
      show ArithmeticFunction.dedekindPsi 5 = 6 by
        simpa using ArithmeticFunction.dedekindPsi_prime_pow (p := 5) (k := 1)
          (by decide) (by decide)]
    norm_num
  rwa [hpsi] at hh

local notation "𝐗" => (PowerSeries.X : PowerSeries ℂ)
local notation "𝐂" => (PowerSeries.C : ℂ →+* PowerSeries ℂ)

private lemma euler_eq_raw (q : ℂ) (hq : ‖q‖ < 1) :
    eulerFunction q = 𝔣 q := by
  rw [eulerFunction_eq_tprod hq, QPochhammer.qPochhammerInfRaw]
  simp only [pow_succ']

private lemma euler_ne_zero (q : ℂ) (hq : ‖q‖ < 1) : eulerFunction q ≠ 0 := by
  rw [eulerFunction_eq_tprod hq]
  simp_rw [sub_eq_add_neg]
  refine tprod_one_add_ne_zero_of_summable (f := fun n : ℕ => -(q ^ (n + 1))) ?_ ?_
  · intro n
    rw [← sub_eq_add_neg, sub_ne_zero]
    have hn : ‖q ^ (n + 1)‖ < 1 := by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg _) hq (Nat.succ_ne_zero _)
    intro h
    simp [← h] at hn
  · have hs : Summable (fun n : ℕ => q ^ n) := summable_geometric_of_norm_lt_one hq
    exact ((summable_nat_add_iff (f := fun n : ℕ => q ^ n) 1).mpr hs).neg.norm

private lemma qparam_dilate (i : Fin 12) (z : ℍ) :
    𝕢 ((dilate i • z : ℍ) : ℂ) = 𝕢 (z : ℂ) ^ level i := by
  rw [dilate_apply]
  simp only [Function.Periodic.qParam, ofReal_one, div_one, ← exp_nat_mul]
  congr 1
  ring

private lemma norm_qparam (z : ℍ) : ‖𝕢 (z : ℂ)‖ < 1 :=
  Function.Periodic.norm_qParam_lt_one one_pos z.2

private def HasQSeries (P : PowerSeries ℂ) (F : ℍ → ℂ) : Prop :=
  ∀ z : ℍ, HasSum (fun n : ℕ => P.coeff n * 𝕢 (z : ℂ) ^ n) (F z)

private lemma HasQSeries.mul {P Q : PowerSeries ℂ} {F G : ℍ → ℂ}
    (hP : HasQSeries P F) (hQ : HasQSeries Q G) :
    HasQSeries (P * Q) (F * G) :=
  ModularCurve.hasSum_qParam_mul 1 one_pos P Q F G hP hQ

private lemma HasQSeries.sub {P Q : PowerSeries ℂ} {F G : ℍ → ℂ}
    (hP : HasQSeries P F) (hQ : HasQSeries Q G) :
    HasQSeries (P - Q) (F - G) := fun z => by simpa [sub_mul] using (hP z).sub (hQ z)

private lemma HasQSeries.monomial (m : ℕ) (c : ℂ) :
    HasQSeries (𝐂 c * 𝐗 ^ m) (fun z => c * 𝕢 (z : ℂ) ^ m) := fun z => by
  refine (hasSum_ite_eq m (c * 𝕢 (z : ℂ) ^ m)).congr_fun fun n => ?_
  by_cases h : n = m <;> simp [PowerSeries.coeff_X_pow, h]

private lemma HasQSeries.one : HasQSeries 1 (1 : ℍ → ℂ) := by
  change HasQSeries 1 (fun _ => (1 : ℂ))
  simpa only [pow_zero, map_one, mul_one] using HasQSeries.monomial 0 1

private lemma HasQSeries.smul (c : ℂ) {P : PowerSeries ℂ} {F : ℍ → ℂ}
    (hP : HasQSeries P F) : HasQSeries (𝐂 c * P) (c • F) := by
  have h := (HasQSeries.monomial 0 c).mul hP
  rw [show (fun z : ℍ => c * 𝕢 (z : ℂ) ^ 0) * F = c • F by ext z; simp] at h
  simpa only [pow_zero, mul_one] using h

private lemma HasQSeries.pow {P : PowerSeries ℂ} {F : ℍ → ℂ}
    (hP : HasQSeries P F) (n : ℕ) : HasQSeries (P ^ n) (F ^ n) := by
  induction n with
  | zero => simpa using HasQSeries.one
  | succ n ih => simpa only [pow_succ] using ih.mul hP

private lemma HasQSeries.prod {ι : Type*} (s : Finset ι)
    {P : ι → PowerSeries ℂ} {F : ι → ℍ → ℂ}
    (hP : ∀ i ∈ s, HasQSeries (P i) (F i)) :
    HasQSeries (∏ i ∈ s, P i) (∏ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using HasQSeries.one
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (hP i (Finset.mem_insert_self _ _)).mul (ih
      fun j hj => hP j (Finset.mem_insert_of_mem hj))

private lemma HasQSeries.expand (i : Fin 12) {P : PowerSeries ℂ} {F : ℍ → ℂ}
    (hP : HasQSeries P F) :
    HasQSeries (P.expand (level i) (level_pos i).ne') (F ∘ (dilate i • ·)) := by
  intro z
  have hinj : Function.Injective (fun n : ℕ => level i * n) :=
    fun _ _ h => Nat.eq_of_mul_eq_mul_left (level_pos i) h
  refine (hinj.hasSum_iff fun n hn => ?_).mp ?_
  · rw [PowerSeries.coeff_expand_of_not_dvd _ _ _ (by
      rintro ⟨m, rfl⟩
      exact hn ⟨m, rfl⟩), zero_mul]
  · simpa only [Function.comp_def, PowerSeries.coeff_expand_mul, pow_mul, qparam_dilate]
      using hP (dilate i • z)

private noncomputable def eulerSeries (i : Fin 12) : PowerSeries ℂ :=
  (PowerSeries.pentagonalSeries ℂ).expand (level i) (level_pos i).ne'

private lemma eulerSeries_spec (i : Fin 12) :
    HasQSeries (eulerSeries i) (fun z => eulerFunction (𝕢 (z : ℂ) ^ level i)) := by
  have h : HasQSeries (PowerSeries.pentagonalSeries ℂ) (eulerFunction ∘ (𝕢 ∘ ((↑) : ℍ → ℂ))) :=
    fun z => hasSum_eulerFunction_pentagonalSeries (norm_qparam z)
  simpa only [eulerSeries, Function.comp_def, qparam_dilate] using h.expand i

private noncomputable def etaSeries (s : Fin 12 → ℕ) : PowerSeries ℂ :=
  𝐗 ^ ((∑ i, level i * s i) / 24) * ∏ i, eulerSeries i ^ s i

private noncomputable def etaPowers (s : Fin 12 → ℕ) (z : ℍ) : ℂ :=
  ∏ i, η (dilate i • z : ℍ) ^ s i

private lemma etaPowers_sq (s : Fin 12 → ℕ) :
    etaPowers s * etaPowers s = etaProduct s := by
  ext z
  simp only [Pi.mul_apply, etaPowers, etaProduct, etaSquare, ← pow_two, ← Finset.prod_pow,
    ← pow_mul, Nat.mul_comm]

private lemma etaPowers_eq (s : Fin 12 → ℕ) (hs : 24 ∣ ∑ i, level i * s i) (z : ℍ) :
    etaPowers s z = 𝕢 (z : ℂ) ^ ((∑ i, level i * s i) / 24) *
      ∏ i, eulerFunction (𝕢 (z : ℂ) ^ level i) ^ s i := by
  have h (i : Fin 12) : ‖𝕢 (z : ℂ) ^ level i‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) (norm_qparam z) (level_pos i).ne'
  have he (i : Fin 12) : η (dilate i • z : ℍ) =
      Function.Periodic.qParam 24 (dilate i • z : ℍ) *
        eulerFunction (𝕢 (z : ℂ) ^ level i) := by
    rw [ModularForm.eta, eulerFunction_eq_tprod (h i)]
    simp only [eta_q, qparam_dilate]
  simp only [etaPowers, he, mul_pow, Finset.prod_mul_distrib]
  congr 1
  simp only [Function.Periodic.qParam, ofReal_ofNat, ofReal_one, div_one, dilate_apply,
    ← exp_nat_mul, ← exp_sum]
  congr 1
  have ht : ((↑((∑ i, level i * s i) / 24) : ℂ)) * 24 = ∑ i, (level i : ℂ) * s i := by
    exact_mod_cast Nat.div_mul_cancel hs
  calc
    _ = (2 * π * I * z / 24) * ∑ i, (level i : ℂ) * s i := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by rw [← ht]; ring

private lemma etaSeries_spec (s : Fin 12 → ℕ) (hs : 24 ∣ ∑ i, level i * s i) :
    HasQSeries (etaSeries s) (etaPowers s) := by
  have hh := (HasQSeries.monomial ((∑ i, level i * s i) / 24) 1).mul
    (HasQSeries.prod Finset.univ (fun i _ => (eulerSeries_spec i).pow (s i)))
  convert hh using 1
  · simp [etaSeries]
  · ext z
    simp only [etaPowers_eq s hs, Pi.mul_apply, one_mul, Finset.prod_apply, Pi.pow_apply]

private def aExp : Fin 12 → ℕ := ![1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0]

private noncomputable def aForm : ModularForm (CongruenceSubgroup.Gamma0 60) 4 :=
  etaForm aExp 4 (by decide) (by decide) (by decide) (by decide)

private def bExp : Fin 12 → ℕ := ![0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0]

private noncomputable def bForm : ModularForm (CongruenceSubgroup.Gamma0 60) 4 :=
  etaForm bExp 4 (by decide) (by decide) (by decide) (by decide)

private def cExp : Fin 12 → ℕ := ![0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1]

private noncomputable def cForm : ModularForm (CongruenceSubgroup.Gamma0 60) 4 :=
  etaForm cExp 4 (by decide) (by decide) (by decide) (by decide)

private def cutoff : ℕ := 289

section CoefficientComputation

variable {R : Type*} [CommRing R]

private def cutMonomial (x : R) (n : ℕ) : R := if n < cutoff then x ^ n else 0

private def eulerApprox (x : R) (d : ℕ) : R :=
  ∑ j ∈ Finset.range 29, let k : ℤ := (j : ℤ) - 14
    (-1 : R) ^ k.natAbs * cutMonomial x (d * pentagonal k)

private def productFactors (F : Fin 12 → R) (p : Fin 12 → ℕ) : R := ∏ i, F i ^ p i

private def cubic (a b c : R) : R :=
  b ^ 3 - a ^ 2 * c - 2 * (a * b * c) - 4 * (a * c ^ 2)

private def approx (x : R) (m : ℕ) (r : Fin 12 → ℕ) : R :=
  x ^ m * productFactors (fun i => eulerApprox x (level i)) r

private def differenceApprox (x : R) : R :=
  cubic (approx x 1 aExp) (approx x 2 bExp) (approx x 4 cExp)

private lemma map_differenceApprox {S : Type*} [CommRing S] (f : R →+* S) (x : R) :
    f (differenceApprox x) = differenceApprox (f x) := by
  simp only [differenceApprox, approx, cubic, productFactors, eulerApprox,
    cutMonomial, map_mul, map_pow, map_sub, map_sum, map_prod, map_ofNat,
    map_neg, map_one, apply_ite f, map_zero]

end CoefficientComputation

-- Evaluate the truncated polynomials at a large integer radix. The
-- coefficient bound below allows the modular equality to be decoded
-- into individual coefficient equalities, even for signed coefficients.
private def radix : ℤ := 2 ^ 640

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
-- Kernel evaluation of the integer polynomial requires an increased limit.
private lemma packed_coefficients : differenceApprox radix % radix ^ cutoff = 0 := by
  decide +kernel

private lemma coeff_cutMonomial {n : ℕ} (hn : n < cutoff) (m : ℕ) :
    (cutMonomial 𝐗 m).coeff n = if n = m then 1 else 0 := by
  by_cases hm : m < cutoff
  · simp [cutMonomial, hm, PowerSeries.coeff_X_pow]
  · have hne : n ≠ m := by omega
    simp [cutMonomial, hm, hne]

private lemma pentagonal_small {k : ℤ} (h : pentagonal k < cutoff) :
    -14 ≤ k ∧ k ≤ 14 := by
  constructor
  · by_contra! hk
    have hmono := pentagonal_strictAntiOn.antitoneOn
      (show k ∈ Set.Iic 0 from by simpa using (show k ≤ 0 by omega))
      (show (-15 : ℤ) ∈ Set.Iic 0 from by decide) (show k ≤ -15 by omega)
    exact (not_le_of_gt h) ((by decide : cutoff ≤ pentagonal (-15)).trans hmono)
  · by_contra! hk
    have hmono := pentagonal_strictMonoOn.monotoneOn
      (show (15 : ℤ) ∈ Set.Ici 0 from by decide)
      (show k ∈ Set.Ici 0 from by simpa using (show 0 ≤ k by omega)) (show 15 ≤ k by omega)
    exact (not_le_of_gt h) ((by decide : cutoff ≤ pentagonal 15).trans hmono)

private lemma eulerApprox_coeff (i : Fin 12) {n : ℕ} (hn : n < cutoff) :
    (eulerApprox 𝐗 (level i)).coeff n = (eulerSeries i).coeff n := by
  have hc (k : ℤ) : (PowerSeries.coeff n)
      ((-1 : PowerSeries ℂ) ^ k.natAbs * cutMonomial 𝐗 (level i * pentagonal k)) =
      if n = level i * pentagonal k then (-1 : ℂ) ^ k.natAbs else 0 := by
    rw [show (-1 : PowerSeries ℂ) ^ k.natAbs = 𝐂 ((-1 : ℂ) ^ k.natAbs) by simp]
    rw [PowerSeries.coeff_C_mul, coeff_cutMonomial hn]
    split_ifs <;> simp
  simp only [eulerApprox, map_sum, hc]
  by_cases h : ∃ k : ℤ, n = level i * pentagonal k
  · obtain ⟨k, rfl⟩ := h
    have hk := pentagonal_small ((Nat.le_mul_of_pos_left _ (level_pos i)).trans_lt hn)
    let j : ℕ := (k + 14).toNat
    have hj : (j : ℤ) - 14 = k := by omega
    have hj' : j ∈ Finset.range 29 := Finset.mem_range.mpr (by omega)
    rw [Finset.sum_eq_single_of_mem j hj']
    · rw [hj, ite_eq_left rfl, eulerSeries, PowerSeries.coeff_expand_mul,
        PowerSeries.coeff_pentagonalSeries_pentagonal, Int.coe_negOnePow]
    · intro l hl hlj
      have hne : level i * pentagonal k ≠ level i * pentagonal ((l : ℤ) - 14) := by
        intro he
        have he' := pentagonal_injective (Nat.eq_of_mul_eq_mul_left (level_pos i) he)
        omega
      rw [ite_eq_right hne]
  · rw [Finset.sum_eq_zero]
    · symm
      rw [eulerSeries, PowerSeries.coeff_expand]
      split_ifs with hd
      · apply PowerSeries.coeff_pentagonalSeries_eq_zero
        rintro ⟨k, hk⟩
        exact h ⟨k, by rw [hk, Nat.mul_div_cancel' hd]⟩
      · rfl
    · intro j _
      exact ite_eq_right fun hj => h ⟨_, hj⟩

private def CoeffBound (p : Polynomial ℤ) (b : ℤ) : Prop :=
  ∀ n < cutoff, |p.coeff n| ≤ b

private lemma CoeffBound.nonneg {p : Polynomial ℤ} {b : ℤ} (h : CoeffBound p b) : 0 ≤ b :=
  (abs_nonneg _).trans (h 0 (by decide))

private lemma CoeffBound.sub {p q : Polynomial ℤ} {a b : ℤ}
    (hp : CoeffBound p a) (hq : CoeffBound q b) : CoeffBound (p - q) (a + b) := by
  intro n hn
  rw [Polynomial.coeff_sub, sub_eq_add_neg]
  exact (abs_add_le ..).trans (by simpa only [abs_neg] using add_le_add (hp n hn) (hq n hn))

private lemma CoeffBound.scale (c : ℤ) {p : Polynomial ℤ} {b : ℤ} (h : CoeffBound p b) :
    CoeffBound ((c : Polynomial ℤ) * p) (|c| * b) := by
  intro n hn
  rw [Polynomial.coeff_intCast_mul, abs_mul]
  exact mul_le_mul_of_nonneg_left (h n hn) (abs_nonneg _)

private lemma CoeffBound.mul {p q : Polynomial ℤ} {a b : ℤ}
    (hp : CoeffBound p a) (hq : CoeffBound q b) :
    CoeffBound (p * q) ((cutoff : ℤ) * (a * b)) := by
  intro n hn
  rw [Polynomial.coeff_mul]
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  calc
    _ ≤ ∑ _ ∈ Finset.antidiagonal n, a * b := by
      refine Finset.sum_le_sum fun ij hij => ?_
      have hsum := Finset.mem_antidiagonal.mp hij
      rw [abs_mul]
      exact mul_le_mul (hp _ (by omega)) (hq _ (by omega)) (abs_nonneg _) hp.nonneg
    _ = ((n + 1 : ℕ) : ℤ) * (a * b) := by simp
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (mul_nonneg hp.nonneg hq.nonneg)
      exact_mod_cast Nat.succ_le_of_lt hn

private lemma CoeffBound.sum {ι : Type*} (s : Finset ι) (p : ι → Polynomial ℤ) (b : ℤ)
    (h : ∀ i ∈ s, CoeffBound (p i) b) : CoeffBound (∑ i ∈ s, p i) (s.card * b) := by
  intro n hn
  rw [Polynomial.finsetSum_coeff]
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  simpa [nsmul_eq_mul] using Finset.sum_le_sum (fun i hi => h i hi n hn)

private lemma CoeffBound.X_pow (d : ℕ) : CoeffBound ((Polynomial.X : Polynomial ℤ) ^ d) 1 := by
  intro n _
  by_cases h : n = d <;> simp [Polynomial.coeff_X_pow, h]

private lemma CoeffBound.one : CoeffBound (1 : Polynomial ℤ) 1 := by
  simpa only [pow_zero] using CoeffBound.X_pow 0

private lemma CoeffBound.pow {p : Polynomial ℤ} {b : ℤ} (hp : CoeffBound p b) (k : ℕ) :
    CoeffBound (p ^ k) (((cutoff : ℤ) * b) ^ k) := by
  induction k with
  | zero => simpa only [pow_zero] using CoeffBound.one
  | succ k ih => simpa only [pow_succ, mul_left_comm] using ih.mul hp

private lemma CoeffBound.prod {ι : Type*} (s : Finset ι) (p : ι → Polynomial ℤ) (b : ι → ℤ)
    (h : ∀ i ∈ s, CoeffBound (p i) (b i)) :
    CoeffBound (∏ i ∈ s, p i) ((cutoff : ℤ) ^ s.card * ∏ i ∈ s, b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using CoeffBound.one
  | insert i s hi ih =>
    have h1 := h i (Finset.mem_insert_self ..)
    have h2 := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    simpa only [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, pow_succ, mul_assoc,
      mul_comm, mul_left_comm] using h1.mul h2

private lemma cutMonomial_bdd (m : ℕ) :
    CoeffBound (cutMonomial (Polynomial.X : Polynomial ℤ) m) 1 := by
  by_cases hm : m < cutoff
  · simpa only [cutMonomial, ite_eq_left hm] using CoeffBound.X_pow m
  · simp [cutMonomial, hm, CoeffBound]

private lemma eulerApprox_bdd (i : Fin 12) :
    CoeffBound (eulerApprox (Polynomial.X : Polynomial ℤ) (level i)) 29 := by
  unfold eulerApprox
  have hh := CoeffBound.sum (Finset.range 29)
    (fun j => let k : ℤ := (j : ℤ) - 14
      (-1 : Polynomial ℤ) ^ k.natAbs * cutMonomial Polynomial.X (level i * pentagonal k))
    1 (fun j _ => by
      let k : ℤ := (j : ℤ) - 14
      simpa [abs_pow] using (cutMonomial_bdd (level i * pentagonal k)).scale ((-1 : ℤ) ^ k.natAbs))
  simpa using hh

private def etaBound (r : Fin 12 → ℕ) : ℤ :=
  (cutoff : ℤ) ^ 12 * ∏ i, ((cutoff : ℤ) * 29) ^ r i

private lemma etaApprox_bdd (r : Fin 12 → ℕ) :
    CoeffBound (productFactors (fun i => eulerApprox (Polynomial.X : Polynomial ℤ) (level i)) r)
      (etaBound r) := by
  simpa only [productFactors, etaBound, Finset.card_univ, Fintype.card_fin] using
    CoeffBound.prod Finset.univ _ _ fun i _ => (eulerApprox_bdd i).pow (r i)

set_option maxRecDepth 10000 in
private lemma differenceApprox_bdd (n : ℕ) (hn : n < cutoff) :
    |(differenceApprox (Polynomial.X : Polynomial ℤ)).coeff n| < radix := by
  have ha := (CoeffBound.X_pow 1).mul (etaApprox_bdd aExp)
  have hb := (CoeffBound.X_pow 2).mul (etaApprox_bdd bExp)
  have hc := (CoeffBound.X_pow 4).mul (etaApprox_bdd cExp)
  have hh := (((hb.pow 3).sub ((ha.pow 2).mul hc)).sub
    (((ha.mul hb).mul hc).scale 2)).sub ((ha.mul (hc.pow 2)).scale 4)
  have hval := (hh n hn).trans_lt (by decide +kernel : _ < radix)
  simpa only [differenceApprox, cubic, approx, Int.cast_ofNat] using hval

private lemma polynomial_coeff_eq_zero_of_eval_dvd (x : ℤ) (hx : 0 < x) (m : ℕ)
    (p : Polynomial ℤ) (hdiv : x ^ m ∣ p.eval x)
    (hb : ∀ n < m, |p.coeff n| < x) :
    ∀ n < m, p.coeff n = 0 := by
  induction m generalizing p with
  | zero => simp
  | succ m ih =>
    have he : p.eval x = x * p.divX.eval x + p.coeff 0 := by
      simpa only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]
        using congrArg (Polynomial.eval x) (Polynomial.X_mul_divX_add p).symm
    have hd : x ∣ p.coeff 0 := by
      have h := (dvd_pow_self x (Nat.succ_ne_zero m)).trans hdiv
      rw [he] at h
      exact (dvd_add_left (dvd_mul_right x (p.divX.eval x))).mp (by rwa [add_comm])
    have hc : p.coeff 0 = 0 := by
      apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd
      have h := hb 0 (Nat.zero_lt_succ _)
      exact_mod_cast (show ((p.coeff 0).natAbs : ℤ) < (x.natAbs : ℤ) from by
        simpa [Int.natCast_natAbs, abs_of_pos hx] using h)
    intro n hn
    cases n with
    | zero => exact hc
    | succ n =>
      rw [← Polynomial.coeff_divX]
      apply ih p.divX _ (fun i hi => by simpa using hb (i + 1) (Nat.succ_lt_succ hi))
        n (Nat.lt_of_succ_lt_succ hn)
      rw [he, hc, add_zero, pow_succ', mul_dvd_mul_iff_left (ne_of_gt hx)] at hdiv
      exact hdiv

private lemma differenceApprox_zero (n : ℕ) (hn : n < cutoff) :
    (differenceApprox 𝐗).coeff n = 0 := by
  let f : Polynomial ℤ →+* PowerSeries ℂ :=
    (PowerSeries.map (Int.castRingHom ℂ)).comp Polynomial.coeToPowerSeries.ringHom
  have he : (differenceApprox (Polynomial.X : Polynomial ℤ)).eval radix =
      differenceApprox radix := by
    simpa using map_differenceApprox (Polynomial.evalRingHom radix) Polynomial.X
  have hd : radix ^ cutoff ∣ (differenceApprox (Polynomial.X : Polynomial ℤ)).eval radix := by
    rw [he]
    exact @Int.dvd_of_emod_eq_zero (radix ^ cutoff) (differenceApprox radix) packed_coefficients
  have hr : 0 < radix := by
    unfold radix
    exact pow_pos (by decide) _
  have h := polynomial_coeff_eq_zero_of_eval_dvd radix hr cutoff
    (differenceApprox (Polynomial.X : Polynomial ℤ)) hd differenceApprox_bdd n hn
  have hf : f Polynomial.X = 𝐗 := by
    simp only [f, RingHom.comp_apply, Polynomial.coeToPowerSeries.ringHom_apply,
      Polynomial.coe_X, PowerSeries.map_X]
  have hm := map_differenceApprox f Polynomial.X
  rw [hf] at hm
  rw [← hm]
  simp only [f, RingHom.comp_apply, Polynomial.coeToPowerSeries.ringHom_apply,
    PowerSeries.coeff_map, Polynomial.coeff_coe, h, map_zero]

private noncomputable def truncIdeal : Ideal (PowerSeries ℂ) := Ideal.span {𝐗 ^ cutoff}

private lemma trunc_eq {p q : PowerSeries ℂ} :
    Ideal.Quotient.mk truncIdeal p = Ideal.Quotient.mk truncIdeal q ↔
      ∀ n < cutoff, p.coeff n = q.coeff n := by
  rw [Ideal.Quotient.eq, truncIdeal, Ideal.mem_span_singleton, PowerSeries.X_pow_dvd_iff]
  simp only [map_sub, sub_eq_zero]

private lemma cubic_dvd :
    𝐗 ^ cutoff ∣ cubic (etaSeries aExp) (etaSeries bExp) (etaSeries cExp) := by
  rw [← Ideal.mem_span_singleton]
  change cubic (etaSeries aExp) (etaSeries bExp) (etaSeries cExp) ∈ truncIdeal
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  have hA (i : Fin 12) :
      Ideal.Quotient.mk truncIdeal (eulerApprox 𝐗 (level i)) =
        Ideal.Quotient.mk truncIdeal (eulerSeries i) :=
    trunc_eq.mpr fun _ hn => eulerApprox_coeff i hn
  have hZ : Ideal.Quotient.mk truncIdeal (differenceApprox 𝐗) = 0 := by
    rw [← map_zero (Ideal.Quotient.mk truncIdeal)]
    exact trunc_eq.mpr fun n hn => by simpa using differenceApprox_zero n hn
  have h (r : Fin 12 → ℕ) (m : ℕ) (hm : (∑ i, level i * r i) / 24 = m) :
      Ideal.Quotient.mk truncIdeal (approx 𝐗 m r) =
        Ideal.Quotient.mk truncIdeal (etaSeries r) := by
    simp only [approx, productFactors, etaSeries, hm, map_mul, map_prod, map_pow, hA]
  simpa only [differenceApprox, cubic, map_sub, map_mul, map_pow,
    h aExp 1 (by decide), h bExp 2 (by decide), h cExp 4 (by decide)] using hZ

-- The product over sign choices only involves squares of the three eta products.
private def conjugates {R : Type*} [CommRing R] (a b c : R) : R :=
  cubic a b c * (cubic (-a) b c * (cubic a b (-c) * cubic (-a) b (-c)))

private noncomputable def differenceForm : ModularForm (CongruenceSubgroup.Gamma0 60) 24 :=
  let u : ModularForm (CongruenceSubgroup.Gamma0 60) 12 :=
    ((bForm.mul bForm).mul bForm).mcast (by norm_num) rfl +
      (4 : ℂ) • ((aForm.mul bForm).mul cForm).mcast (by norm_num) rfl -
      ((aForm.mul aForm).mul cForm).mcast (by norm_num) rfl -
      (16 : ℂ) • ((aForm.mul cForm).mul cForm).mcast (by norm_num) rfl
  let v : ModularForm (CongruenceSubgroup.Gamma0 60) 8 :=
    (bForm.mul bForm).mcast (by norm_num) rfl +
      (2 : ℂ) • (aForm.mul cForm).mcast (by norm_num) rfl
  (u.mul u).mcast (by norm_num) rfl -
    (16 : ℂ) • ((aForm.mul cForm).mul (v.mul v)).mcast (by norm_num) rfl

private lemma difference_apply (z : ℍ) :
    differenceForm z = conjugates (etaPowers aExp z) (etaPowers bExp z) (etaPowers cExp z) := by
  have ha : aForm z = etaPowers aExp z * etaPowers aExp z :=
    (congrFun (etaPowers_sq aExp) z).symm
  have hb : bForm z = etaPowers bExp z * etaPowers bExp z :=
    (congrFun (etaPowers_sq bExp) z).symm
  have hc : cForm z = etaPowers cExp z * etaPowers cExp z :=
    (congrFun (etaPowers_sq cExp) z).symm
  simp only [differenceForm, ModularForm.mcast_apply, FunLike.coe_sub, FunLike.coe_add,
    ModularForm.coe_mul,
    FunLike.coe_smul, Pi.sub_apply, Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul,
    ha, hb, hc, conjugates, cubic]
  ring

private lemma HasQSeries.neg {P : PowerSeries ℂ} {F : ℍ → ℂ} (hp : HasQSeries P F) :
    HasQSeries (-P) (-F) := fun z => by simpa using (hp z).neg

private lemma cubic_spec {a b c : PowerSeries ℂ} {f g h : ℍ → ℂ}
    (ha : HasQSeries a f) (hb : HasQSeries b g) (hc : HasQSeries c h) :
    HasQSeries (cubic a b c) (fun z => cubic (f z) (g z) (h z)) := by
  have hh := (((hb.pow 3).sub ((ha.pow 2).mul hc)).sub
    (((ha.mul hb).mul hc).smul 2)).sub ((ha.mul (hc.pow 2)).smul 4)
  intro z
  simpa [cubic] using hh z

private noncomputable def series : PowerSeries ℂ :=
  conjugates (etaSeries aExp) (etaSeries bExp) (etaSeries cExp)

private lemma differenceSeries_spec : HasQSeries series differenceForm := by
  have ha := etaSeries_spec aExp (by decide)
  have hb := etaSeries_spec bExp (by decide)
  have hc := etaSeries_spec cExp (by decide)
  intro z
  rw [difference_apply]
  exact ((cubic_spec ha hb hc).mul ((cubic_spec ha.neg hb hc).mul
    ((cubic_spec ha hb hc.neg).mul (cubic_spec ha.neg hb hc.neg)))) z

private lemma period_one : (1 : ℝ) ∈
    (CongruenceSubgroup.Gamma0 60 : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by
  simp [CongruenceSubgroup.strictPeriods_Gamma0]

private lemma differenceForm_zero : differenceForm = 0 := by
  apply ModularForm.sturm_bound_Gamma0 60
  intro n hn
  have hi : (24 * ((CongruenceSubgroup.Gamma0 60).index : ℤ)).toNat ≤ 3456 := by
    have hh : ((CongruenceSubgroup.Gamma0 60).index : ℤ) ≤ 144 := by exact_mod_cast index_bound
    omega
  have hn' : n < 289 := by omega
  rw [← ModularFormClass.qExpansion_coeff_unique one_pos period_one
    (fun z => by simpa only [smul_eq_mul] using differenceSeries_spec z) n]
  exact (PowerSeries.X_pow_dvd_iff.mp (dvd_mul_of_dvd_left cubic_dvd _)) n hn'

private lemma series_zero : series = 0 := by
  apply PowerSeries.ext
  intro n
  have he := ModularFormClass.qExpansion_coeff_unique (f := differenceForm)
    (c := fun m => series.coeff m) one_pos period_one
    (fun z => by simpa only [smul_eq_mul] using differenceSeries_spec z) n
  rw [he]
  simp [differenceForm_zero, qExpansion_zero]

private lemma factor_series (r : Fin 12 → ℕ) (m : ℕ) (hm : (∑ i, level i * r i) / 24 = m) :
    ∃ p : PowerSeries ℂ, etaSeries r = 𝐗 ^ m * p ∧ p.constantCoeff = 1 := by
  unfold etaSeries
  rw [hm]
  refine ⟨_, rfl, ?_⟩
  have he : (PowerSeries.pentagonalSeries ℂ).constantCoeff = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    rw [← show pentagonal 0 = 0 by norm_num [pentagonal_def],
      PowerSeries.coeff_pentagonalSeries_pentagonal]
    simp
  simp [eulerSeries, he]

-- Changing the sign of c gives leading coefficient 2 at degree six.
private lemma flip_c (a b c : PowerSeries ℂ) (ha : a.constantCoeff = 1 ∨ a.constantCoeff = -1)
    (hb : b.constantCoeff = 1) (hc : c.constantCoeff = 1) :
    cubic (𝐗 ^ 1 * a) (𝐗 ^ 2 * b) (-(𝐗 ^ 4 * c)) ≠ 0 := by
  rw [show cubic (𝐗 ^ 1 * a) (𝐗 ^ 2 * b) (-(𝐗 ^ 4 * c)) =
    𝐗 ^ 6 * (b ^ 3 + a ^ 2 * c + 2 * 𝐗 * a * b * c - 4 * 𝐗 ^ 3 * a * c ^ 2) by
      unfold cubic
      ring]
  apply mul_ne_zero (pow_ne_zero _ PowerSeries.X_ne_zero)
  intro h
  have he := congrArg (PowerSeries.constantCoeff (R := ℂ)) h
  rcases ha with ha | ha <;> norm_num [ha, hb, hc] at he

private lemma series_identity : cubic (etaSeries aExp) (etaSeries bExp) (etaSeries cExp) = 0 := by
  obtain ⟨a, ea, ha⟩ := factor_series aExp 1 (by decide)
  obtain ⟨b, eb, hb⟩ := factor_series bExp 2 (by decide)
  obtain ⟨c, ec, hc⟩ := factor_series cExp 4 (by decide)
  have h := series_zero
  unfold series conjugates at h
  rcases mul_eq_zero.mp h with h | h
  · exact h
  rw [ea, eb, ec] at h
  rcases mul_eq_zero.mp h with h | h
  · have hd := cubic_dvd
    rw [ea, eb, ec] at hd
    have hd' : 𝐗 ^ cutoff ∣ 𝐗 ^ 7 * (4 * a * b * c + 8 * 𝐗 ^ 2 * a * c ^ 2) := by
      rw [show 𝐗 ^ 7 * (4 * a * b * c + 8 * 𝐗 ^ 2 * a * c ^ 2) =
          cubic (-(𝐗 ^ 1 * a)) (𝐗 ^ 2 * b) (𝐗 ^ 4 * c) -
          cubic (𝐗 ^ 1 * a) (𝐗 ^ 2 * b) (𝐗 ^ 4 * c) by unfold cubic; ring, h]
      exact dvd_sub (dvd_zero _) hd
    have he := PowerSeries.X_pow_dvd_iff.mp hd' 7 (by decide)
    rw [PowerSeries.coeff_X_pow_mul'] at he
    norm_num [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_ofNat, ha, hb, hc] at he
  · rcases mul_eq_zero.mp h with h | h
    · exact (flip_c a b c (.inl ha) hb hc h).elim
    · rw [← mul_neg] at h
      exact (flip_c (-a) b c (.inr (by simp [ha])) hb hc h).elim

private lemma modular_identity (z : ℍ) :
    cubic (etaPowers aExp z) (etaPowers bExp z) (etaPowers cExp z) = 0 := by
  have h := cubic_spec (etaSeries_spec aExp (by decide)) (etaSeries_spec bExp (by decide))
    (etaSeries_spec cExp (by decide)) z
  rw [series_identity] at h
  simpa using h.tsum_eq.symm

private lemma raw_ne_zero (q : ℂ) (hq : ‖q‖ < 1) : 𝔣 q ≠ 0 :=
  euler_eq_raw q hq ▸ euler_ne_zero q hq

private lemma norm_pow_lt_one {q : ℂ} (hq : ‖q‖ < 1) {n : ℕ} (hn : n ≠ 0) :
    ‖q ^ n‖ < 1 := by
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg _) hq hn

private lemma etaPowers_at (s : Fin 12 → ℕ) (hs : 24 ∣ ∑ i, level i * s i)
    (z : ℍ) {q : ℂ} (hQ : 𝕢 (z : ℂ) = q) (hq : ‖q‖ < 1) :
    etaPowers s z = q ^ ((∑ i, level i * s i) / 24) * ∏ i, (𝔣 (q ^ level i)) ^ s i := by
  rw [etaPowers_eq s hs z, hQ]
  simp_rw [euler_eq_raw _ (norm_pow_lt_one hq (level_pos _).ne')]

open QPochhammer

private lemma neg_product (x : ℂ) (hx : ‖x‖ < 1) :
    𝔣 (-x) * 𝔣 x * 𝔣 (x ^ 4) = 𝔣 (x ^ 2) ^ 3 := by
  have h : ‖-x‖ < 1 := by simpa using hx
  have hs : 𝔣 (-x) = qPochhammerInfRaw (-x) (x ^ 2) * 𝔣 (x ^ 2) := by
    have h₂ := norm_pow_lt_one hx two_ne_zero
    have he := hasProd_qPochhammerInf (-x) (x ^ 2) h₂
    have ho := hasProd_qPochhammerInf (x ^ 2) (x ^ 2) h₂
    apply (hasProd_qPochhammerInf (-x) (-x) h).unique
    apply HasProd.even_mul_odd
    · exact he.congr_fun fun n => by simp [pow_mul]
    · exact ho.congr_fun fun n => by simp [pow_succ, pow_mul]; ring
  rw [hs, (ramanujan_psi_f_chi_eq_qPochhammer x hx).2.2.1]
  field_simp [raw_ne_zero x hx, raw_ne_zero _ (norm_pow_lt_one hx (by decide : 4 ≠ 0))]

private lemma product_identity (q : ℂ) (hq : ‖q‖ < 1) (h0 : q ≠ 0) :
    cubic (q * 𝔣 q * 𝔣 (q ^ 3) * 𝔣 (q ^ 5) * 𝔣 (q ^ 15))
      (q ^ 2 * 𝔣 (q ^ 2) * 𝔣 (q ^ 6) * 𝔣 (q ^ 10) * 𝔣 (q ^ 30))
      (q ^ 4 * 𝔣 (q ^ 4) * 𝔣 (q ^ 12) * 𝔣 (q ^ 20) * 𝔣 (q ^ 60)) = 0 := by
  let z : ℍ := ⟨Function.Periodic.invQParam 1 q,
    Function.Periodic.im_invQParam_pos_of_norm_lt_one one_pos hq h0⟩
  have hz : 𝕢 (z : ℂ) = q := Function.Periodic.qParam_right_inv one_ne_zero h0
  have h := modular_identity z
  rw [etaPowers_at aExp (by decide) z hz hq, etaPowers_at bExp (by decide) z hz hq,
    etaPowers_at cExp (by decide) z hz hq,
    show (∑ i, level i * aExp i) / 24 = 1 by decide,
    show (∑ i, level i * bExp i) / 24 = 2 by decide,
    show (∑ i, level i * cExp i) / 24 = 4 by decide] at h
  simpa [aExp, bExp, cExp, level, Fin.prod_univ_succ, mul_assoc] using h

end Helpers

/-- **A product identity for Ramanujan's $f(q)f(q^3)f(q^5)f(q^{15})$.** Let $q$ be a complex
number with $|q| < 1$. Write $f_k = \prod_{m \ge 1} (1 - q^{km})$, and let
$f(x) = \prod_{m \ge 1} (1 - (-x)^m) = (-x; -x)_\infty$ be Ramanujan's function. Then
$$
q f(q) f(q^3) f(q^5) f(q^{15}) = q f_1 f_3 f_5 f_{15} + 2q^2 f_2 f_6 f_{10} f_{30} +
4q^4 f_4 f_{12} f_{20} f_{60}.
$$

Source: K. R. Vasuki and P. Nagendra, *On Certain Quaternary Quadratic Forms*, INTEGERS 25
(2025), Article A24, Lemma 4.3. -/
public theorem q_mul_ramanujanF_one_three_five_fifteen (q : ℂ) (hq : ‖q‖ < 1) :
    q * 𝔣 (-q) * 𝔣 (-q ^ 3) * 𝔣 (-q ^ 5) * 𝔣 (-q ^ 15) =
      q * 𝔣 q * 𝔣 (q ^ 3) * 𝔣 (q ^ 5) * 𝔣 (q ^ 15)
        + 2 * q ^ 2 * 𝔣 (q ^ 2) * 𝔣 (q ^ 6) * 𝔣 (q ^ 10) * 𝔣 (q ^ 30)
        + 4 * q ^ 4 * 𝔣 (q ^ 4) * 𝔣 (q ^ 12) * 𝔣 (q ^ 20) * 𝔣 (q ^ 60)
    := by
  by_cases h0 : q = 0
  · simp [h0]
  let a := q * 𝔣 q * 𝔣 (q ^ 3) * 𝔣 (q ^ 5) * 𝔣 (q ^ 15)
  let b := q ^ 2 * 𝔣 (q ^ 2) * 𝔣 (q ^ 6) * 𝔣 (q ^ 10) * 𝔣 (q ^ 30)
  let c := q ^ 4 * 𝔣 (q ^ 4) * 𝔣 (q ^ 12) * 𝔣 (q ^ 20) * 𝔣 (q ^ 60)
  have hn (m : ℕ) (hm : m ≠ 0) : 𝔣 (q ^ m) ≠ 0 :=
    raw_ne_zero _ (norm_pow_lt_one hq hm)
  have ha : a ≠ 0 := by
    unfold a
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h0 (raw_ne_zero q hq))
      (hn 3 (by decide))) (hn 5 (by decide))) (hn 15 (by decide))
  have hc : c ≠ 0 := by
    unfold c
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ h0)
      (hn 4 (by decide))) (hn 12 (by decide))) (hn 20 (by decide))) (hn 60 (by decide))
  have he : q * 𝔣 (-q) * 𝔣 (-q ^ 3) * 𝔣 (-q ^ 5) * 𝔣 (-q ^ 15) * (a * c) = b ^ 3 := by
    have h3 := neg_product _ (norm_pow_lt_one hq (by decide : 3 ≠ 0))
    have h5 := neg_product _ (norm_pow_lt_one hq (by decide : 5 ≠ 0))
    have h15 := neg_product _ (norm_pow_lt_one hq (by decide : 15 ≠ 0))
    simp only [← pow_mul, Nat.reduceMul] at h3 h5 h15
    have h := congrArg (fun x : ℂ => q ^ 6 * x)
      (congrArg₂ (· * ·) (congrArg₂ (· * ·) (neg_product q hq) h3)
        (congrArg₂ (· * ·) h5 h15))
    unfold a b c
    convert h using 1 <;> ring
  have hd : cubic a b c = 0 := product_identity q hq h0
  apply mul_right_cancel₀ (mul_ne_zero ha hc)
  rw [he]
  suffices b ^ 3 = (a + 2 * b + 4 * c) * (a * c) by
    simpa only [a, b, c, mul_assoc] using this
  unfold cubic at hd
  linear_combination hd

end

end MetaMathlibExt
