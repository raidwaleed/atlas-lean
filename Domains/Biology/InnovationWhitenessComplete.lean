/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Sequence.KalmanFilter
public import MathlibExt.Probability.Distributions.ChiSquareCriticalValue
public import Mathlib.Probability.HasLaw
public import Mathlib.Analysis.Matrix.Order
import MathlibExt.Probability.Distributions.CochranTheorem
import MathlibExt.Probability.Distributions.GaussianConditioning
import Mathlib.Probability.Independence.Integration

@[expose] public section

namespace WantedExt.Biology.InnovationWhitenessWanted

open MeasureTheory ProbabilityTheory Matrix WithLp MetaMathlibExt
open Cslib.MachineLearning.Sequence.KalmanFilter
open scoped MatrixOrder Matrix.Norms.L2Operator RealInnerProductSpace

section Helpers

private lemma toEuclideanLin_apply' {α β : Type*} [Fintype β] [DecidableEq β]
    (A : Matrix α β ℝ) (x : EuclideanSpace ℝ β) (i : α) :
    toEuclideanLin A x i = ∑ j : β, A i j * x j := by
  simp [Matrix.toEuclideanLin, Matrix.mulVec, dotProduct]

private lemma toEuclideanLin_one' {α : Type*} [Fintype α] [DecidableEq α]
    (x : EuclideanSpace ℝ α) :
    toEuclideanLin (1 : Matrix α α ℝ) x = x := by
  ext i
  simp

private lemma toEuclideanLin_mul' {α β γ : Type*} [Fintype β] [DecidableEq β]
    [Fintype γ] [DecidableEq γ]
    (A : Matrix α β ℝ) (B : Matrix β γ ℝ) (x : EuclideanSpace ℝ γ) :
    toEuclideanLin (A * B) x = toEuclideanLin A (toEuclideanLin B x) := by
  ext i
  simp only [toEuclideanLin_apply', Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

private lemma posDef_inv_sqrt_transpose {m : ℕ} {S : Matrix (Fin m) (Fin m) ℝ} (hS : S.PosDef) :
    ((CFC.sqrt S)⁻¹)ᵀ = (CFC.sqrt S)⁻¹ := by
  rw [hS.posSemidef.inv_sqrt]
  have hH : (CFC.sqrt S⁻¹).IsHermitian := (CFC.sqrt_nonneg S⁻¹).posSemidef.isHermitian
  simpa [conjTranspose_eq_transpose_of_trivial] using hH.eq

private lemma posDef_inv_sqrt_mul_mul_inv_sqrt {m : ℕ} {S : Matrix (Fin m) (Fin m) ℝ}
    (hS : S.PosDef) :
    (CFC.sqrt S)⁻¹ * S * (CFC.sqrt S)⁻¹ = 1 := by
  have hsqrt_sq : CFC.sqrt S * CFC.sqrt S = S := CFC.sqrt_mul_sqrt_self S hS.posSemidef.nonneg
  have hunit : IsUnit (CFC.sqrt S).det := by
    have hdet : (CFC.sqrt S).det ^ 2 = S.det := by
      rw [sq, ← Matrix.det_mul, hsqrt_sq]
    have hne : (CFC.sqrt S).det ≠ 0 := by
      intro h0
      rw [h0, zero_pow two_ne_zero] at hdet
      exact hS.det_pos.ne' hdet.symm
    exact isUnit_iff_ne_zero.mpr hne
  calc (CFC.sqrt S)⁻¹ * S * (CFC.sqrt S)⁻¹
      = (CFC.sqrt S)⁻¹ * (CFC.sqrt S * CFC.sqrt S) * (CFC.sqrt S)⁻¹ := by rw [hsqrt_sq]
    _ = ((CFC.sqrt S)⁻¹ * CFC.sqrt S) * (CFC.sqrt S * (CFC.sqrt S)⁻¹) := by
        simp only [Matrix.mul_assoc]
    _ = 1 * 1 := by
        rw [Matrix.nonsing_inv_mul _ hunit, Matrix.mul_nonsing_inv _ hunit]
    _ = 1 := Matrix.mul_one 1

private noncomputable def detCov {n m : ℕ} (H : ℕ → Matrix (Fin m) (Fin n) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (P₀ : Matrix (Fin n) (Fin n) ℝ) :
    ℕ → Matrix (Fin n) (Fin n) ℝ
  | 0 => P₀
  | k + 1 =>
    let P := detCov H R P₀ k
    let S := H k * P * (H k)ᵀ + R
    let K := P * (H k)ᵀ * S⁻¹
    (1 - K * H k) * P

private noncomputable def detInnovCov {n m : ℕ} (H : ℕ → Matrix (Fin m) (Fin n) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (P₀ : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    Matrix (Fin m) (Fin m) ℝ :=
  H k * detCov H R P₀ k * (H k)ᵀ + R

private noncomputable def detGain {n m : ℕ} (H : ℕ → Matrix (Fin m) (Fin n) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (P₀ : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    Matrix (Fin n) (Fin m) ℝ :=
  detCov H R P₀ k * (H k)ᵀ * (detInnovCov H R P₀ k)⁻¹

private lemma predictedBelief_cov_eq_detCov {n m : ℕ} (H : ℕ → Matrix (Fin m) (Fin n) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (P₀ : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) (ζ : Fin k → EuclideanSpace ℝ (Fin m)) :
    (predictedBelief (fun _ => (1 : Matrix (Fin n) (Fin n) ℝ))
      (fun _ => (0 : Matrix (Fin n) (Fin n) ℝ)) (fun _ => 0)
      (fun j => (H j)ᵀ) (fun _ => R) ⟨x₀, P₀⟩ k ζ).cov = detCov H R P₀ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [predictedBelief, predict, update, gain, detCov, Matrix.transpose_transpose,
      Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero,
      add_zero]
    rw [ih (Fin.init ζ)]

private lemma detCov_posSemidef {n m : ℕ} (H : ℕ → Matrix (Fin m) (Fin n) ℝ)
    {R : Matrix (Fin m) (Fin m) ℝ} (hR : R.PosDef)
    {P₀ : Matrix (Fin n) (Fin n) ℝ} (hP₀ : P₀.PosSemidef) (k : ℕ) :
    (detCov H R P₀ k).PosSemidef := by
  induction k with
  | zero => exact hP₀
  | succ k ih =>
    have hb : (Belief.mk (0 : EuclideanSpace ℝ (Fin n)) (detCov H R P₀ k)).Valid := ih
    have hu := update_valid (H k) (0 : EuclideanSpace ℝ (Fin m)) hb hR
    simpa [Belief.Valid, update, gain, detCov] using hu

private lemma detInnovCov_posDef {n m : ℕ} (H : ℕ → Matrix (Fin m) (Fin n) ℝ)
    {R : Matrix (Fin m) (Fin m) ℝ} (hR : R.PosDef)
    {P₀ : Matrix (Fin n) (Fin n) ℝ} (hP₀ : P₀.PosSemidef) (k : ℕ) :
    (detInnovCov H R P₀ k).PosDef := by
  have hP := detCov_posSemidef H hR hP₀ k
  have hHPH : (H k * detCov H R P₀ k * (H k)ᵀ).PosSemidef := by
    simpa [conjTranspose_eq_transpose_of_trivial] using hP.mul_mul_conjTranspose_same (H k)
  rw [detInnovCov, Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨hHPH.1.add hR.1, fun x hx => ?_⟩
  have h1 : 0 ≤ star x ⬝ᵥ (H k * detCov H R P₀ k * (H k)ᵀ).mulVec x :=
    (Matrix.posSemidef_iff_dotProduct_mulVec.mp hHPH).2 x
  have h2 : 0 < star x ⬝ᵥ R.mulVec x :=
    (Matrix.posDef_iff_dotProduct_mulVec.mp hR).2 hx
  simpa [Matrix.add_mulVec, dotProduct_add] using add_pos_of_nonneg_of_pos h1 h2

private lemma detGain_mul_detInnovCov {n m : ℕ} (H : ℕ → Matrix (Fin m) (Fin n) ℝ)
    {R : Matrix (Fin m) (Fin m) ℝ} (hR : R.PosDef)
    {P₀ : Matrix (Fin n) (Fin n) ℝ} (hP₀ : P₀.PosSemidef) (k : ℕ) :
    detGain H R P₀ k * detInnovCov H R P₀ k = detCov H R P₀ k * (H k)ᵀ := by
  have hS := detInnovCov_posDef H hR hP₀ k
  have hunit : IsUnit (detInnovCov H R P₀ k).det := isUnit_iff_ne_zero.mpr hS.det_pos.ne'
  simp only [detGain, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hunit, Matrix.mul_one]

private noncomputable def selInit (n m N : ℕ) :
    Matrix (Fin n) (Fin n ⊕ (Fin N × Fin m)) ℝ :=
  Matrix.of fun i a =>
    match a with
    | Sum.inl j => if i = j then 1 else 0
    | Sum.inr _ => 0

private noncomputable def selNoise (n m N : ℕ) (k : Fin N) :
    Matrix (Fin m) (Fin n ⊕ (Fin N × Fin m)) ℝ :=
  Matrix.of fun r a =>
    match a with
    | Sum.inl _ => 0
    | Sum.inr p => if p = (k, r) then 1 else 0

private noncomputable def errMat {n m N : ℕ} (H : ℕ → Matrix (Fin m) (Fin n) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (P₀ : Matrix (Fin n) (Fin n) ℝ) :
    (k : ℕ) → Matrix (Fin n) (Fin n ⊕ (Fin N × Fin m)) ℝ
  | 0 => selInit n m N
  | k + 1 =>
    if hk : k < N then
      (1 - detGain H R P₀ k * H k) * errMat H R P₀ k -
        detGain H R P₀ k * selNoise n m N ⟨k, hk⟩
    else 0

private noncomputable def innovMat {n m N : ℕ} (H : ℕ → Matrix (Fin m) (Fin n) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (P₀ : Matrix (Fin n) (Fin n) ℝ) (k : Fin N) :
    Matrix (Fin m) (Fin n ⊕ (Fin N × Fin m)) ℝ :=
  H k * errMat H R P₀ k + selNoise n m N k

private noncomputable def blockCov {n m N : ℕ}
    (P₀ : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) :
    Matrix (Fin n ⊕ (Fin N × Fin m)) (Fin n ⊕ (Fin N × Fin m)) ℝ :=
  Matrix.of fun a b =>
    match a, b with
    | Sum.inl i, Sum.inl j => P₀ i j
    | Sum.inr (k, r), Sum.inr (l, s) => if k = l then R r s else 0
    | _, _ => 0

private lemma blockCov_transpose {n m N : ℕ}
    {P₀ : Matrix (Fin n) (Fin n) ℝ} (hP₀ : P₀.PosSemidef)
    {R : Matrix (Fin m) (Fin m) ℝ} (hR : R.PosDef) :
    (blockCov (N := N) P₀ R)ᵀ = blockCov (N := N) P₀ R := by
  ext a b
  cases a with
  | inl i =>
    cases b with
    | inl j =>
      simpa [blockCov, conjTranspose_apply] using congrFun (congrFun hP₀.isHermitian.eq i) j
    | inr p => simp [blockCov]
  | inr p =>
    cases b with
    | inl j => simp [blockCov]
    | inr q =>
      rcases p with ⟨k, r⟩
      rcases q with ⟨l, s⟩
      by_cases hkl : k = l
      · subst hkl
        simpa [blockCov, conjTranspose_apply] using
          congrFun (congrFun hR.posSemidef.isHermitian.eq r) s
      · simp [blockCov, hkl, Ne.symm hkl]

private lemma blockCov_posSemidef {n m N : ℕ}
    {P₀ : Matrix (Fin n) (Fin n) ℝ} (hP₀ : P₀.PosSemidef)
    {R : Matrix (Fin m) (Fin m) ℝ} (hR : R.PosDef) :
    (blockCov (N := N) P₀ R).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x => ?_⟩
  · simpa [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial] using
      blockCov_transpose (N := N) hP₀ hR
  · have hquad : star x ⬝ᵥ (blockCov (N := N) P₀ R).mulVec x =
        star (fun i => x (Sum.inl i)) ⬝ᵥ P₀.mulVec (fun i => x (Sum.inl i)) +
          ∑ k : Fin N, star (fun r => x (Sum.inr (k, r))) ⬝ᵥ
            R.mulVec (fun r => x (Sum.inr (k, r))) := by
      simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Fintype.sum_prod_type,
        blockCov, Matrix.of_apply, Pi.star_apply, star_trivial]
      congr 1
      · refine Finset.sum_congr rfl fun i _ => ?_
        congr 1
        simp only [zero_mul, Finset.sum_const_zero, add_zero]
      · refine Finset.sum_congr rfl fun k _ => ?_
        refine Finset.sum_congr rfl fun r _ => ?_
        congr 1
        simp only [zero_mul, Finset.sum_const_zero, zero_add]
        rw [Finset.sum_eq_single k]
        · simp
        · intro l _ hlk
          simp [Ne.symm hlk]
        · intro hk; exact absurd (Finset.mem_univ k) hk
    rw [hquad]
    exact add_nonneg ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hP₀).2 _)
      (Finset.sum_nonneg fun k _ => (Matrix.posSemidef_iff_dotProduct_mulVec.mp hR.posSemidef).2 _)

private lemma errMat_inr_eq_zero {n m N : ℕ} (H : ℕ → Matrix (Fin m) (Fin n) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (P₀ : Matrix (Fin n) (Fin n) ℝ)
    (k : ℕ) (j : Fin N) (hjk : k ≤ j.1) (i : Fin n) (r : Fin m) :
    errMat (N := N) H R P₀ k i (Sum.inr (j, r)) = 0 := by
  induction k generalizing i with
  | zero => simp [errMat, selInit]
  | succ k ih =>
    have hk : k < N := lt_of_lt_of_le (Nat.lt_succ_self k) (le_trans hjk j.2.le)
    simp only [errMat, dite_eq_left hk, Matrix.sub_apply, Matrix.mul_apply, selNoise,
      Matrix.of_apply]
    have h1 : ∀ a : Fin n, errMat (N := N) H R P₀ k a (Sum.inr (j, r)) = 0 :=
      fun a => ih (le_trans (Nat.le_succ k) hjk) a
    have hne : j ≠ ⟨k, hk⟩ := fun h => by
      have hv : j.1 = k := congrArg Fin.val h
      omega
    simp [h1, hne]

private lemma selInit_mul_blockCov_mul_selInit_transpose {n m N : ℕ}
    (P₀ : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) :
    selInit n m N * blockCov (N := N) P₀ R * (selInit n m N)ᵀ = P₀ := by
  ext i j
  simp [Matrix.mul_apply, selInit, blockCov, Fintype.sum_sum_type]

private lemma blockCov_mul_selNoise_transpose_apply {n m N : ℕ}
    (P₀ : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) (j : Fin N)
    (a : Fin n ⊕ (Fin N × Fin m)) (s : Fin m) :
    (blockCov (N := N) P₀ R * (selNoise n m N j)ᵀ) a s =
      blockCov (N := N) P₀ R a (Sum.inr (j, s)) := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, selNoise, Matrix.of_apply,
    Fintype.sum_sum_type, Fintype.sum_prod_type, mul_zero, Finset.sum_const_zero, zero_add]
  rw [Finset.sum_eq_single j]
  · simp
  · intro l _ hlj
    simp [hlj]
  · intro hj; exact absurd (Finset.mem_univ j) hj

private lemma selNoise_mul_blockCov_mul_selNoise_transpose {n m N : ℕ}
    (P₀ : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) (k l : Fin N) :
    selNoise n m N k * blockCov (N := N) P₀ R * (selNoise n m N l)ᵀ =
      if k = l then R else 0 := by
  rw [Matrix.mul_assoc]
  ext r s
  simp only [Matrix.mul_apply, selNoise, blockCov,
    Matrix.of_apply, Fintype.sum_sum_type, Fintype.sum_prod_type, zero_mul,
    Finset.sum_const_zero, zero_add]
  rw [Finset.sum_eq_single k]
  · simp only [Prod.mk.injEq, true_and, ite_mul, one_mul, zero_mul]
    by_cases hkl : k = l
    · subst hkl; simp
    · simp [hkl]
  · intro a _ hak
    simp [hak]
  · intro hk; exact absurd (Finset.mem_univ k) hk

private lemma errMat_mul_blockCov_mul_selNoise_transpose {n m N : ℕ}
    (H : ℕ → Matrix (Fin m) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (P₀ : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) (j : Fin N) (hjk : k ≤ j.1) :
    errMat (N := N) H R P₀ k * blockCov (N := N) P₀ R * (selNoise n m N j)ᵀ = 0 := by
  rw [Matrix.mul_assoc]
  ext i s
  rw [Matrix.mul_apply]
  simp only [Matrix.zero_apply]
  simp_rw [blockCov_mul_selNoise_transpose_apply]
  simp only [blockCov, Matrix.of_apply, Fintype.sum_sum_type, Fintype.sum_prod_type, mul_zero,
    Finset.sum_const_zero, zero_add]
  rw [Finset.sum_eq_single j]
  · simp [errMat_inr_eq_zero (N := N) H R P₀ k j hjk]
  · intro l _ hlj
    simp [hlj]
  · intro hj; exact absurd (Finset.mem_univ j) hj

private lemma selNoise_mul_blockCov_mul_errMat_transpose {n m N : ℕ}
    (H : ℕ → Matrix (Fin m) (Fin n) ℝ) {R : Matrix (Fin m) (Fin m) ℝ} (hR : R.PosDef)
    {P₀ : Matrix (Fin n) (Fin n) ℝ} (hP₀ : P₀.PosSemidef) (k : ℕ) (j : Fin N) (hjk : k ≤ j.1) :
    selNoise n m N j * blockCov (N := N) P₀ R * (errMat (N := N) H R P₀ k)ᵀ = 0 := by
  have h := congrArg Matrix.transpose
    (errMat_mul_blockCov_mul_selNoise_transpose (N := N) H R P₀ k j hjk)
  simpa [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc,
    blockCov_transpose (N := N) hP₀ hR] using h

private lemma errMat_mul_blockCov_mul_errMat_transpose {n m N : ℕ}
    (H : ℕ → Matrix (Fin m) (Fin n) ℝ) {R : Matrix (Fin m) (Fin m) ℝ} (hR : R.PosDef)
    {P₀ : Matrix (Fin n) (Fin n) ℝ} (hP₀ : P₀.PosSemidef) (k : ℕ) (hk : k ≤ N) :
    errMat (N := N) H R P₀ k * blockCov (N := N) P₀ R * (errMat (N := N) H R P₀ k)ᵀ =
      detCov H R P₀ k := by
  induction k with
  | zero => exact selInit_mul_blockCov_mul_selInit_transpose P₀ R
  | succ k ih =>
    have hkN : k < N := Nat.lt_of_succ_le hk
    have hD : errMat (N := N) H R P₀ (k + 1) =
        (1 - detGain H R P₀ k * H k) * errMat (N := N) H R P₀ k -
          detGain H R P₀ k * selNoise n m N ⟨k, hkN⟩ := by
      simp [errMat, dite_eq_left hkN]
    let A := 1 - detGain H R P₀ k * H k
    let K := detGain H R P₀ k
    let D := errMat (N := N) H R P₀ k
    let V := selNoise n m N ⟨k, hkN⟩
    let B := blockCov (N := N) P₀ R
    have hDV : D * B * Vᵀ = 0 :=
      errMat_mul_blockCov_mul_selNoise_transpose H R P₀ k ⟨k, hkN⟩ le_rfl
    have hVD : V * B * Dᵀ = 0 :=
      selNoise_mul_blockCov_mul_errMat_transpose H hR hP₀ k ⟨k, hkN⟩ le_rfl
    have hVV : V * B * Vᵀ = R := by
      simpa [V, B] using selNoise_mul_blockCov_mul_selNoise_transpose (N := N) P₀ R
        ⟨k, hkN⟩ ⟨k, hkN⟩
    have hDD : D * B * Dᵀ = detCov H R P₀ k := ih hkN.le
    have hKS : K * detInnovCov H R P₀ k = detCov H R P₀ k * (H k)ᵀ :=
      detGain_mul_detInnovCov H hR hP₀ k
    have hAT : Aᵀ = 1 - (H k)ᵀ * Kᵀ := by
      simp [A, K, Matrix.transpose_sub, Matrix.transpose_mul]
    rw [hD]
    change (A * D - K * V) * B * (A * D - K * V)ᵀ = A * detCov H R P₀ k
    have hexp : (A * D - K * V) * B * (A * D - K * V)ᵀ =
        A * (D * B * Dᵀ) * Aᵀ - A * (D * B * Vᵀ) * Kᵀ -
          K * (V * B * Dᵀ) * Aᵀ + K * (V * B * Vᵀ) * Kᵀ := by
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.transpose_sub, Matrix.transpose_mul,
        Matrix.mul_assoc]
      abel
    rw [hexp, hDD, hDV, hVD, hVV, hAT]
    simp only [Matrix.mul_zero, Matrix.zero_mul, sub_zero, Matrix.mul_sub, Matrix.mul_one]
    have hcancel : A * detCov H R P₀ k * (H k)ᵀ * Kᵀ = K * R * Kᵀ := by
      calc A * detCov H R P₀ k * (H k)ᵀ * Kᵀ
          = (detCov H R P₀ k * (H k)ᵀ - K * (H k * detCov H R P₀ k * (H k)ᵀ)) * Kᵀ := by
            simp only [A, K, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]
        _ = (K * (H k * detCov H R P₀ k * (H k)ᵀ + R) -
              K * (H k * detCov H R P₀ k * (H k)ᵀ)) * Kᵀ := by
            rw [← hKS]; rfl
        _ = K * R * Kᵀ := by
            rw [Matrix.mul_add, add_sub_cancel_left]
    calc A * detCov H R P₀ k - A * detCov H R P₀ k * ((H k)ᵀ * Kᵀ) + K * R * Kᵀ
        = A * detCov H R P₀ k - A * detCov H R P₀ k * (H k)ᵀ * Kᵀ + K * R * Kᵀ := by
          simp only [Matrix.mul_assoc]
      _ = A * detCov H R P₀ k := by
          rw [hcancel, sub_add_cancel]

private lemma errMat_mul_blockCov_mul_innovMat_transpose {n m N : ℕ}
    (H : ℕ → Matrix (Fin m) (Fin n) ℝ) {R : Matrix (Fin m) (Fin m) ℝ} (hR : R.PosDef)
    {P₀ : Matrix (Fin n) (Fin n) ℝ} (hP₀ : P₀.PosSemidef)
    (j : ℕ) (hj : j ≤ N) (k : Fin N) (hkj : k.1 < j) :
    errMat (N := N) H R P₀ j * blockCov (N := N) P₀ R * (innovMat (N := N) H R P₀ k)ᵀ = 0 := by
  induction j with
  | zero => omega
  | succ j ih =>
    have hjN : j < N := Nat.lt_of_succ_le hj
    have hD : errMat (N := N) H R P₀ (j + 1) =
        (1 - detGain H R P₀ j * H j) * errMat (N := N) H R P₀ j -
          detGain H R P₀ j * selNoise n m N ⟨j, hjN⟩ := by
      simp [errMat, dite_eq_left hjN]
    rw [hD]
    by_cases heq : k.1 = j
    · have hk_eq : k = ⟨j, hjN⟩ := Fin.ext heq
      subst hk_eq
      let A := 1 - detGain H R P₀ j * H j
      let K := detGain H R P₀ j
      let D := errMat (N := N) H R P₀ j
      let V := selNoise n m N ⟨j, hjN⟩
      let B := blockCov (N := N) P₀ R
      have hDD : D * B * Dᵀ = detCov H R P₀ j :=
        errMat_mul_blockCov_mul_errMat_transpose H hR hP₀ j hjN.le
      have hDV : D * B * Vᵀ = 0 :=
        errMat_mul_blockCov_mul_selNoise_transpose H R P₀ j ⟨j, hjN⟩ le_rfl
      have hVD : V * B * Dᵀ = 0 :=
        selNoise_mul_blockCov_mul_errMat_transpose H hR hP₀ j ⟨j, hjN⟩ le_rfl
      have hVV : V * B * Vᵀ = R := by
        simpa [V, B] using selNoise_mul_blockCov_mul_selNoise_transpose (N := N) P₀ R
          ⟨j, hjN⟩ ⟨j, hjN⟩
      have hKS : K * detInnovCov H R P₀ j = detCov H R P₀ j * (H j)ᵀ :=
        detGain_mul_detInnovCov H hR hP₀ j
      change (A * D - K * V) * B * (H j * D + V)ᵀ = 0
      have hexp : (A * D - K * V) * B * (H j * D + V)ᵀ =
          A * (D * B * Dᵀ) * (H j)ᵀ + A * (D * B * Vᵀ) -
            K * (V * B * Dᵀ) * (H j)ᵀ - K * (V * B * Vᵀ) := by
        simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.transpose_add, Matrix.transpose_mul,
          Matrix.mul_assoc]
        abel
      rw [hexp, hDD, hDV, hVD, hVV]
      simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, sub_zero]
      calc A * detCov H R P₀ j * (H j)ᵀ - K * R
          = detCov H R P₀ j * (H j)ᵀ - K * (H j * detCov H R P₀ j * (H j)ᵀ + R) := by
            simp only [A, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_assoc]
            abel
        _ = detCov H R P₀ j * (H j)ᵀ - detCov H R P₀ j * (H j)ᵀ := by rw [← hKS]; rfl
        _ = 0 := sub_self _
    · have hlt : k.1 < j := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hkj) heq
      have hIH := ih hjN.le hlt
      have hVD : selNoise n m N ⟨j, hjN⟩ * blockCov (N := N) P₀ R *
          (errMat (N := N) H R P₀ k.1)ᵀ = 0 :=
        selNoise_mul_blockCov_mul_errMat_transpose H hR hP₀ k.1 ⟨j, hjN⟩ hlt.le
      have hVV : selNoise n m N ⟨j, hjN⟩ * blockCov (N := N) P₀ R * (selNoise n m N k)ᵀ = 0 := by
        have hne : (⟨j, hjN⟩ : Fin N) ≠ k := fun h => heq (congrArg Fin.val h).symm
        simpa [hne] using selNoise_mul_blockCov_mul_selNoise_transpose (N := N) P₀ R ⟨j, hjN⟩ k
      have hVI : selNoise n m N ⟨j, hjN⟩ * blockCov (N := N) P₀ R *
          (innovMat (N := N) H R P₀ k)ᵀ = 0 := by
        simp only [innovMat, Matrix.transpose_add, Matrix.transpose_mul, Matrix.mul_add]
        rw [← Matrix.mul_assoc, hVD, Matrix.zero_mul, zero_add, hVV]
      rw [Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_assoc,
        ← Matrix.mul_assoc (errMat (N := N) H R P₀ j), hIH, Matrix.mul_zero, zero_sub,
        Matrix.mul_assoc (detGain H R P₀ j), Matrix.mul_assoc (detGain H R P₀ j),
        hVI, Matrix.mul_zero, neg_zero]

private lemma innovMat_mul_blockCov_mul_innovMat_transpose {n m N : ℕ}
    (H : ℕ → Matrix (Fin m) (Fin n) ℝ) {R : Matrix (Fin m) (Fin m) ℝ} (hR : R.PosDef)
    {P₀ : Matrix (Fin n) (Fin n) ℝ} (hP₀ : P₀.PosSemidef) (j k : Fin N) :
    innovMat (N := N) H R P₀ j * blockCov (N := N) P₀ R * (innovMat (N := N) H R P₀ k)ᵀ =
      if j = k then detInnovCov H R P₀ k else 0 := by
  by_cases hjk : j = k
  · subst hjk
    simp only [↓reduceIte, innovMat, detInnovCov]
    let D := errMat (N := N) H R P₀ j.1
    let V := selNoise n m N j
    let B := blockCov (N := N) P₀ R
    have hDD : D * B * Dᵀ = detCov H R P₀ j.1 :=
      errMat_mul_blockCov_mul_errMat_transpose H hR hP₀ j.1 j.2.le
    have hDV : D * B * Vᵀ = 0 :=
      errMat_mul_blockCov_mul_selNoise_transpose H R P₀ j.1 j le_rfl
    have hVD : V * B * Dᵀ = 0 :=
      selNoise_mul_blockCov_mul_errMat_transpose H hR hP₀ j.1 j le_rfl
    have hVV : V * B * Vᵀ = R := by
      simpa [V, B] using selNoise_mul_blockCov_mul_selNoise_transpose (N := N) P₀ R j j
    change (H j.1 * D + V) * B * (H j.1 * D + V)ᵀ = H j.1 * detCov H R P₀ j.1 * (H j.1)ᵀ + R
    have hexp : (H j.1 * D + V) * B * (H j.1 * D + V)ᵀ =
        H j.1 * (D * B * Dᵀ) * (H j.1)ᵀ + H j.1 * (D * B * Vᵀ) +
          (V * B * Dᵀ) * (H j.1)ᵀ + V * B * Vᵀ := by
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.transpose_add, Matrix.transpose_mul,
        Matrix.mul_assoc]
      abel
    rw [hexp, hDD, hDV, hVD, hVV]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero]
  · simp only [hjk, ↓reduceIte]
    have hlt_or : k.1 < j.1 ∨ j.1 < k.1 :=
      Nat.lt_or_gt.mp (fun h => hjk (Fin.ext h.symm))
    have hcase : ∀ a b : Fin N, b.1 < a.1 →
        innovMat (N := N) H R P₀ a * blockCov (N := N) P₀ R *
          (innovMat (N := N) H R P₀ b)ᵀ = 0 := by
      intro a b hba
      have h1 := errMat_mul_blockCov_mul_innovMat_transpose (N := N) H hR hP₀ a.1 a.2.le b hba
      have hVD := selNoise_mul_blockCov_mul_errMat_transpose (N := N) H hR hP₀ b.1 a hba.le
      have hVV : selNoise n m N a * blockCov (N := N) P₀ R * (selNoise n m N b)ᵀ = 0 := by
        have hne : a ≠ b := fun h => by omega
        simpa [hne] using selNoise_mul_blockCov_mul_selNoise_transpose (N := N) P₀ R a b
      have h2 : selNoise n m N a * blockCov (N := N) P₀ R * (innovMat (N := N) H R P₀ b)ᵀ = 0 := by
        simp only [innovMat, Matrix.transpose_add, Matrix.transpose_mul, Matrix.mul_add]
        rw [← Matrix.mul_assoc, hVD, Matrix.zero_mul, zero_add, hVV]
      change (H a.1 * errMat (N := N) H R P₀ a.1 + selNoise n m N a) *
          blockCov (N := N) P₀ R * (innovMat (N := N) H R P₀ b)ᵀ = 0
      rw [Matrix.add_mul, Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_assoc,
        ← Matrix.mul_assoc (errMat (N := N) H R P₀ a.1), h1, Matrix.mul_zero, zero_add, h2]
    rcases hlt_or with hlt | hgt
    · exact hcase j k hlt
    · have h := congrArg Matrix.transpose (hcase k j hgt)
      simpa [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc,
        blockCov_transpose (N := N) hP₀ hR] using h

private noncomputable def stackedWhiten {n m N : ℕ} (H : ℕ → Matrix (Fin m) (Fin n) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (P₀ : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin N × Fin m) (Fin n ⊕ (Fin N × Fin m)) ℝ :=
  Matrix.of fun p a =>
    ((CFC.sqrt (detInnovCov H R P₀ p.1))⁻¹ * innovMat (N := N) H R P₀ p.1) p.2 a

private lemma stackedWhiten_mul_blockCov_mul_transpose {n m N : ℕ}
    (H : ℕ → Matrix (Fin m) (Fin n) ℝ) {R : Matrix (Fin m) (Fin m) ℝ} (hR : R.PosDef)
    {P₀ : Matrix (Fin n) (Fin n) ℝ} (hP₀ : P₀.PosSemidef) :
    stackedWhiten (N := N) H R P₀ * blockCov (N := N) P₀ R *
      (stackedWhiten (N := N) H R P₀)ᵀ = 1 := by
  ext ⟨j, r⟩ ⟨k, s⟩
  let Wj := (CFC.sqrt (detInnovCov H R P₀ j))⁻¹
  let Wk := (CFC.sqrt (detInnovCov H R P₀ k))⁻¹
  have hEntry : (stackedWhiten (N := N) H R P₀ * blockCov (N := N) P₀ R *
      (stackedWhiten (N := N) H R P₀)ᵀ) (j, r) (k, s) =
      (Wj * (innovMat (N := N) H R P₀ j * blockCov (N := N) P₀ R *
        (innovMat (N := N) H R P₀ k)ᵀ) * Wkᵀ) r s := by
    have hrow : ∀ b, (stackedWhiten (N := N) H R P₀ * blockCov (N := N) P₀ R) (j, r) b =
        (Wj * innovMat (N := N) H R P₀ j * blockCov (N := N) P₀ R) r b := by
      intro b
      simp [Matrix.mul_apply, stackedWhiten, Wj]
    have htot : (stackedWhiten (N := N) H R P₀ * blockCov (N := N) P₀ R *
        (stackedWhiten (N := N) H R P₀)ᵀ) (j, r) (k, s) =
        (Wj * innovMat (N := N) H R P₀ j * blockCov (N := N) P₀ R *
          (Wk * innovMat (N := N) H R P₀ k)ᵀ) r s := by
      rw [Matrix.mul_apply, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [hrow b]
      rfl
    rw [htot, Matrix.transpose_mul]
    simp only [Matrix.mul_assoc]
  rw [hEntry, innovMat_mul_blockCov_mul_innovMat_transpose H hR hP₀ j k]
  by_cases hjk : j = k
  · subst hjk
    have hSj := detInnovCov_posDef H hR hP₀ j
    simp only [↓reduceIte, Wj, Wk, posDef_inv_sqrt_transpose hSj,
      posDef_inv_sqrt_mul_mul_inv_sqrt hSj, Matrix.one_apply, Prod.mk.injEq, true_and]
  · simp [hjk]

private lemma hasLaw_stackedInput {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {n m N : ℕ}
    (t₀ : ℕ) (θ₀ : EuclideanSpace ℝ (Fin n))
    (R : Matrix (Fin m) (Fin m) ℝ) (hR : R.PosDef)
    (v : ℕ → Ω → EuclideanSpace ℝ (Fin m)) (hv : ∀ t, Measurable (v t))
    (hnoise : ∀ t, HasLaw (v t) (multivariateGaussian 0 R) μ)
    (hindNoise : iIndepFun v μ)
    (estimate : Ω → EuclideanSpace ℝ (Fin n)) (hestimate : Measurable estimate)
    (P₀ : Matrix (Fin n) (Fin n) ℝ) (hP₀ : P₀.PosSemidef)
    (hrestart : HasLaw estimate (multivariateGaussian θ₀ P₀) μ)
    (hindRestart : IndepFun estimate (fun ω (k : ℕ) => v (t₀ + k) ω) μ) :
    let Z : Ω → EuclideanSpace ℝ (Fin n ⊕ (Fin N × Fin m)) :=
      fun ω => toLp 2 fun a =>
        match a with
        | Sum.inl i => (θ₀ - estimate ω) i
        | Sum.inr (k, r) => v (t₀ + k) ω r
    HasLaw Z (multivariateGaussian 0 (blockCov (N := N) P₀ R)) μ := by
  intro Z
  have hZ_meas : Measurable Z := by
    have hcoord : Measurable (fun ω (a : Fin n ⊕ (Fin N × Fin m)) =>
        match a with
        | Sum.inl i => (θ₀ - estimate ω) i
        | Sum.inr (k, r) => v (t₀ + k) ω r) := by
      refine measurable_pi_iff.mpr fun a => ?_
      cases a with
      | inl i =>
        have hsub : Measurable (fun ω => θ₀ - estimate ω) := measurable_const.sub hestimate
        exact (EuclideanSpace.proj i).continuous.measurable.comp hsub
      | inr p =>
        exact (EuclideanSpace.proj p.2).continuous.measurable.comp (hv (t₀ + p.1))
    exact (WithLp.measurable_toLp 2 _).comp hcoord
  have hErrLaw : HasLaw (fun ω => θ₀ - estimate ω) (multivariateGaussian 0 P₀) μ := by
    have hNeg : HasLaw (fun ω => toEuclideanLin (-1 : Matrix (Fin n) (Fin n) ℝ) (estimate ω))
        (multivariateGaussian (-θ₀) P₀) μ := by
      refine ⟨(continuous_toEuclideanLin (-1)).measurable.aemeasurable.comp_measurable
        hestimate, ?_⟩
      change μ.map (toEuclideanLin (-1 : Matrix (Fin n) (Fin n) ℝ) ∘ estimate) = _
      rw [← Measure.map_map (continuous_toEuclideanLin (-1)).measurable hestimate,
        hrestart.map_eq, map_toEuclideanLin_multivariateGaussian (-1) θ₀ hP₀]
      simp [Matrix.transpose_neg, Matrix.transpose_one, map_neg]
    have hEq : (fun ω => θ₀ - estimate ω) =
        fun ω => θ₀ + toEuclideanLin (-1 : Matrix (Fin n) (Fin n) ℝ) (estimate ω) := by
      funext ω
      simp [sub_eq_add_neg]
    rw [hEq]
    let negEst : Ω → EuclideanSpace ℝ (Fin n) :=
      fun ω => toEuclideanLin (-1 : Matrix (Fin n) (Fin n) ℝ) (estimate ω)
    have hneg_m : Measurable negEst :=
      (continuous_toEuclideanLin (-1)).measurable.comp hestimate
    have hadd_m : Measurable (fun x : EuclideanSpace ℝ (Fin n) => θ₀ + x) :=
      measurable_const.add measurable_id
    refine ⟨(hadd_m.comp hneg_m).aemeasurable, ?_⟩
    change μ.map ((fun x => θ₀ + x) ∘ negEst) = _
    rw [← Measure.map_map hadd_m hneg_m, hNeg.map_eq, map_add_multivariateGaussian,
      add_neg_cancel]
  refine ⟨hZ_meas.aemeasurable, ?_⟩
  have hB_psd := blockCov_posSemidef (N := N) hP₀ hR
  refine Measure.ext_of_charFun (funext fun t => ?_)
  rw [charFun_apply, integral_map hZ_meas.aemeasurable (by fun_prop),
    charFun_multivariateGaussian hB_psd]
  let tL : EuclideanSpace ℝ (Fin n) := toLp 2 fun i => t (Sum.inl i)
  let tR : Fin N → EuclideanSpace ℝ (Fin m) := fun k => toLp 2 fun r => t (Sum.inr (k, r))
  have hinner : ∀ ω, ⟪Z ω, t⟫ = ⟪tL, θ₀ - estimate ω⟫ + ∑ k : Fin N, ⟪tR k, v (t₀ + k) ω⟫ := by
    intro ω
    rw [real_inner_comm]
    simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply, star_trivial,
      Fintype.sum_sum_type, Fintype.sum_prod_type, Z, tL, tR]
  have hexp : ∀ ω, Complex.exp (⟪Z ω, t⟫ * Complex.I) =
      Complex.exp (⟪tL, θ₀ - estimate ω⟫ * Complex.I) *
        ∏ k : Fin N, Complex.exp (⟪tR k, v (t₀ + k) ω⟫ * Complex.I) := by
    intro ω
    rw [hinner ω, ← Complex.exp_sum]
    push_cast
    rw [add_mul, Complex.exp_add]
    congr 2
    rw [Finset.sum_mul]
  simp_rw [hexp]
  have hind1 : IndepFun (fun ω => Complex.exp (⟪tL, θ₀ - estimate ω⟫ * Complex.I))
      (fun ω => ∏ k : Fin N, Complex.exp (⟪tR k, v (t₀ + k) ω⟫ * Complex.I)) μ := by
    let φ : EuclideanSpace ℝ (Fin n) → ℂ := fun x => Complex.exp (⟪tL, θ₀ - x⟫ * Complex.I)
    let ψ : (ℕ → EuclideanSpace ℝ (Fin m)) → ℂ :=
      fun f => ∏ k : Fin N, Complex.exp (⟪tR k, f k.1⟫ * Complex.I)
    have hφ : Measurable φ := by fun_prop
    have hψ : Measurable ψ :=
      Finset.measurable_prod Finset.univ fun k _ =>
        Complex.continuous_exp.measurable.comp
          ((Complex.continuous_ofReal.measurable.comp
            ((continuous_const.inner (continuous_apply k.1)).measurable)).mul measurable_const)
    exact hindRestart.comp hφ hψ
  have hInt1 : Integrable (fun ω => Complex.exp (⟪tL, θ₀ - estimate ω⟫ * Complex.I)) μ := by
    refine Integrable.of_bound (by fun_prop) 1 (Filter.Eventually.of_forall fun ω => ?_)
    rw [Complex.norm_exp_ofReal_mul_I]
  have hInt2 : Integrable
      (fun ω => ∏ k : Fin N, Complex.exp (⟪tR k, v (t₀ + k) ω⟫ * Complex.I)) μ := by
    refine Integrable.of_bound ?_ 1 (Filter.Eventually.of_forall fun ω => ?_)
    · exact (Finset.measurable_prod (Finset.univ : Finset (Fin N)) fun k _ =>
        Complex.continuous_exp.measurable.comp
          ((Complex.continuous_ofReal.measurable.comp
            ((continuous_const.inner continuous_id).measurable.comp
              (hv (t₀ + k.1)))).mul measurable_const)).aestronglyMeasurable
    · rw [norm_prod]
      exact le_of_eq (Finset.prod_eq_one fun k _ => Complex.norm_exp_ofReal_mul_I _)
  rw [hind1.integral_fun_mul_eq_mul_integral hInt1.aestronglyMeasurable hInt2.aestronglyMeasurable]
  have hindFin : iIndepFun (fun (k : Fin N) ω =>
      Complex.exp (⟪tR k, v (t₀ + k) ω⟫ * Complex.I)) μ := by
    have hinj : Function.Injective (fun k : Fin N => t₀ + k.1) := fun a b h =>
      Fin.ext (Nat.add_left_cancel h)
    have hpre : iIndepFun (fun k : Fin N => v (t₀ + k.1)) μ := hindNoise.precomp hinj
    refine hpre.comp (fun k x => Complex.exp (⟪tR k, x⟫ * Complex.I)) fun k => ?_
    exact Complex.continuous_exp.measurable.comp
      ((Complex.continuous_ofReal.measurable.comp
        ((continuous_const.inner continuous_id).measurable)).mul measurable_const)
  rw [hindFin.integral_fun_prod_eq_prod_integral (fun k =>
    (Complex.continuous_exp.measurable.comp
      ((Complex.continuous_ofReal.measurable.comp
        ((continuous_const.inner continuous_id).measurable.comp (hv (t₀ + k)))).mul
        measurable_const)).aestronglyMeasurable)]
  have hFactor0 : ∫ ω, Complex.exp (⟪tL, θ₀ - estimate ω⟫ * Complex.I) ∂μ =
      Complex.exp (-(↑(ofLp tL ⬝ᵥ P₀ *ᵥ ofLp tL) / 2)) := by
    have h1 : ∫ ω, Complex.exp (⟪tL, θ₀ - estimate ω⟫ * Complex.I) ∂μ =
        charFun (μ.map (fun ω => θ₀ - estimate ω)) tL := by
      rw [charFun_apply, integral_map hErrLaw.aemeasurable (by fun_prop)]
      congr 1; funext x; rw [real_inner_comm]
    rw [h1, hErrLaw.map_eq, charFun_multivariateGaussian hP₀]
    simp
  have hFactorK : ∀ k : Fin N, ∫ ω, Complex.exp (⟪tR k, v (t₀ + k) ω⟫ * Complex.I) ∂μ =
      Complex.exp (-(↑(ofLp (tR k) ⬝ᵥ R *ᵥ ofLp (tR k)) / 2)) := by
    intro k
    have h1 : ∫ ω, Complex.exp (⟪tR k, v (t₀ + k) ω⟫ * Complex.I) ∂μ =
        charFun (μ.map (v (t₀ + k))) (tR k) := by
      rw [charFun_apply, integral_map (hv (t₀ + k)).aemeasurable (by fun_prop)]
      congr 1; funext x; rw [real_inner_comm]
    rw [h1, (hnoise (t₀ + k)).map_eq, charFun_multivariateGaussian hR.posSemidef]
    simp
  rw [hFactor0]
  simp_rw [hFactorK]
  rw [← Complex.exp_sum, ← Complex.exp_add]
  simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub]
  congr 1
  have hquad : ofLp t ⬝ᵥ blockCov (N := N) P₀ R *ᵥ ofLp t =
      ofLp tL ⬝ᵥ P₀ *ᵥ ofLp tL + ∑ k : Fin N, ofLp (tR k) ⬝ᵥ R *ᵥ ofLp (tR k) := by
    simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Fintype.sum_prod_type,
      blockCov, Matrix.of_apply, tL, tR]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      congr 1
      simp only [zero_mul, Finset.sum_const_zero, add_zero]
    · refine Finset.sum_congr rfl fun k _ => ?_
      refine Finset.sum_congr rfl fun r _ => ?_
      congr 1
      simp only [zero_mul, Finset.sum_const_zero, zero_add]
      rw [Finset.sum_eq_single k]
      · simp
      · intro l _ hlk
        simp [Ne.symm hlk]
      · intro hk; exact absurd (Finset.mem_univ k) hk
  rw [hquad]
  push_cast
  rw [Finset.sum_neg_distrib, ← Finset.sum_div]
  ring

private lemma error_and_innov_eq_lin {n m N : ℕ}
    (H : ℕ → Matrix (Fin m) (Fin n) ℝ) (θ₀ : EuclideanSpace ℝ (Fin n))
    (R : Matrix (Fin m) (Fin m) ℝ) (P₀ : Matrix (Fin n) (Fin n) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (v : Fin N → EuclideanSpace ℝ (Fin m)) :
    let Z : EuclideanSpace ℝ (Fin n ⊕ (Fin N × Fin m)) :=
      toLp 2 fun a =>
        match a with
        | Sum.inl i => (θ₀ - x₀) i
        | Sum.inr (k, r) => v k r
    let y : Fin N → EuclideanSpace ℝ (Fin m) := fun k => toEuclideanLin (H k) θ₀ + v k
    let b := fun (k : ℕ) (hk : k ≤ N) => predictedBelief
      (fun _ => (1 : Matrix (Fin n) (Fin n) ℝ))
      (fun _ => (0 : Matrix (Fin n) (Fin n) ℝ)) (fun _ => 0)
      (fun j => (H j)ᵀ) (fun _ => R) ⟨x₀, P₀⟩ k
      (fun i => y ⟨i.1, lt_of_lt_of_le i.2 hk⟩)
    ∀ (k : ℕ) (hk : k ≤ N),
      θ₀ - (b k hk).mean = toEuclideanLin (errMat (N := N) H R P₀ k) Z := by
  intro Z y b k hk
  induction k with
  | zero =>
    ext i
    rw [toEuclideanLin_apply']
    simp [b, predictedBelief, errMat, selInit, Z, Fintype.sum_sum_type]
  | succ k ih =>
    have hkN : k < N := Nat.lt_of_succ_le hk
    have hIH := ih hkN.le
    have hcov : (b k hkN.le).cov = detCov H R P₀ k :=
      predictedBelief_cov_eq_detCov H R x₀ P₀ k _
    have hgain : gain (H k) R (b k hkN.le) = detGain H R P₀ k := by
      simp only [gain, detGain, detInnovCov, hcov]
    have hinit : Fin.init (fun i : Fin (k + 1) => y ⟨i.1, lt_of_lt_of_le i.2 hk⟩) =
        fun i : Fin k => y ⟨i.1, lt_of_lt_of_le i.2 hkN.le⟩ := rfl
    have hmean : (b (k + 1) hk).mean =
        (b k hkN.le).mean +
          toEuclideanLin (detGain H R P₀ k)
            (y ⟨k, hkN⟩ - toEuclideanLin (H k) (b k hkN.le).mean) := by
      simp only [b, predictedBelief, predict, update, Matrix.transpose_transpose,
        toEuclideanLin_one', hinit, Fin.last]
      rw [hgain]
    have hinnov : y ⟨k, hkN⟩ - toEuclideanLin (H k) (b k hkN.le).mean =
        toEuclideanLin (H k) (θ₀ - (b k hkN.le).mean) + v ⟨k, hkN⟩ := by
      simp only [y, map_sub]
      abel
    have hsel : toEuclideanLin (selNoise n m N ⟨k, hkN⟩) Z = v ⟨k, hkN⟩ := by
      ext r
      simp only [toEuclideanLin_apply', selNoise, Matrix.of_apply,
        Z, Fintype.sum_sum_type, Fintype.sum_prod_type, zero_mul,
        Finset.sum_const_zero, zero_add]
      rw [Finset.sum_eq_single (⟨k, hkN⟩ : Fin N)]
      · simp
      · intro l _ hlk
        simp [hlk]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hD : errMat (N := N) H R P₀ (k + 1) =
        (1 - detGain H R P₀ k * H k) * errMat (N := N) H R P₀ k -
          detGain H R P₀ k * selNoise n m N ⟨k, hkN⟩ := by
      simp [errMat, dite_eq_left hkN]
    rw [hmean, sub_add_eq_sub_sub, hinnov, hIH, hD]
    simp only [map_sub, map_add, LinearMap.sub_apply, toEuclideanLin_mul', toEuclideanLin_one',
      hsel]
    abel

private lemma map_stdGaussian_prod_eq_pi {m N : ℕ} :
    (multivariateGaussian 0 (1 : Matrix (Fin N × Fin m) (Fin N × Fin m) ℝ)).map
      (fun x (i : Fin N) => toLp 2 fun r : Fin m => x (i, r)) =
    Measure.pi (fun _ : Fin N => multivariateGaussian 0 (1 : Matrix (Fin m) (Fin m) ℝ)) := by
  let split : EuclideanSpace ℝ (Fin N × Fin m) → (Fin N → EuclideanSpace ℝ (Fin m)) :=
    fun x i => toLp 2 fun r => x (i, r)
  have hsplit_meas : Measurable split :=
    measurable_pi_iff.mpr fun i =>
      (WithLp.measurable_toLp 2 _).comp
        (measurable_pi_iff.mpr fun r => (EuclideanSpace.proj (i, r)).continuous.measurable)
  let curry : (Fin N × Fin m → ℝ) ≃ᵐ (Fin N → Fin m → ℝ) :=
    MeasurableEquiv.curry (Fin N) (Fin m) ℝ
  have huncurry : (Measure.pi fun _ : Fin N =>
      Measure.pi fun _ : Fin m => gaussianReal 0 1).map curry.symm =
      Measure.pi fun _ : Fin N × Fin m => gaussianReal 0 1 := by
    symm
    refine Measure.pi_eq fun s hs => ?_
    rw [Measure.map_apply curry.symm.measurable (MeasurableSet.univ_pi hs)]
    have hpre : curry.symm ⁻¹' Set.univ.pi s =
        Set.univ.pi (fun i : Fin N => Set.univ.pi (fun r : Fin m => s (i, r))) := by
      ext f
      simp [curry]
    rw [hpre, Measure.pi_pi]
    simp_rw [Measure.pi_pi]
    rw [Fintype.prod_prod_type]
  have hcurry : (Measure.pi fun _ : Fin N × Fin m => gaussianReal 0 1).map curry =
      Measure.pi fun _ : Fin N => Measure.pi fun _ : Fin m => gaussianReal 0 1 := by
    rw [← huncurry, Measure.map_map curry.measurable curry.symm.measurable]
    simp
  have hstd : multivariateGaussian 0 (1 : Matrix (Fin N × Fin m) (Fin N × Fin m) ℝ) =
      (Measure.pi fun _ : Fin N × Fin m => gaussianReal 0 1).map (toLp 2) := by
    rw [multivariateGaussian_zero_one, map_pi_eq_stdGaussian]
  have hstd_m : multivariateGaussian 0 (1 : Matrix (Fin m) (Fin m) ℝ) =
      (Measure.pi fun _ : Fin m => gaussianReal 0 1).map (toLp 2) := by
    rw [multivariateGaussian_zero_one, map_pi_eq_stdGaussian]
  let lift : (Fin N → Fin m → ℝ) → (Fin N → EuclideanSpace ℝ (Fin m)) :=
    fun f i => toLp 2 (f i)
  have hlift_meas : Measurable lift :=
    measurable_pi_iff.mpr fun i => (WithLp.measurable_toLp 2 _).comp (measurable_pi_apply i)
  have hcomp : split ∘ (toLp 2 : (Fin N × Fin m → ℝ) → EuclideanSpace ℝ (Fin N × Fin m)) =
      lift ∘ curry := by
    funext f i
    rfl
  calc (multivariateGaussian 0 (1 : Matrix (Fin N × Fin m) (Fin N × Fin m) ℝ)).map split
      = ((Measure.pi fun _ : Fin N × Fin m => gaussianReal 0 1).map (toLp 2)).map split := by
        rw [hstd]
    _ = (Measure.pi fun _ : Fin N × Fin m => gaussianReal 0 1).map (lift ∘ curry) := by
        rw [Measure.map_map hsplit_meas (WithLp.measurable_toLp 2 _), hcomp]
    _ = ((Measure.pi fun _ : Fin N × Fin m => gaussianReal 0 1).map curry).map lift := by
        rw [← Measure.map_map hlift_meas curry.measurable]
    _ = (Measure.pi fun _ : Fin N => Measure.pi fun _ : Fin m => gaussianReal 0 1).map lift := by
        rw [hcurry]
    _ = Measure.pi fun _ : Fin N =>
          (Measure.pi fun _ : Fin m => gaussianReal 0 1).map (toLp 2) := by
        exact Measure.pi_map_pi fun _ => (WithLp.measurable_toLp 2 _).aemeasurable
    _ = Measure.pi fun _ : Fin N =>
          multivariateGaussian 0 (1 : Matrix (Fin m) (Fin m) ℝ) := by
        simp_rw [← hstd_m]

end Helpers

/-- **Innovation whiteness test for sub-network switches.** For deterministic regressors `H`,
fixed sub-network parameters `θ`, and mutually independent Gaussian observation noises with
positive definite covariance `R`, suppose `σ` is constant throughout the inclusive window
`[t₀, t₁]`. Restart the constant-parameter Kalman filter just before `t₀` with a measurable
estimate having law `N(θ (σ t₀), P₀)`, with `P₀` positive semidefinite, independent of the
entire subsequent noise sequence. The parameter is fixed; the restart estimate is random.

`b k` is the belief before observation `t₀ + k`, using the existing `predictedBelief` with
identity dynamics and zero process noise, hence the existing `update` and `gain`. The history
API takes the transpose of the observation-by-state regressor. Normalization uses the inverse
of the positive matrix square root, `(CFC.sqrt S)⁻¹ = S⁻¹/²`.

The normalized innovations are independent `N(0, I_m)` vectors, and their summed squared
Euclidean norms have chi-square law with `m * (t₁ - t₀ + 1)` degrees of freedom. The detector
declares a switch when this sum exceeds `chiSquareCriticalValue (m * N) α`, the upper-tail
`α` critical value (confidence `1 - α`); under the hypotheses this event has probability `α`.
Positive observation dimension and a nonempty window exclude the zero-degree case, for which
`chiSquareMeasure 0` is the zero measure. No assumption on regressors depending on observations
is covered, and the converse under an output-changing switch is a separate remark.

Sources: J. Xiong and T. Zhou, "A Kalman-filter based approach to identification of time-varying
gene regulatory networks", PLoS ONE 8(10) (2013), Theorem 1 and Corollaries 1–2,
https://doi.org/10.1371/journal.pone.0074571; R. E. Kalman, "A new approach to linear filtering
and prediction problems" (1960), https://doi.org/10.1115/1.3662552; B. D. O. Anderson and
J. B. Moore, *Optimal Filtering* (1979), §5.3, Theorem 3.1, and §5.4, Eq. (4.13),
https://users.cecs.anu.edu.au/~john/papers/BOOK/B02.PDF. -/
public theorem innovationWhiteness {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {n m K : ℕ} (hm : 0 < m)
    (t₀ t₁ : ℕ) (hwindow : t₀ ≤ t₁)
    (H : ℕ → Matrix (Fin m) (Fin n) ℝ) (θ : Fin K → EuclideanSpace ℝ (Fin n))
    (σ : ℕ → Fin K) (hstatic : ∀ t ∈ Set.Icc t₀ t₁, σ t = σ t₀)
    (R : Matrix (Fin m) (Fin m) ℝ) (hR : R.PosDef)
    (v : ℕ → Ω → EuclideanSpace ℝ (Fin m)) (hv : ∀ t, Measurable (v t))
    (hnoise : ∀ t, HasLaw (v t) (multivariateGaussian 0 R) μ)
    (hindNoise : iIndepFun v μ)
    (estimate : Ω → EuclideanSpace ℝ (Fin n)) (hestimate : Measurable estimate)
    (P₀ : Matrix (Fin n) (Fin n) ℝ) (hP₀ : P₀.PosSemidef)
    (hrestart : HasLaw estimate (multivariateGaussian (θ (σ t₀)) P₀) μ)
    (hindRestart : IndepFun estimate (fun ω (k : ℕ) => v (t₀ + k) ω) μ) :
    let N := t₁ - t₀ + 1
    let y := fun t ω => toEuclideanLin (H t) (θ (σ t)) + v t ω
    let b := fun k ω => predictedBelief
      (fun _ => (1 : Matrix (Fin n) (Fin n) ℝ))
      (fun _ => (0 : Matrix (Fin n) (Fin n) ℝ)) (fun _ => 0)
      (fun j => (H (t₀ + j))ᵀ) (fun _ => R) ⟨estimate ω, P₀⟩ k
      (fun i => y (t₀ + i) ω)
    let e := fun k ω => y (t₀ + k) ω - toEuclideanLin (H (t₀ + k)) (b k ω).mean
    let S := fun k ω => H (t₀ + k) * (b k ω).cov * (H (t₀ + k))ᵀ + R
    let ε := fun (i : Fin N) ω => toEuclideanLin ((CFC.sqrt (S i ω))⁻¹) (e i ω)
    let Q := fun ω => ∑ i : Fin N, ‖ε i ω‖ ^ 2
    iIndepFun ε μ ∧
      (∀ i, HasLaw (ε i) (multivariateGaussian 0 (1 : Matrix (Fin m) (Fin m) ℝ)) μ) ∧
      HasLaw Q (chiSquareMeasure (m * N)) μ ∧
      ∀ α : ℝ, α ∈ Set.Ioo 0 1 →
        μ {ω | chiSquareCriticalValue (m * N) α < Q ω} = ENNReal.ofReal α := by
  intro N y b e S ε Q
  let H' : ℕ → Matrix (Fin m) (Fin n) ℝ := fun j => H (t₀ + j)
  let Z : Ω → EuclideanSpace ℝ (Fin n ⊕ (Fin N × Fin m)) :=
    fun ω => toLp 2 fun a =>
      match a with
      | Sum.inl i => (θ (σ t₀) - estimate ω) i
      | Sum.inr (k, r) => v (t₀ + k) ω r
  have hZ : HasLaw Z (multivariateGaussian 0 (blockCov (N := N) P₀ R)) μ :=
    hasLaw_stackedInput μ t₀ (θ (σ t₀)) R hR v hv hnoise hindNoise estimate hestimate P₀ hP₀
      hrestart hindRestart
  let M : Matrix (Fin N × Fin m) (Fin n ⊕ (Fin N × Fin m)) ℝ :=
    stackedWhiten (N := N) H' R P₀
  let E_vec : Ω → EuclideanSpace ℝ (Fin N × Fin m) := fun ω => toEuclideanLin M (Z ω)
  have hE_law : HasLaw E_vec
      (multivariateGaussian 0 (1 : Matrix (Fin N × Fin m) (Fin N × Fin m) ℝ)) μ := by
    have hM_meas : Measurable (toEuclideanLin M) := (continuous_toEuclideanLin M).measurable
    refine ⟨hM_meas.aemeasurable.comp_aemeasurable hZ.aemeasurable, ?_⟩
    change μ.map (toEuclideanLin M ∘ Z) = _
    rw [← AEMeasurable.map_map_of_aemeasurable hM_meas.aemeasurable hZ.aemeasurable,
      hZ.map_eq, map_toEuclideanLin_multivariateGaussian M 0
        (blockCov_posSemidef (N := N) hP₀ hR),
      map_zero, stackedWhiten_mul_blockCov_mul_transpose H' hR hP₀]
  have hε_eq : ∀ (i : Fin N) (ω : Ω), ε i ω = toLp 2 fun r : Fin m => E_vec ω (i, r) := by
    intro i ω
    have hstat : ∀ j : Fin N, σ (t₀ + j.1) = σ t₀ := by
      intro j
      exact hstatic (t₀ + j.1) ⟨Nat.le_add_right t₀ j.1, by omega⟩
    have hcov : (b i.1 ω).cov = detCov H' R P₀ i.1 :=
      predictedBelief_cov_eq_detCov H' R (estimate ω) P₀ i.1 _
    have hS_eq : S i.1 ω = detInnovCov H' R P₀ i.1 := by
      simp only [S, H', detInnovCov, hcov]
    have herr := error_and_innov_eq_lin (N := N) H' (θ (σ t₀)) R P₀ (estimate ω)
      (fun j => v (t₀ + j.1) ω) i.1 i.2.le
    have hb_eq : (b i.1 ω).mean =
        (predictedBelief (fun _ => (1 : Matrix (Fin n) (Fin n) ℝ))
          (fun _ => (0 : Matrix (Fin n) (Fin n) ℝ)) (fun _ => 0)
          (fun j => (H' j)ᵀ) (fun _ => R) ⟨estimate ω, P₀⟩ i.1
          (fun j => toEuclideanLin (H' j.1) (θ (σ t₀)) + v (t₀ + j.1) ω)).mean := by
      congr 1
      dsimp only [b]
      congr 1
      funext j
      simp only [y, H', hstat ⟨j.1, lt_trans j.2 i.2⟩]
    have he_eq : e i.1 ω = toEuclideanLin (innovMat (N := N) H' R P₀ i) (Z ω) := by
      have hsel : toEuclideanLin (selNoise n m N i) (Z ω) = v (t₀ + i.1) ω := by
        ext r
        simp only [toEuclideanLin_apply', selNoise, Matrix.of_apply,
          Z, Fintype.sum_sum_type, Fintype.sum_prod_type, zero_mul,
          Finset.sum_const_zero, zero_add]
        rw [Finset.sum_eq_single i]
        · simp
        · intro l _ hli
          simp [hli]
        · intro h; exact absurd (Finset.mem_univ _) h
      simp only [e, y, hstat i, hb_eq, innovMat, map_add, LinearMap.add_apply, toEuclideanLin_mul',
        hsel]
      have herr' : θ (σ t₀) -
          (predictedBelief (fun _ => (1 : Matrix (Fin n) (Fin n) ℝ))
            (fun _ => (0 : Matrix (Fin n) (Fin n) ℝ)) (fun _ => 0)
            (fun j => (H' j)ᵀ) (fun _ => R) ⟨estimate ω, P₀⟩ i.1
            (fun j => toEuclideanLin (H' j.1) (θ (σ t₀)) + v (t₀ + j.1) ω)).mean =
          toEuclideanLin (errMat (N := N) H' R P₀ i.1) (Z ω) := herr
      rw [← herr']
      simp only [H', map_sub]
      abel
    have hε_lin : ε i ω =
        toEuclideanLin ((CFC.sqrt (detInnovCov H' R P₀ i.1))⁻¹ *
          innovMat (N := N) H' R P₀ i) (Z ω) := by
      simp only [ε, hS_eq, he_eq, toEuclideanLin_mul']
    rw [hε_lin]
    ext r
    change (toEuclideanLin ((CFC.sqrt (detInnovCov H' R P₀ i.1))⁻¹ *
        innovMat (N := N) H' R P₀ i) (Z ω)).ofLp r =
      (toEuclideanLin (stackedWhiten (N := N) H' R P₀) (Z ω)).ofLp (i, r)
    rw [toEuclideanLin_apply', toEuclideanLin_apply']
    rfl
  have hZ_m : Measurable Z := by
    refine (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.mpr fun a => ?_)
    cases a with
    | inl j =>
      exact (EuclideanSpace.proj j).continuous.measurable.comp (measurable_const.sub hestimate)
    | inr p => exact (EuclideanSpace.proj p.2).continuous.measurable.comp (hv (t₀ + p.1))
  have hE_m : Measurable E_vec := (continuous_toEuclideanLin M).measurable.comp hZ_m
  have hPi_law : μ.map (fun ω i => ε i ω) =
      Measure.pi (fun _ : Fin N => multivariateGaussian 0 (1 : Matrix (Fin m) (Fin m) ℝ)) := by
    let split : EuclideanSpace ℝ (Fin N × Fin m) → (Fin N → EuclideanSpace ℝ (Fin m)) :=
      fun x i => toLp 2 fun r => x (i, r)
    have hsplit_meas : Measurable split :=
      measurable_pi_iff.mpr fun i =>
        (WithLp.measurable_toLp 2 _).comp
          (measurable_pi_iff.mpr fun r => (EuclideanSpace.proj (i, r)).continuous.measurable)
    have hfun : (fun ω i => ε i ω) = split ∘ E_vec := by
      funext ω i
      exact hε_eq i ω
    rw [hfun, ← Measure.map_map hsplit_meas hE_m, hE_law.map_eq, map_stdGaussian_prod_eq_pi]
  have hε_meas : ∀ i : Fin N, Measurable (ε i) := by
    intro i
    have hfun : ε i = (fun x : EuclideanSpace ℝ (Fin N × Fin m) =>
        toLp 2 fun r : Fin m => x (i, r)) ∘ E_vec := by
      funext ω; exact hε_eq i ω
    rw [hfun]
    exact ((WithLp.measurable_toLp 2 _).comp
      (measurable_pi_iff.mpr fun r => (EuclideanSpace.proj (i, r)).continuous.measurable)).comp hE_m
  have hEachLaw : ∀ i : Fin N,
      HasLaw (ε i) (multivariateGaussian 0 (1 : Matrix (Fin m) (Fin m) ℝ)) μ := by
    intro i
    refine ⟨(hε_meas i).aemeasurable, ?_⟩
    have heval : μ.map (ε i) = (μ.map (fun ω j => ε j ω)).map (Function.eval i) := by
      rw [Measure.map_map (measurable_pi_apply i) (measurable_pi_iff.mpr hε_meas)]
      rfl
    rw [heval, hPi_law, MeasureTheory.measurePreserving_eval _ i |>.map_eq]
  have hIndep : iIndepFun ε μ := by
    rw [iIndepFun_iff_map_fun_eq_pi_map (fun i => (hε_meas i).aemeasurable)]
    rw [hPi_law]
    congr 1
    funext i
    exact (hEachLaw i).map_eq.symm
  have hQ_law : HasLaw Q (chiSquareMeasure (m * N)) μ := by
    have hQ_eq : Q = (fun x : Fin N × Fin m → ℝ => ∑ p : Fin N × Fin m, x p ^ 2) ∘
        (fun ω => ofLp (E_vec ω)) := by
      funext ω
      simp only [Q, Function.comp_def, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs,
        Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hε_eq i ω]
    have hOfLp_m : Measurable (fun ω => ofLp (E_vec ω)) :=
      (WithLp.measurable_ofLp 2 _).comp hE_m
    have hSum_m : Measurable (fun x : Fin N × Fin m → ℝ => ∑ p : Fin N × Fin m, x p ^ 2) :=
      Finset.measurable_sum Finset.univ fun p _ => (measurable_pi_apply p).pow_const 2
    have hQ_meas : Measurable Q := by
      rw [hQ_eq]
      exact hSum_m.comp hOfLp_m
    refine ⟨hQ_meas.aemeasurable, ?_⟩
    rw [hQ_eq, ← Measure.map_map hSum_m hOfLp_m]
    have hPi_ofLp : μ.map (fun ω => ofLp (E_vec ω)) =
        Measure.pi fun _ : Fin N × Fin m => gaussianReal 0 1 := by
      change μ.map (ofLp ∘ E_vec) = _
      rw [← Measure.map_map (WithLp.measurable_ofLp 2 _) hE_m, hE_law.map_eq,
        multivariateGaussian_zero_one, ← map_pi_eq_stdGaussian,
        Measure.map_map (WithLp.measurable_ofLp 2 _) (WithLp.measurable_toLp 2 _)]
      have hid :
          (ofLp ∘ (toLp 2 : (Fin N × Fin m → ℝ) → EuclideanSpace ℝ (Fin N × Fin m))) = id := by
        funext x; simp
      simpa using congrArg
        (Measure.map · (Measure.pi fun _ : Fin N × Fin m => gaussianReal 0 1)) hid
    rw [hPi_ofLp]
    have hne : (Finset.univ : Finset (Fin N × Fin m)).Nonempty := by
      refine ⟨(⟨0, Nat.succ_pos _⟩, ⟨0, hm⟩), Finset.mem_univ _⟩
    have hcard : (Finset.univ : Finset (Fin N × Fin m)).card = m * N := by
      simp [mul_comm]
    simpa [hcard] using pi_gaussianReal_map_sum_sq hne
  refine ⟨hIndep, hEachLaw, hQ_law, ?_⟩
  intro α hα
  exact measure_chiSquareCriticalValue_lt_of_hasLaw hQ_law (Nat.mul_pos hm (Nat.succ_pos _)) hα

end WantedExt.Biology.InnovationWhitenessWanted
