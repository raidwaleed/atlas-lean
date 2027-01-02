/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Calculus.Hessian
public import MathlibExt.Analysis.Calculus.Jacobian
public import MathlibExt.Probability.Diffusion.FokkerPlanckGradient
public import MathlibExt.LinearAlgebra.Matrix.SchurStrictPositivity
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Le Chatelier–Braun stability and mixed thermodynamic responses

Fixing more extensive coordinates cannot increase the response to a conjugate intensity.

## i. Overview

An open chart for a twice continuously differentiable potential has conjugate coordinates
wherever the Hessian is positive definite. The first block of the response depends on
whether the remaining extensive coordinates or their intensities are held fixed.

## ii. Key results

The two responses are inverse principal and inverse Schur blocks, respectively. They agree
exactly when the coupling vanishes. A comparison of free-coordinate systems handles any
two nested sets of constraints on the other extensive variables.

## iii. Table of contents

* A. Nested free-coordinate systems
* B. Block inversion and equality
* C. Local response charts
* D. Thermodynamic responses
* E. Homogeneity
* F. Constrained and relaxed response formulas

## iv. References

Source: P. A. Samuelson, *An extension of the LeChatelier principle*, Econometrica 28
(1960), no. 2, 368–379, doi:10.2307/1907727 (not read; unverified).
-/

@[expose] public noncomputable section

open Matrix Filter Topology MetaMathlibExt MathlibExt.Probability.FokkerPlanck
open MathlibExt.LinearAlgebra.Matrix.SchurStrictPositivity

namespace PhyslibExt.Thermodynamics.ResponseBlocks

/-! ## A. Nested free-coordinate systems -/

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

/-- Keep the principal block on free coordinates and put the identity on fixed ones. -/
def padded (H : Matrix I I ℝ) (p : I → Bool) : Matrix I I ℝ :=
  Matrix.of fun i j => if (p i && p j) = true then H i j else if i = j then 1 else 0

private lemma padded_mulVec (H : Matrix I I ℝ) (p : I → Bool) (v : I → ℝ) (i : I) :
    (padded H p *ᵥ v) i = if p i then (H *ᵥ fun j => if p j then v j else 0) i else v i := by
  by_cases hi : p i = true
  · rw [ite_eq_left hi]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : p j = true
    · simp [padded, hi, hj]
    · have hij : i ≠ j := fun h => hj (h ▸ hi)
      simp [padded, hi, hj, hij]
  · simp [padded, hi, mulVec, dotProduct]

omit [Fintype I] in
private lemma padded_posDef [Finite I] {H : Matrix I I ℝ} (hH : H.PosDef) (p : I → Bool) :
    (padded H p).PosDef := by
  let := Fintype.ofFinite I
  apply PosDef.of_dotProduct_mulVec_pos
  · ext i j
    have e : H j i = H i j := congrFun₂ hH.isHermitian.isSymm.eq i j
    by_cases h : i = j
    · subst j; simp
    · simp [padded, e, h, Ne.symm h, and_comm]
  · intro v hv
    rw [star_trivial]
    let w := fun i => if p i then v i else 0
    by_cases hw : w = 0
    · have he : padded H p *ᵥ v = v := by
        funext i
        rw [padded_mulVec]
        have hi := congrFun hw i
        by_cases hp : p i = true
        · have hz : v i = 0 := by simpa [w, hp] using hi
          change (if p i then (H *ᵥ w) i else v i) = _
          simp [hw, hp, hz]
        · simp [hp]
      rw [he]
      simpa using (show (1 : Matrix I I ℝ).PosDef from Matrix.PosDef.one).dotProduct_mulVec_pos hv
    · have hp : 0 < w ⬝ᵥ H *ᵥ w := by simpa using hH.dotProduct_mulVec_pos hw
      refine lt_of_lt_of_le hp (Finset.sum_le_sum fun i _ => ?_)
      change w i * (H *ᵥ w) i ≤ v i * (padded H p *ᵥ v) i
      rw [padded_mulVec]
      by_cases hi : p i = true
      · simp [w, hi]
      · simpa [w, hi] using mul_self_nonneg (v i)

-- The inverse column vanishes on fixed coordinates and solves the Hessian equation
-- on all free ones, with unit forcing in the distinguished coordinate.
private lemma response_column {H : Matrix I I ℝ} (hH : H.PosDef) {p : I → Bool} {a : I}
    (ha : p a = true) :
    let u := (padded H p)⁻¹.col a
    (∀ i, p i ≠ true → u i = 0) ∧ ∀ i, p i = true → (H *ᵥ u) i = (Pi.single a 1 : I → ℝ) i := by
  intro u
  have eq : padded H p *ᵥ u = Pi.single a 1 := by
    change padded H p *ᵥ (padded H p)⁻¹.col a = _
    rw [← mulVec_single_one, mulVec_mulVec, Matrix.mul_nonsing_inv _
      ((isUnit_iff_isUnit_det _).mp (padded_posDef hH p).isUnit), one_mulVec]
  have hz (i : I) (hi : p i ≠ true) : u i = 0 := by
    have hia : i ≠ a := fun h => hi (h.symm ▸ ha)
    simpa [padded_mulVec, hi, Pi.single_apply, hia] using congrFun eq i
  refine ⟨hz, fun i hi => ?_⟩
  have he : (fun j => if p j then u j else 0) = u := by
    funext j
    by_cases hj : p j = true
    · exact ite_eq_left hj
    · exact (ite_eq_right hj).trans (hz j hj).symm
  simpa only [padded_mulVec, ite_eq_left hi, he] using congrFun eq i

/-- In a positive definite system the response of a free coordinate is positive. It
cannot increase when the set of free coordinates shrinks from `p` to `q`. -/
lemma response_antitone {H : Matrix I I ℝ} (hH : H.PosDef) {p q : I → Bool}
    (hle : ∀ i, q i = true → p i = true) {a : I} (ha : q a = true) :
    (padded H q)⁻¹ a a ≤ (padded H p)⁻¹ a a ∧ 0 < (padded H q)⁻¹ a a := by
  refine ⟨?_, (padded_posDef hH q).inv.diag_pos⟩
  let u := (padded H p)⁻¹.col a
  let v := (padded H q)⁻¹.col a
  obtain ⟨hu, eu⟩ := response_column hH (hle _ ha)
  obtain ⟨hv, ev⟩ := response_column hH ha
  have eval (s : I → Bool) (w z : I → ℝ) (hw : ∀ i, s i ≠ true → w i = 0)
      (hz : ∀ i, s i = true → (H *ᵥ z) i = (Pi.single a 1 : I → ℝ) i) : w ⬝ᵥ H *ᵥ z = w a := by
    calc
      _ = w ⬝ᵥ Pi.single a 1 := by
        apply Finset.sum_congr rfl
        intro i _
        by_cases hi : s i = true
        · rw [hz i hi]
        · rw [hw i hi, zero_mul, zero_mul]
      _ = _ := by simp
  have hs := hH.isHermitian.isSymm
  have he := hH.posSemidef.dotProduct_mulVec_nonneg (x := u - v)
  rw [star_trivial, mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub,
    hs.dotProduct_mulVec_comm (x := u) (y := v), eval p u u hu eu, eval q v v hv ev,
    eval q v u hv (fun i h => eu i (hle i h))] at he
  change v a ≤ u a
  linarith

/-! ## B. Block inversion and equality -/

/-- For a positive definite real block matrix, its first inverse block is the inverse
Schur complement. It also equals the inverse of the first principal block plus a positive
semidefinite correction. The two expressions use `Matrix.invOf_fromBlocks₂₂_eq` and
`Matrix.invOf_fromBlocks₁₁_eq`. -/
lemma inverse_block {A : Matrix I I ℝ} {B : Matrix I J ℝ} {C : Matrix J J ℝ}
    (h : (fromBlocks A B Bᵀ C).PosDef) :
    let R := (fromBlocks A B Bᵀ C)⁻¹.toBlocks₁₁
    R = (schurComplement A B C)⁻¹ ∧
      R = A⁻¹ + A⁻¹ * B * (C - Bᵀ * A⁻¹ * B)⁻¹ * Bᵀ * A⁻¹ := by
  let := h.isUnit.invertible
  let := (interior_isUnit h).invertible
  let := (exterior_posDef h).isUnit.invertible
  let := invertibleOfFromBlocks₂₂Invertible A B Bᵀ C
  let := invertibleOfFromBlocks₁₁Invertible A B Bᵀ C
  constructor
  · simpa only [invOf_eq_nonsing_inv, toBlocks_fromBlocks₁₁, schurComplement] using
      congrArg Matrix.toBlocks₁₁ (invOf_fromBlocks₂₂_eq A B Bᵀ C)
  · simpa only [invOf_eq_nonsing_inv, toBlocks_fromBlocks₁₁] using
      congrArg Matrix.toBlocks₁₁ (invOf_fromBlocks₁₁_eq A B Bᵀ C)

/-- **Loewner inequalities and absence of coupling.** For a positive definite real block
matrix, the Schur complement `S` satisfies `0 ≺ S ≼ A` and `0 ≺ A⁻¹ ≼ S⁻¹`. Equality
in either weak comparison is equivalent to vanishing of the entire coupling block. -/
lemma relaxation_and_coupling_gap {A : Matrix I I ℝ} {B : Matrix I J ℝ} {C : Matrix J J ℝ}
    (h : (fromBlocks A B Bᵀ C).PosDef) :
    let S := schurComplement A B C
    A⁻¹.PosDef ∧ (S⁻¹ - A⁻¹).PosSemidef ∧ S.PosDef ∧ (A - S).PosSemidef ∧
    (A⁻¹ = S⁻¹ ↔ B = 0) ∧ (S = A ↔ B = 0) := by
  intro S
  have hA := exterior_posDef h
  have hC := interior_posDef h
  have hS : S.PosDef := schurComplement_posDef h
  have hgap : (A - S).PosSemidef := by
    rw [show A - S = B * C⁻¹ * Bᵀ from sub_sub_cancel _ _]
    simpa using hC.inv.posSemidef.mul_mul_conjTranspose_same B
  have hzero : S = A ↔ B = 0 := by
    constructor
    · intro he
      have he' : B * C⁻¹ * Bᵀ = 0 := sub_eq_self.mp he
      ext i j
      have hz : B i = 0 := by
        by_contra hn
        have hp := hC.inv.dotProduct_mulVec_pos hn
        have hd := congrFun₂ he' i i
        rw [Matrix.mul_mul_apply, transpose_transpose, Matrix.zero_apply] at hd
        rw [star_trivial, hd] at hp
        exact lt_irrefl _ hp
      exact congrFun hz j
    · intro he
      simp [S, schurComplement, he]
  refine ⟨hA.inv, ?_, hS, hgap, ?_, hzero⟩
  · have hswap : (fromBlocks C Bᵀ (Bᵀ)ᵀ A).PosDef := by
      rw [transpose_transpose, ← fromBlocks_submatrix_sum_swap_sum_swap]
      exact h.submatrix (Equiv.sumComm _ _).injective
    have hp := (schurComplement_posDef hswap).inv.posSemidef.mul_mul_conjTranspose_same (A⁻¹ * B)
    obtain ⟨e₁, e₂⟩ := inverse_block h
    rw [← e₁, e₂, add_sub_cancel_left]
    simpa only [schurComplement, transpose_transpose, conjTranspose_mul, hA.inv.isHermitian.eq,
      conjTranspose_eq_transpose_of_trivial B, Matrix.mul_assoc] using hp
  · let := hA.isUnit.invertible
    let := hS.isUnit.invertible
    rw [← hzero]
    exact ⟨fun he => by simpa only [inv_inv_of_invertible] using congrArg Inv.inv he.symm,
      fun he => congrArg Inv.inv he.symm⟩

private lemma block_facts {H : Matrix (I ⊕ J) (I ⊕ J) ℝ} (h : H.PosDef) :
    let A := H.toBlocks₁₁
    let B := H.toBlocks₁₂
    let S := schurComplement A B H.toBlocks₂₂
    H⁻¹.toBlocks₁₁ = S⁻¹ ∧ A⁻¹.PosDef ∧ (S⁻¹ - A⁻¹).PosSemidef ∧ S.PosDef ∧
    (A - S).PosSemidef ∧ (A⁻¹ = S⁻¹ ↔ B = 0) ∧ (S = A ↔ B = 0) := by
  have hs : H.toBlocks₁₂ᵀ = H.toBlocks₂₁ := by
    ext i j
    exact congrFun₂ h.isHermitian.isSymm.eq (Sum.inr i) (Sum.inl j)
  have hf : fromBlocks H.toBlocks₁₁ H.toBlocks₁₂ H.toBlocks₁₂ᵀ H.toBlocks₂₂ = H := by
    rw [hs, fromBlocks_toBlocks]
  have hp := hf.symm ▸ h
  refine ⟨?_, relaxation_and_coupling_gap hp⟩
  exact (congrArg (fun M => (M⁻¹).toBlocks₁₁) hf.symm).trans (inverse_block hp).1

/-! ## C. Local response charts -/

/-- `F` is a local `C¹` change of coordinates at `x`. Its inverse has derivative `R` at
`F x`. Both inverse identities are required on neighbourhoods, not just at the point. -/
def HasResponse (F : (I → ℝ) → I → ℝ) (x : I → ℝ) (R : Matrix I I ℝ) : Prop :=
  ContDiffAt ℝ 1 F x ∧ ∃ G : (I → ℝ) → I → ℝ, (∀ᶠ z in 𝓝 x, G (F z) = z) ∧
    (∀ᶠ y in 𝓝 (F x), F (G y) = y) ∧ ContDiffAt ℝ 1 G (F x) ∧
    ∀ v, fderiv ℝ G (F x) v = R *ᵥ v

private lemma response_of_derivative {F : (I → ℝ) → I → ℝ} {x : I → ℝ}
    (hc : ContDiffAt ℝ 1 F x) {M : Matrix I I ℝ} (hu : IsUnit M)
    (hd : ∀ v, fderiv ℝ F x v = M *ᵥ v) : HasResponse F x M⁻¹ := by
  have hdet := (isUnit_iff_isUnit_det _).mp hu
  let e := (Matrix.toLin'OfInv (M.nonsing_inv_mul hdet)
    (M.mul_nonsing_inv hdet)).toContinuousLinearEquiv
  have he : HasFDerivAt F (e : (I → ℝ) →L[ℝ] I → ℝ) x := by
    have heq : fderiv ℝ F x = (e : (I → ℝ) →L[ℝ] I → ℝ) := ContinuousLinearMap.ext hd
    rw [← heq]
    exact (hc.differentiableAt one_ne_zero).hasFDerivAt
  have h := hc.hasStrictFDerivAt he one_ne_zero
  refine ⟨hc, hc.localInverse he one_ne_zero, h.eventually_left_inverse,
    h.eventually_right_inverse, hc.to_localInverse he one_ne_zero, ?_⟩
  intro v
  exact DFunLike.congr_fun h.to_localInverse.hasFDerivAt.fderiv v

variable {n k m : ℕ}

private lemma gradient_data {U : Set (Fin n → ℝ)} (hU : IsOpen U)
    {Φ : (Fin n → ℝ) → ℝ} (hΦ : ContDiffOn ℝ 2 Φ U) {x : Fin n → ℝ} (hx : x ∈ U) :
    ContDiffAt ℝ 1 (grad Φ) x ∧ jacobianMatrix (grad Φ) x = (hessianMatrix Φ x)ᵀ := by
  constructor
  · apply contDiffAt_pi.mpr
    intro i
    exact ((hΦ.contDiffAt (hU.mem_nhds hx)).fderiv_right (m := 1) (by norm_num)).clm_apply
      contDiffAt_const
  · ext i j
    rw [jacobianMatrix_apply, transpose_apply, hessianMatrix_apply]
    apply Filter.EventuallyEq.deriv_eq
    have hc : ContinuousAt (fun s : ℝ => x + s • Pi.single j (1 : ℝ)) 0 := by fun_prop
    have hu := hc.eventually (hU.eventually_mem (by simpa using hx))
    filter_upwards [hu] with s hs
    exact ((hΦ.differentiableOn (by norm_num)).differentiableAt
      (hU.mem_nhds hs)).lineDeriv_eq_fderiv.symm

/-- The response on the first coordinates of `F` when the last `m` input coordinates
are fixed at their values in `x`. -/
def firstSlice (F : (Fin (k + m) → ℝ) → Fin (k + m) → ℝ) (x : Fin (k + m) → ℝ)
    (z : Fin k → ℝ) (i : Fin k) : ℝ :=
  F (Fin.append z (fun j : Fin m => x (Fin.natAdd k j))) (Fin.castAdd m i)

private lemma slice_data {F : (Fin (k + m) → ℝ) → Fin (k + m) → ℝ}
    {x : Fin (k + m) → ℝ} (hc : ContDiffAt ℝ 1 F x) :
    let a := fun i => x (Fin.castAdd m i)
    ContDiffAt ℝ 1 (firstSlice (k := k) (m := m) F x) a ∧
      jacobianMatrix (firstSlice (k := k) (m := m) F x) a =
        (jacobianMatrix F x).submatrix (Fin.castAdd m) (Fin.castAdd m) := by
  intro a
  let b := fun j => x (Fin.natAdd k j)
  have hbase : Fin.append a b = x := Fin.append_castAdd_natAdd
  constructor
  · have hjoin : ContDiffAt ℝ 1 (fun u => Fin.append u b) a := by
      apply contDiffAt_pi.mpr
      intro i
      induction i using Fin.addCases with
      | left i => simp only [Fin.append_left]; fun_prop
      | right i => simp only [Fin.append_right]; exact contDiffAt_const
    have hf : ContDiffAt ℝ 1 F (Fin.append a b) := hbase.symm ▸ hc
    exact contDiffAt_pi.mpr fun i => (contDiffAt_pi.mp (hf.comp a hjoin)) (Fin.castAdd m i)
  · ext i j
    rw [jacobianMatrix_apply, submatrix_apply, jacobianMatrix_apply]
    congr 1
    funext t
    have he : Fin.append (a + t • Pi.single j (1 : ℝ)) b =
        x + t • Pi.single (Fin.castAdd m j) (1 : ℝ) := by
      funext l
      induction l using Fin.addCases with
      | left l => simp [a, Pi.single_apply, Fin.castAdd_inj]
      | right l =>
        have hn : Fin.natAdd k l ≠ Fin.castAdd m j := by
          intro he
          have := congrArg Fin.val he
          simp at this
          omega
        simp [b, hn]
    exact congrArg (fun z => F z (Fin.castAdd m i)) he

/-! ## D. Thermodynamic responses -/

/-- The Hessian in the first `k` and last `m` coordinates, displayed as a block matrix. -/
def blocks (k m : ℕ) (Φ : (Fin (k + m) → ℝ) → ℝ) (x : Fin (k + m) → ℝ) :
    Matrix (Fin k ⊕ Fin m) (Fin k ⊕ Fin m) ℝ :=
  (hessianMatrix Φ x).reindex finSumFinEquiv.symm finSumFinEquiv.symm

/-- **Conjugate intensities.** For a `C²` potential on an open subset of `ℝⁿ`, `n ≥ 2`,
with positive definite Hessian throughout, the gradient is locally a `C¹` diffeomorphism
at each point, with inverse derivative the inverse Hessian. The dimension bound is not
needed for the inverse function theorem itself. -/
lemma gradient_response (_hn : 2 ≤ n) (U : Set (Fin n → ℝ)) (hU : IsOpen U)
    (Φ : (Fin n → ℝ) → ℝ) (hΦ : ContDiffOn ℝ 2 Φ U)
    (hpos : ∀ z ∈ U, (hessianMatrix Φ z).PosDef) (x : Fin n → ℝ) (hx : x ∈ U) :
    HasResponse (grad Φ) x (hessianMatrix Φ x)⁻¹ := by
  obtain ⟨hc, hj⟩ := gradient_data hU hΦ hx
  apply response_of_derivative hc (hpos x hx).isUnit
  intro v
  rw [← jacobianMatrix_mulVec_eq_fderiv _ _ (hc.differentiableAt one_ne_zero), hj,
    (hpos x hx).isHermitian.isSymm.eq]

section Blocks

variable (hk : 1 ≤ k) (hm : 1 ≤ m) (U : Set (Fin (k + m) → ℝ)) (hU : IsOpen U)
  (Φ : (Fin (k + m) → ℝ) → ℝ) (hΦ : ContDiffOn ℝ 2 Φ U)
  (hpos : ∀ z ∈ U, (hessianMatrix Φ z).PosDef) (x : Fin (k + m) → ℝ) (hx : x ∈ U)

include hU hΦ hpos hx

/-- **Constrained response.** For `k, m ≥ 1` and a `C²` potential with positive definite
Hessian on the open set `U`, the first `k` intensities at fixed last `m` coordinates have
a local `C¹` inverse at each `x ∈ U`, with derivative `A⁻¹` for the first Hessian block `A`.
The principal-block argument also applies to empty blocks. -/
lemma constrained_response (_hk : 1 ≤ k) (_hm : 1 ≤ m) :
    HasResponse (firstSlice (k := k) (m := m) (grad Φ) x) (fun i => x (Fin.castAdd m i))
      (blocks k m Φ x).toBlocks₁₁⁻¹ := by
  obtain ⟨hc, hj⟩ := gradient_data hU hΦ hx
  obtain ⟨hc', hj'⟩ := slice_data (k := k) (m := m) hc
  have hp : (blocks k m Φ x).toBlocks₁₁.PosDef :=
    (hpos x hx).submatrix (Fin.castAdd_injective k m)
  apply response_of_derivative hc' hp.isUnit
  intro v
  rw [← jacobianMatrix_mulVec_eq_fderiv _ _ (hc'.differentiableAt one_ne_zero), hj', hj,
    (hpos x hx).isHermitian.isSymm.eq]
  rfl

include hk hm in
/-- **Relaxed response.** For `k, m ≥ 1` and a `C²` potential with positive definite
Hessian on the open set `U`, at every `x ∈ U` there is a local inverse of the gradient.
The derivative of its first `k` coordinates at fixed last `m` intensities is the inverse
Schur complement of the last Hessian block. -/
lemma relaxed_response :
    let H := blocks k m Φ x
    let y := grad Φ x
    ∃ G : (Fin (k + m) → ℝ) → Fin (k + m) → ℝ,
      (∀ᶠ z in 𝓝 x, G (grad Φ z) = z) ∧ (∀ᶠ z in 𝓝 y, grad Φ (G z) = z) ∧
      ContDiffAt ℝ 1 G y ∧
      ∀ v, fderiv ℝ (firstSlice (k := k) (m := m) G y) (fun i => y (Fin.castAdd m i)) v =
        (schurComplement H.toBlocks₁₁ H.toBlocks₁₂ H.toBlocks₂₂)⁻¹ *ᵥ v := by
  intro H y
  obtain ⟨_, G, hl, hr, hc, hd⟩ := gradient_response (by omega) U hU Φ hΦ hpos x hx
  refine ⟨G, hl, hr, hc, ?_⟩
  obtain ⟨hs, hj⟩ := slice_data (k := k) (m := m) hc
  have he : jacobianMatrix G y = (hessianMatrix Φ x)⁻¹ := by
    ext i j
    rw [jacobianMatrix_apply_of_differentiableAt _ _ (hc.differentiableAt one_ne_zero), hd,
      Matrix.mulVec_single_one]
    rfl
  have hp : H.PosDef := (hpos x hx).submatrix finSumFinEquiv.injective
  intro v
  rw [← jacobianMatrix_mulVec_eq_fderiv _ _ (hs.differentiableAt one_ne_zero), hj, he,
    ← (block_facts hp).1]
  unfold H blocks
  rw [inv_reindex]
  rfl

omit hU hΦ in
/-- **Stability in Loewner order.** At every point of an open `C²` chart with positive
definite Hessian and two nonempty blocks, the relaxed response dominates the constrained
one. The Schur complement is positive definite and dominated by `A`. Either comparison
is an equality exactly for zero coupling. Only pointwise positivity is needed for these
matrix inequalities. -/
lemma response_orders (_hk : 1 ≤ k) (_hm : 1 ≤ m) (_hU : IsOpen U) (_hΦ : ContDiffOn ℝ 2 Φ U) :
    let H := blocks k m Φ x
    let A := H.toBlocks₁₁
    let B := H.toBlocks₁₂
    let S := schurComplement A B H.toBlocks₂₂
    H⁻¹.toBlocks₁₁ = S⁻¹ ∧ A⁻¹.PosDef ∧ (S⁻¹ - A⁻¹).PosSemidef ∧ S.PosDef ∧
    (A - S).PosSemidef ∧ (A⁻¹ = S⁻¹ ↔ B = 0) ∧ (S = A ↔ B = 0) :=
  block_facts ((hpos x hx).submatrix finSumFinEquiv.injective)

end Blocks

/-- The free indices for a scalar response. `J` lists the extensive coordinates kept fixed
among the last `m`. The first coordinate is always free. -/
def free (J : Finset (Fin m)) : Fin 1 ⊕ Fin m → Bool :=
  Sum.elim (fun _ => true) (fun j => !decide (j ∈ J))

/-- Response to the first intensity, with the extensive coordinates in `J` held fixed
and the other intensities fixed. The derivative interpretation is `mixed_response`. -/
def response (Φ : (Fin (1 + m) → ℝ) → ℝ) (x : Fin (1 + m) → ℝ) (J : Finset (Fin m)) : ℝ :=
  (padded (blocks 1 m Φ x) (free J))⁻¹ (Sum.inl 0) (Sum.inl 0)

/-- Clamp the fixed coordinates to the reference state `x`, retaining the free ones. -/
def clampState (p : I → Bool) (x z : I → ℝ) (i : I) : ℝ := if p i then z i else x i

/-- The free intensities evaluated at the clamped state. Auxiliary identity coordinates
let the free system be inverted without changing the index type. -/
def mixedChart (F : (I → ℝ) → I → ℝ) (p : I → Bool) (x z : I → ℝ) (i : I) : ℝ :=
  if p i then F (clampState p x z) i else z i

private lemma mixed_chart_data {F : (Fin n → ℝ) → Fin n → ℝ} {x : Fin n → ℝ}
    (hc : ContDiffAt ℝ 1 F x) (p : Fin n → Bool) :
    ContDiffAt ℝ 1 (mixedChart F p x) x ∧
    jacobianMatrix (mixedChart F p x) x = padded (jacobianMatrix F x) p := by
  have he : clampState p x x = x := by ext i; simp [clampState]
  constructor
  · have hu : ContDiffAt ℝ 1 (clampState p x) x := by
      apply contDiffAt_pi.mpr
      intro i
      by_cases hi : p i = true
      · simp only [clampState, ite_eq_left hi]; fun_prop
      · simp only [clampState, ite_eq_right hi]; exact contDiffAt_const
    have hf : ContDiffAt ℝ 1 F (clampState p x x) := he.symm ▸ hc
    apply contDiffAt_pi.mpr
    intro i
    by_cases hi : p i = true
    · simp only [mixedChart, hi, ↓reduceIte]
      exact contDiffAt_pi.mp (hf.comp x hu) i
    · simp only [mixedChart, ite_eq_right hi]
      fun_prop
  · ext i j
    rw [jacobianMatrix_apply]
    by_cases hi : p i = true
    · have hc' (t : ℝ) : clampState p x (x + t • Pi.single j (1 : ℝ)) =
          if p j then x + t • Pi.single j (1 : ℝ) else x := by
        funext l
        by_cases hl : l = j
        · subst l; by_cases h : p j = true <;> simp [clampState, h]
        · split <;> simp [clampState, hl]
      by_cases hj : p j = true
      · simp only [mixedChart, hi, hc', hj, padded, of_apply, Bool.and_self, ↓reduceIte,
          jacobianMatrix_apply]
      · have hij : i ≠ j := fun e => hj (e ▸ hi)
        simp [mixedChart, hi, hc', hj, padded, hij]
    · by_cases hij : i = j
      · subst i; simp [mixedChart, hi, padded]
      · simp [mixedChart, hi, padded, hij]

/-- **Mixed response derivative.** Let `m ≥ 1`, and let a `C²` potential on an open set
of `ℝ^{1+m}` have positive definite Hessian throughout. At any state `x` and for every set
`J` of the last `m` coordinates, there is a differentiable curve through `x` on which
those coordinates stay fixed, all other intensities except the first stay fixed and the
first intensity increases by `t`. The auxiliary mixed chart is locally `C¹` invertible with
inverse derivative the inverse of the identity-padded free block. The first extensive
coordinate has derivative `response` at `t = 0`. The same construction also works with an
empty last block. -/
lemma mixed_response (_hm : 1 ≤ m) (U : Set (Fin (1 + m) → ℝ)) (hU : IsOpen U)
    (Φ : (Fin (1 + m) → ℝ) → ℝ) (hΦ : ContDiffOn ℝ 2 Φ U)
    (hpos : ∀ z ∈ U, (hessianMatrix Φ z).PosDef) (x : Fin (1 + m) → ℝ) (hx : x ∈ U)
    (J : Finset (Fin m)) :
    let a := Fin.castAdd m (0 : Fin 1)
    HasResponse (mixedChart (grad Φ) (free J ∘ finSumFinEquiv.symm) x) x
      (padded (hessianMatrix Φ x) (free J ∘ finSumFinEquiv.symm))⁻¹ ∧
    ∃ z : ℝ → Fin (1 + m) → ℝ, z 0 = x ∧ ContDiffAt ℝ 1 z 0 ∧
      (∀ᶠ t in 𝓝 0, z t ∈ U ∧ grad Φ (z t) a = grad Φ x a + t ∧
        ∀ j : Fin m, (j ∈ J → z t (Fin.natAdd 1 j) = x (Fin.natAdd 1 j)) ∧
          (j ∉ J → grad Φ (z t) (Fin.natAdd 1 j) = grad Φ x (Fin.natAdd 1 j))) ∧
      HasDerivAt (fun t => z t a) (response Φ x J) 0 := by
  intro a
  let e : (Fin 1 ⊕ Fin m) ≃ Fin (1 + m) := finSumFinEquiv
  let p := free J ∘ e.symm
  let F := mixedChart (grad Φ) p x
  let M := padded (hessianMatrix Φ x) p
  have ha : p a = true := by
    change free J (e.symm (e (Sum.inl 0))) = true
    rw [e.symm_apply_apply]; rfl
  have hj (j : Fin m) : p (Fin.natAdd 1 j) = !decide (j ∈ J) := by
    change free J (e.symm (e (Sum.inr j))) = _
    rw [e.symm_apply_apply]; rfl
  obtain ⟨hg, he⟩ := gradient_data hU hΦ hx
  obtain ⟨hc, hm⟩ := mixed_chart_data hg p
  have hd : ∀ v, fderiv ℝ F x v = M *ᵥ v := by
    intro v
    rw [← jacobianMatrix_mulVec_eq_fderiv _ _ (hc.differentiableAt one_ne_zero), hm, he,
      (hpos x hx).isHermitian.isSymm.eq]
  have hi := response_of_derivative hc (padded_posDef (hpos x hx) p).isUnit hd
  refine ⟨hi, ?_⟩
  obtain ⟨_, G, hl, hr, hG, hder⟩ := hi
  let l := fun t : ℝ => F x + t • Pi.single a (1 : ℝ)
  have hl₀ : l 0 = F x := by simp [l]
  have hcl : ContDiffAt ℝ 1 l 0 := by unfold l; fun_prop
  have hcl' : ContinuousAt l 0 := hcl.continuousAt
  have hGl : ContDiffAt ℝ 1 G (l 0) := hl₀.symm ▸ hG
  have h₀ : (G ∘ l) 0 = x := by rw [Function.comp_apply, hl₀]; exact hl.self_of_nhds
  have hcurve := hGl.comp 0 hcl
  refine ⟨G ∘ l, h₀, hcurve, ?_, ?_⟩
  · have hh : ∀ᶠ t in 𝓝 (0 : ℝ), F (G (l t)) = l t :=
      hcl'.eventually (by rw [hl₀]; exact hr)
    filter_upwards [hh, hcurve.continuousAt.eventually (hU.eventually_mem (h₀.symm ▸ hx))]
      with t ht hu
    have heq : clampState p x (G (l t)) = G (l t) := by
      funext i
      by_cases hi : p i = true
      · simp [clampState, hi]
      have hia : i ≠ a := fun h => hi (h.symm ▸ ha)
      simpa [F, mixedChart, l, hi, hia, clampState] using (congrFun ht i).symm
    have base : clampState p x x = x := by ext i; simp [clampState]
    refine ⟨hu, ?_, fun j => ⟨fun hj' => ?_, fun hj' => ?_⟩⟩
    · simpa [F, mixedChart, l, ha, heq, base] using congrFun ht a
    · simpa [clampState, hj, hj'] using (congrFun heq (Fin.natAdd 1 j)).symm
    · have hne : Fin.natAdd 1 j ≠ a := by
        change e (Sum.inr j) ≠ e (Sum.inl 0)
        exact e.injective.ne (by simp)
      simpa [F, mixedChart, l, hj, hj', heq, base, hne] using congrFun ht (Fin.natAdd 1 j)
  · have hd₀ : HasDerivAt l (Pi.single a 1) 0 := by
      simpa [l] using ((hasDerivAt_id' (0 : ℝ)).smul_const
        (Pi.single a 1 : Fin (1 + m) → ℝ)).const_add (F x)
    have hv := hasDerivAt_pi.mp
      ((hGl.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt 0 hd₀) a
    have hM : padded (blocks 1 m Φ x) (free J) = M.submatrix e e := by
      ext i j
      simp [M, padded, blocks, reindex_apply, p, e]
    rw [hl₀, hder, mulVec_single_one] at hv
    rw [response, hM, inv_submatrix_equiv]
    exact hv

/-- **Extremal constraints.** For a `C²` potential with positive definite Hessian on an
open chart of dimension `1 + m`, `m ≥ 1`, the response at each point with no other
extensive coordinates fixed is the first diagonal entry of the inverse Hessian. Fixing
all the others gives the reciprocal of the first Hessian entry. The formulas only need
pointwise positivity. -/
lemma response_endpoints (_hm : 1 ≤ m) (U : Set (Fin (1 + m) → ℝ)) (_hU : IsOpen U)
    (Φ : (Fin (1 + m) → ℝ) → ℝ) (_hΦ : ContDiffOn ℝ 2 Φ U)
    (hpos : ∀ z ∈ U, (hessianMatrix Φ z).PosDef) (x : Fin (1 + m) → ℝ) (hx : x ∈ U) :
    let H := blocks 1 m Φ x
    response Φ x ∅ = H⁻¹ (Sum.inl 0) (Sum.inl 0) ∧
      response Φ x Finset.univ = (H (Sum.inl 0) (Sum.inl 0))⁻¹ := by
  intro H
  have hp : H.PosDef := (hpos x hx).submatrix finSumFinEquiv.injective
  constructor
  · have he : padded H (free ∅) = H := by
      ext i j
      cases i <;> cases j <;> simp [padded, free]
    exact congrArg (fun M => M⁻¹ (Sum.inl 0) (Sum.inl 0)) he
  · let p := free (Finset.univ : Finset (Fin m))
    let a : Fin 1 ⊕ Fin m := Sum.inl 0
    let u := (padded H p)⁻¹.col a
    obtain ⟨hz, hu⟩ := response_column hp (show p a = true from rfl)
    have hzero (j : Fin m) : u (Sum.inr j) = 0 := hz _ (by simp [p, free])
    have he : H a a * u a = 1 := by
      have h : (H *ᵥ u) a = (Pi.single a 1 : Fin 1 ⊕ Fin m → ℝ) a := hu a rfl
      simpa [mulVec, dotProduct, Fintype.sum_sum_type, hzero, a] using h
    exact (eq_inv_of_mul_eq_one_right he)

/-- **Nested constraints.** Let `Φ` be `C²` on an open chart in dimension `1 + m`,
`m ≥ 1`, with positive definite Hessian there. At every state and for `J ⊆ J'` among
the other coordinates, the response with `J` fixed is at least that with `J'` fixed,
which is strictly positive. Pointwise positivity suffices for the comparison. -/
lemma nested_response (_hm : 1 ≤ m) (U : Set (Fin (1 + m) → ℝ)) (_hU : IsOpen U)
    (Φ : (Fin (1 + m) → ℝ) → ℝ) (_hΦ : ContDiffOn ℝ 2 Φ U)
    (hpos : ∀ z ∈ U, (hessianMatrix Φ z).PosDef) (x : Fin (1 + m) → ℝ) (hx : x ∈ U)
    (J J' : Finset (Fin m)) (hle : J ⊆ J') :
    response Φ x J' ≤ response Φ x J ∧ 0 < response Φ x J' := by
  have hp : (blocks 1 m Φ x).PosDef := (hpos x hx).submatrix finSumFinEquiv.injective
  apply response_antitone hp _ (show free J' (Sum.inl 0) = true from rfl)
  rintro (i | j) hi
  · rfl
  · simp only [free, Sum.elim_inr, Bool.not_eq_true', decide_eq_false_iff_not] at hi ⊢
    exact mt (@hle j) hi

/-! ## E. Homogeneity -/

/-- **Degree-one homogeneity rules out an invertible Hessian.** Let `n ≥ 2` and `Φ` be
`C²` on an open set `U`. If `Φ (t z) = t Φ z` whenever `t > 0` and both points belong
to `U`, the Hessian at each `x ∈ U` is singular. This includes the origin if it belongs
to the chart. -/
lemma homogeneous_singular (hn : 2 ≤ n) (U : Set (Fin n → ℝ)) (hU : IsOpen U)
    (Φ : (Fin n → ℝ) → ℝ) (hΦ : ContDiffOn ℝ 2 Φ U)
    (hh : ∀ (z : Fin n → ℝ), z ∈ U → ∀ t : ℝ, 0 < t → t • z ∈ U → Φ (t • z) = t * Φ z)
    (x : Fin n → ℝ) (hx : x ∈ U) : (hessianMatrix Φ x).det = 0 := by
  by_contra hdet
  have : NeZero n := ⟨by omega⟩
  obtain ⟨hc, hj⟩ := gradient_data hU hΦ hx
  have hu : IsUnit (hessianMatrix Φ x)ᵀ := (Matrix.isUnit_transpose _).mpr
    ((isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet))
  have hd (v) : fderiv ℝ (grad Φ) x v = (hessianMatrix Φ x)ᵀ *ᵥ v := by
    rw [← jacobianMatrix_mulVec_eq_fderiv _ _ (hc.differentiableAt one_ne_zero), hj]
  obtain ⟨_, G, hl, _⟩ := response_of_derivative hc hu hd
  obtain ⟨V, hV, hopen, hxV⟩ := eventually_nhds_iff.mp (hl.and (hU.eventually_mem hx))
  have hne : ∀ᶠ z in 𝓝[≠] x, z ≠ x := self_mem_nhdsWithin
  obtain ⟨z, hz, hzx⟩ :=
    ((hopen.eventually_mem hxV).filter_mono nhdsWithin_le_nhds |>.and hne).exists
  obtain ⟨w, hw, hw0⟩ : ∃ w ∈ V, w ≠ (0 : Fin n → ℝ) := by
    by_cases hx0 : x = 0
    · exact ⟨z, hz, hx0 ▸ hzx⟩
    · exact ⟨x, hxV, hx0⟩
  have htw : ∀ᶠ t in 𝓝 (1 : ℝ), t • w ∈ V :=
    (continuousAt_id.smul continuousAt_const).eventually (hopen.eventually_mem (by simpa using hw))
  have hnear := (htw.and (lt_mem_nhds (show (0 : ℝ) < 1 by norm_num))).filter_mono
    (nhdsWithin_le_nhds (s := Set.Ioi (1 : ℝ)))
  obtain ⟨t, ⟨htw', ht⟩, ht1⟩ := (hnear.and self_mem_nhdsWithin).exists
  have hscale : (fun v => Φ (t • v)) =ᶠ[𝓝 w] t • Φ := by
    have hct : ContinuousAt (fun v : Fin n → ℝ => t • v) w := by fun_prop
    filter_upwards [hU.eventually_mem (hV w hw).2,
      hct.eventually (hU.eventually_mem (hV _ htw').2)]
      with v hv htv
    exact hh v hv t ht htv
  have hder := hscale.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp_smul, fderiv_const_smul_field] at hder
  have hg : grad Φ (t • w) = grad Φ w := by
    unfold grad pderiv
    rw [smul_right_injective _ ht.ne' hder]
  have heq := (hV _ htw').1.symm.trans ((congrArg G hg).trans (hV w hw).1)
  exact (show 1 < t from ht1).ne' (smul_left_injective ℝ hw0 (heq.trans (one_smul ℝ w).symm))

end PhyslibExt.Thermodynamics.ResponseBlocks

/-! ## F. Constrained and relaxed response formulas -/

namespace WantedExt.Chemistry.ThermodynamicsCoagulation

open PhyslibExt.Thermodynamics.ResponseBlocks

/-- **The Le Chatelier–Braun theorem (constrained and relaxed responses).** Let $k, m \ge 1$, let
$U \subseteq \mathbb{R}^{k+m}$ be open, and let $\Phi : \mathbb{R}^{k+m} \to \mathbb{R}$ be $C^2$ on
$U$ with positive definite Hessian matrix $\nabla^2 \Phi(x)$ at every $x \in U$; the Hessian
matrix has $(i, j)$ entry
$\frac{d}{ds}\big|_{s=0} \frac{d}{dt}\big|_{t=0} \Phi(x + s e_i + t e_j)$ for the standard basis
$e_1, \dots, e_{k+m}$. Write $x = (x_1, x_2)$ with $x_1 \in \mathbb{R}^k$ the first $k$
coordinates and $x_2 \in \mathbb{R}^m$ the last $m$, $y = \nabla \Phi(x) = (y_1, y_2)$ for the
conjugate intensities, and

$$\nabla^2 \Phi(x) = H = \begin{pmatrix} A & B \\ B^{\mathsf T} & C \end{pmatrix}$$

with $A$ the upper-left $k \times k$ block, $B$ the upper-right $k \times m$ block and $C$ the
lower-right $m \times m$ block. Let $S = A - B C^{-1} B^{\mathsf T}$. Then at every $x \in U$:

1. *constrained response:* the map $u \mapsto \partial_{x_1} \Phi(u, x_2)$ on $\mathbb{R}^k$, at
   the fixed value $x_2$, has a left inverse near $x_1$ that is differentiable at
   $\partial_{x_1} \Phi(x)$ with derivative the matrix $A^{-1}$; that is,
   $(\partial x_1 / \partial y_1)_{x_2} = A^{-1}$;
2. *relaxed response:* the gradient map $z \mapsto \nabla \Phi(z)$ has a left inverse near $x$
   that is differentiable at $\nabla \Phi(x)$ with derivative the matrix $H^{-1}$, and the
   upper-left $k \times k$ block of $H^{-1}$ is $S^{-1}$, so that
   $(\partial x_1 / \partial y_1)_{y_2} = S^{-1}$;
3. $A^{-1}$ and $S$ are positive definite, and $S^{-1} - A^{-1}$ and $A - S$ are positive
   semidefinite;
4. $A^{-1} = S^{-1}$ if and only if $B = 0$, and $S = A$ if and only if $B = 0$.

Here a left inverse near a point $p$ of a map $F$ is a map $g$ with $g(F(u)) = u$ for all $u$
near $p$.

Sources: T. Fujimoto, H. Hisamatsu and R. R. Ranade, *The Schur complements and the Le
Chatelier–Braun principle*, Kagawa University Economic Review 77 (2004), no. 3, 389–397,
https://kagawa-u.repo.nii.ac.jp/records/8119, Sec. 3, Theorem 1 (the Duncan identity, p. 391) and
Theorem 2 (the Banachiewicz formula for the inverse of a block matrix through a Schur complement,
p. 392), and Sec. 4, p. 393. For an invertible matrix with an invertible diagonal block, Theorem 2
there gives the corresponding diagonal block of the inverse as the inverse of the Schur complement
of the other diagonal block, and Theorem 1 writes the inverse of a principal submatrix as the
matching block of the full inverse minus a correction term, which Sec. 4 there reads as the exact Le
Chatelier–Braun shift between the two equilibria; Sec. 4 also notes that the Le Chatelier principle
is usually proved from the positive definiteness of the Hessian at equilibrium. The theorem for
positive definite Hessians is not stated in the sources read here; it is a target to prove. The
cited sources read here do not state the positive definite setting, the left inverses and their
derivatives in items 1 and 2, the definiteness claims of item 3 or the equivalences of item 4; they
are part of the statement to prove. -/
public theorem leChatelierBraun_schur_complement {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m)
    (U : Set (Fin (k + m) → ℝ)) (hU : IsOpen U) (Φ : (Fin (k + m) → ℝ) → ℝ)
    (hΦ : ContDiffOn ℝ 2 Φ U) (hpos : ∀ x ∈ U, (MetaMathlibExt.hessianMatrix Φ x).PosDef)
    (x : Fin (k + m) → ℝ) (hx : x ∈ U) :
    let H₀ := MetaMathlibExt.hessianMatrix Φ x
    let H : Matrix (Fin k ⊕ Fin m) (Fin k ⊕ Fin m) ℝ :=
      H₀.reindex finSumFinEquiv.symm finSumFinEquiv.symm
    let A := H.toBlocks₁₁
    let B := H.toBlocks₁₂
    let C := H.toBlocks₂₂
    let S := A - B * C⁻¹ * Bᵀ
    let grad : (Fin (k + m) → ℝ) → Fin (k + m) → ℝ := fun z i => fderiv ℝ Φ z (Pi.single i 1)
    let x₁ : Fin k → ℝ := fun i => x (Fin.castAdd m i)
    let x₂ : Fin m → ℝ := fun j => x (Fin.natAdd k j)
    let F₁ : (Fin k → ℝ) → Fin k → ℝ := fun u i => grad (Fin.append u x₂) (Fin.castAdd m i)
    (∃ g : (Fin k → ℝ) → Fin k → ℝ, (∀ᶠ u in 𝓝 x₁, g (F₁ u) = u) ∧
      ∃ L : (Fin k → ℝ) →L[ℝ] Fin k → ℝ, HasFDerivAt g L (F₁ x₁) ∧ ∀ v, L v = A⁻¹ *ᵥ v) ∧
    (∃ G : (Fin (k + m) → ℝ) → Fin (k + m) → ℝ, (∀ᶠ z in 𝓝 x, G (grad z) = z) ∧
      ∃ L : (Fin (k + m) → ℝ) →L[ℝ] Fin (k + m) → ℝ,
        HasFDerivAt G L (grad x) ∧ ∀ v, L v = H₀⁻¹ *ᵥ v) ∧
    (H⁻¹).toBlocks₁₁ = S⁻¹ ∧
    (A⁻¹).PosDef ∧ (S⁻¹ - A⁻¹).PosSemidef ∧ S.PosDef ∧ (A - S).PosSemidef ∧
    (A⁻¹ = S⁻¹ ↔ B = 0) ∧ (S = A ↔ B = 0) := by
  intro H₀ H A B C S g x₁ x₂ F₁
  obtain ⟨_, f, hl, _, hc, hd⟩ := constrained_response U hU Φ hΦ hpos x hx hk hm
  obtain ⟨_, G, hL, _, hC, hD⟩ := gradient_response (by omega) U hU Φ hΦ hpos x hx
  exact ⟨⟨f, hl, _, (hc.differentiableAt one_ne_zero).hasFDerivAt, hd⟩,
    ⟨G, hL, _, (hC.differentiableAt one_ne_zero).hasFDerivAt, hD⟩,
    response_orders U Φ hpos x hx hk hm hU hΦ⟩

/-- **The Le Chatelier–Braun theorem, scalar gap.** Let $m \ge 1$, let
$U \subseteq \mathbb{R}^{1+m}$ be open, and let $\Phi : \mathbb{R}^{1+m} \to \mathbb{R}$ be $C^2$ on
$U$ with positive definite Hessian matrix at every point of $U$ (the Hessian matrix has $(i, j)$
entry $\frac{d}{ds}\big|_{s=0} \frac{d}{dt}\big|_{t=0} \Phi(x + s e_i + t e_j)$). At $x \in U$
write the Hessian matrix as
$H = \begin{pmatrix} \alpha & B \\ B^{\mathsf T} & C \end{pmatrix}$ with $\alpha = H_{11}$, $B$ a
row of length $m$ and $C$ the lower-right $m \times m$ block, and let $s = B C^{-1} B^{\mathsf T}$.
Then $\alpha > 0$, $0 \le s < \alpha$, and

$$(H^{-1})_{11} - \alpha^{-1} = \frac{s}{\alpha(\alpha - s)} \ge 0 ,$$

the gap between the relaxed response $(\partial x_1 / \partial y_1)_{y_2} = (H^{-1})_{11}$ and the
constrained response $(\partial x_1 / \partial y_1)_{x_2} = \alpha^{-1}$.

Sources: T. Fujimoto, H. Hisamatsu and R. R. Ranade, *The Schur complements and the Le
Chatelier–Braun principle*, Kagawa University Economic Review 77 (2004), no. 3, 389–397,
https://kagawa-u.repo.nii.ac.jp/records/8119, Sec. 3, Theorem 1 (the Duncan identity, p. 391) and
Theorem 2 (the Banachiewicz block inverse, p. 392), for invertible matrices in general. The theorem
for positive definite Hessians is not stated in the sources read here; it is a target to prove. The
cited sources read here do not state the case of a one-dimensional first block, the bounds
$0 \le s < \alpha$ or the explicit formula for the gap; they are part of the statement to prove. -/
public theorem leChatelierBraun_scalar_gap {m : ℕ} (hm : 1 ≤ m)
    (U : Set (Fin (1 + m) → ℝ)) (hU : IsOpen U) (Φ : (Fin (1 + m) → ℝ) → ℝ)
    (hΦ : ContDiffOn ℝ 2 Φ U) (hpos : ∀ x ∈ U, (MetaMathlibExt.hessianMatrix Φ x).PosDef)
    (x : Fin (1 + m) → ℝ) (hx : x ∈ U) :
    let H : Matrix (Fin 1 ⊕ Fin m) (Fin 1 ⊕ Fin m) ℝ :=
      (MetaMathlibExt.hessianMatrix Φ x).reindex finSumFinEquiv.symm finSumFinEquiv.symm
    let α := H (Sum.inl 0) (Sum.inl 0)
    let B := H.toBlocks₁₂
    let C := H.toBlocks₂₂
    let s := (B * C⁻¹ * Bᵀ) 0 0
    0 < α ∧ 0 ≤ s ∧ s < α ∧ H⁻¹ (Sum.inl 0) (Sum.inl 0) - α⁻¹ = s / (α * (α - s)) ∧
      0 ≤ s / (α * (α - s)) := by
  intro H α B C s
  obtain ⟨he, _, _, hS, hgap, _⟩ := response_orders U Φ hpos x hx (le_refl 1) hm hU hΦ
  have hα : 0 < α := ((hpos x hx).submatrix finSumFinEquiv.injective).diag_pos
  have ha : 0 < α - s := hS.diag_pos (i := 0)
  have hs : 0 ≤ s := by
    have h₀ : 0 ≤ α - (α - s) := hgap.diag_nonneg (i := 0)
    rwa [sub_sub_cancel] at h₀
  refine ⟨hα, hs, sub_pos.mp ha, ?_, div_nonneg hs (mul_pos hα ha).le⟩
  have hval : H⁻¹ (Sum.inl 0) (Sum.inl 0) = (α - s)⁻¹ := by
    refine (congrFun₂ he 0 0).trans ?_
    rw [Matrix.inv_subsingleton, Matrix.diagonal_apply_eq, Ring.inverse_eq_inv]
    rfl
  rw [hval]
  field_simp
  ring

/-- **The Le Chatelier–Samuelson principle (nested constraints).** Let $m \ge 1$, let
$U \subseteq \mathbb{R}^{1+m}$ be open, and let $\Phi : \mathbb{R}^{1+m} \to \mathbb{R}$ be $C^2$ on
$U$ with positive definite Hessian matrix $H$ at every point of $U$ (with $(i, j)$ entry
$\frac{d}{ds}\big|_{s=0} \frac{d}{dt}\big|_{t=0} \Phi(x + s e_i + t e_j)$). Index the coordinates by
$1$ (the distinguished variable) and $2, \dots, m + 1$. For a set $J \subseteq \{2, \dots, m + 1\}$
let $F_J = \{1\} \cup (\{2, \dots, m + 1\} \setminus J)$ be the variables left free when $x_j$ is
held fixed for $j \in J$, and let the response

$$\Bigl(\frac{\partial x_1}{\partial y_1}\Bigr)_J = \bigl((H_J)^{-1}\bigr)_{11}$$

be the $(1, 1)$ entry of the inverse of the matrix $H_J$ that agrees with $H$ on the entries with
both indices in $F_J$ and with the identity matrix elsewhere. Then at every $x \in U$,
$(\partial x_1 / \partial y_1)_{\varnothing}$ is the $(1, 1)$ entry of $H^{-1}$,
$(\partial x_1 / \partial y_1)_{\{2, \dots, m + 1\}} = H_{11}^{-1}$, and for $J \subseteq J'$,

$$\Bigl(\frac{\partial x_1}{\partial y_1}\Bigr)_{J'} \le
\Bigl(\frac{\partial x_1}{\partial y_1}\Bigr)_J
\quad\text{and}\quad \Bigl(\frac{\partial x_1}{\partial y_1}\Bigr)_{J'} > 0 .$$

Sources: T. Fujimoto, H. Hisamatsu and R. R. Ranade, *The Schur complements and the Le
Chatelier–Braun principle*, Kagawa University Economic Review 77 (2004), no. 3, 389–397,
https://kagawa-u.repo.nii.ac.jp/records/8119, Sec. 3, Corollary 4 (p. 393), which states the nested
monotonicity of inverses of principal submatrices for M-matrices, and Remark 2 (p. 396), which
observes that for other matrices the effect of fixing several variables at once need not be the sum
of the effects predicted one at a time. The nested principle for positive definite Hessians is not
stated in the sources read here; it is a target to prove. The cited sources read here do not state
the positive definite case, the matrices $H_J$ or the inequalities between the responses; they are
part of the statement to prove. -/
public theorem leChatelierSamuelson_nested_constraints {m : ℕ} (hm : 1 ≤ m)
    (U : Set (Fin (1 + m) → ℝ)) (hU : IsOpen U) (Φ : (Fin (1 + m) → ℝ) → ℝ)
    (hΦ : ContDiffOn ℝ 2 Φ U) (hpos : ∀ x ∈ U, (MetaMathlibExt.hessianMatrix Φ x).PosDef)
    (x : Fin (1 + m) → ℝ) (hx : x ∈ U) :
    let H : Matrix (Fin 1 ⊕ Fin m) (Fin 1 ⊕ Fin m) ℝ :=
      (MetaMathlibExt.hessianMatrix Φ x).reindex finSumFinEquiv.symm finSumFinEquiv.symm
    let free : Finset (Fin m) → Fin 1 ⊕ Fin m → Bool := fun J =>
      Sum.elim (fun _ => true) (fun j => !decide (j ∈ J))
    let HJ : Finset (Fin m) → Matrix (Fin 1 ⊕ Fin m) (Fin 1 ⊕ Fin m) ℝ := fun J =>
      Matrix.of fun i j => if (free J i && free J j) = true then H i j else if i = j then 1 else 0
    let resp : Finset (Fin m) → ℝ := fun J => (HJ J)⁻¹ (Sum.inl 0) (Sum.inl 0)
    resp ∅ = H⁻¹ (Sum.inl 0) (Sum.inl 0) ∧
    resp Finset.univ = (H (Sum.inl 0) (Sum.inl 0))⁻¹ ∧
    ∀ J J' : Finset (Fin m), J ⊆ J' → resp J' ≤ resp J ∧ 0 < resp J' := by
  intro H free HJ resp
  obtain ⟨h₁, h₂⟩ := response_endpoints hm U hU Φ hΦ hpos x hx
  exact ⟨h₁, h₂, nested_response hm U hU Φ hΦ hpos x hx⟩

end WantedExt.Chemistry.ThermodynamicsCoagulation
