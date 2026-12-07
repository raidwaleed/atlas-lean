/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import MathlibExt.LinearAlgebra.Matrix.RealJordanForm
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.Polynomial.Basic

/-! # Real Jordan canonical form -/

@[expose] public section

namespace WantedExt.LinearAlgebra.RealJordanFormWanted

open MathlibExt.LinearAlgebra.Matrix.JordanNormalFormWanted (jordanBlock)
open MathlibExt.LinearAlgebra.Matrix.RealJordanForm
  (IsComplexForm realJordanBlock realJordanBlock_complex_split exists_complexForm)

/-- Data for one block in a real Jordan form, including the length of its chain. -/
inductive Block
  | real (a : ℝ) (length : ℕ)
  | pair (a b : ℝ) (length : ℕ)

/-- The real coordinates in a block: one coordinate per chain position for a real
root, and the real and imaginary coordinates at each position for a conjugate pair. -/
def Block.Index : Block → Type
  | .real _ k => Fin k
  | .pair _ _ k => Fin k × Fin 2

/-- The real matrix of one block. -/
noncomputable def Block.matrix (B : Block) : Matrix B.Index B.Index ℝ :=
  match B with
  | .real a k => jordanBlock k a
  | .pair a b k => realJordanBlock k a b

/-- Blocks have positive length. For a pair, the root with positive imaginary part
is used as the representative. -/
def Block.Valid : Block → Prop
  | .real _ k => 0 < k
  | .pair _ b k => 0 < b ∧ 0 < k

/-- An ordered family of valid blocks represents `A` when some real change of basis
conjugates its block diagonal matrix to `A`. -/
def IsRealForm {n r : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (blocks : Fin r → Block) : Prop :=
  (∀ i, (blocks i).Valid) ∧
    ∃ (e : (Σ i, (blocks i).Index) ≃ Fin n) (P : (Matrix (Fin n) (Fin n) ℝ)ˣ),
      A * P.val = P.val * Matrix.reindex e e (Matrix.blockDiagonal' fun i => (blocks i).matrix)

/-- Multiplicity of an exact block in a finite family. -/
noncomputable def multiplicity {r : ℕ} (blocks : Fin r → Block) (B : Block) : ℕ := by
  classical
  exact (Finset.univ.filter fun i => blocks i = B).card

/-- Number of complex Jordan blocks with the specified root and chain length. -/
noncomputable def complexMultiplicity {r : ℕ} (size : Fin r → ℕ) (root : Fin r → ℂ)
    (z : ℂ) (k : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter fun i => root i = z ∧ size i = k).card

/-- Nullity of the `k`-th power of a real square matrix, acting on column vectors. -/
noncomputable def powerNullity {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) : ℕ :=
  Module.finrank ℝ (LinearMap.ker (Matrix.toLinAlgEquiv' (A ^ k)))

section Helpers

open scoped BigOperators Matrix

private instance (B : Block) : Fintype B.Index := by
  cases B <;> dsimp [Block.Index] <;> infer_instance

private instance (B : Block) : DecidableEq B.Index := by
  cases B <;> dsimp [Block.Index] <;> infer_instance

private theorem reindex_mul_eq {ι κ R : Type*} [Fintype ι] [Fintype κ] [Semiring R]
    (e : ι ≃ κ) (M N : Matrix ι ι R) :
    Matrix.reindex e e M * Matrix.reindex e e N = Matrix.reindex e e (M * N) := by
  ext x y
  simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  exact Fintype.sum_equiv e.symm _ _ fun z => by simp

private theorem reindex_one_eq {ι κ R : Type*} [DecidableEq ι] [DecidableEq κ] [Zero R] [One R]
    (e : ι ≃ κ) : Matrix.reindex e e (1 : Matrix ι ι R) = 1 := by
  ext x y
  simp [Matrix.reindex_apply, Matrix.one_apply]

/-- Casting between `Fin a` and `Fin b` preserves the underlying `Nat` value. -/
private theorem fin_cast_val_eq {a b : ℕ} (h : Fin a = Fin b) (w : Fin a) :
    (cast h w).val = w.val := by
  have hab : a = b := by
    have e : Fin a ≃ Fin b := Equiv.cast h
    simpa using Fintype.card_congr e
  subst hab
  rfl

/-- Complex power nullity for a square matrix over `ℂ` on any finite index type. -/
private noncomputable def cPowerNullity {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) (k : ℕ) : ℕ :=
  Module.finrank ℂ (LinearMap.ker (Matrix.toLinAlgEquiv' (M ^ k)))

/-- Similarity over `ℂ` preserves `cPowerNullity`. -/
private theorem cPowerNullity_of_similar {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M N : Matrix ι ι ℂ} (P : (Matrix ι ι ℂ)ˣ) (h : M * P.val = P.val * N) (k : ℕ) :
    cPowerNullity M k = cPowerNullity N k := by
  have hpow : M ^ k * P.val = P.val * N ^ k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, pow_succ, mul_assoc, h, ← mul_assoc, ih, mul_assoc]
  have hker : LinearMap.ker (Matrix.toLinAlgEquiv' (N ^ k)) ≃ₗ[ℂ]
      LinearMap.ker (Matrix.toLinAlgEquiv' (M ^ k)) :=
    { toFun := fun v => ⟨P.val *ᵥ v.1, by
        rw [LinearMap.mem_ker]
        change (M ^ k) *ᵥ (P.val *ᵥ v.1) = 0
        rw [Matrix.mulVec_mulVec, hpow, ← Matrix.mulVec_mulVec]
        have hv : (N ^ k) *ᵥ v.1 = 0 := v.2
        rw [hv, Matrix.mulVec_zero]⟩
      invFun := fun w => ⟨P.inv *ᵥ w.1, by
        rw [LinearMap.mem_ker]
        change (N ^ k) *ᵥ (P.inv *ᵥ w.1) = 0
        have hw : (M ^ k) *ᵥ w.1 = 0 := w.2
        have h1 : P.val *ᵥ ((N ^ k) *ᵥ (P.inv *ᵥ w.1)) = 0 := by
          rw [Matrix.mulVec_mulVec, ← hpow, Matrix.mulVec_mulVec, mul_assoc, P.val_inv, mul_one]
          exact hw
        have h2 := congrArg (P.inv *ᵥ ·) h1
        simpa [Matrix.mulVec_mulVec] using h2⟩
      left_inv := fun v => Subtype.ext (by simp [Matrix.mulVec_mulVec])
      right_inv := fun w => Subtype.ext (by simp [Matrix.mulVec_mulVec])
      map_add' := fun u v => Subtype.ext (Matrix.mulVec_add _ _ _)
      map_smul' := fun c u => Subtype.ext (Matrix.mulVec_smul _ _ _) }
  exact hker.finrank_eq.symm

/-- Reindexing preserves `cPowerNullity`. -/
private theorem cPowerNullity_reindex {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (e : ι ≃ κ) (M : Matrix ι ι ℂ) (k : ℕ) :
    cPowerNullity (Matrix.reindex e e M) k = cPowerNullity M k := by
  have hpow : (Matrix.reindex e e M) ^ k = Matrix.reindex e e (M ^ k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, pow_succ, ih, reindex_mul_eq]
  unfold cPowerNullity
  rw [hpow]
  have hker : LinearMap.ker (Matrix.toLinAlgEquiv' (M ^ k)) ≃ₗ[ℂ]
      LinearMap.ker (Matrix.toLinAlgEquiv' (Matrix.reindex e e (M ^ k))) :=
    { toFun := fun v => ⟨v.1 ∘ e.symm, by
        rw [LinearMap.mem_ker]
        ext j
        change ((Matrix.reindex e e (M ^ k)) *ᵥ (v.1 ∘ e.symm)) j = 0
        have hv : (M ^ k) *ᵥ v.1 = 0 := v.2
        have hmul : ((Matrix.reindex e e (M ^ k)) *ᵥ (v.1 ∘ e.symm)) j =
            ((M ^ k) *ᵥ v.1) (e.symm j) := by
          simp only [Matrix.mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply,
            Function.comp_apply]
          exact Fintype.sum_equiv e.symm _ _ fun x => by simp
        rw [hmul, hv]; rfl⟩
      invFun := fun w => ⟨w.1 ∘ e, by
        rw [LinearMap.mem_ker]
        ext i
        have hw : (Matrix.reindex e e (M ^ k)) *ᵥ w.1 = 0 := w.2
        have hmul : ((M ^ k) *ᵥ (w.1 ∘ e)) i =
            ((Matrix.reindex e e (M ^ k)) *ᵥ w.1) (e i) := by
          simp only [Matrix.mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply,
            Function.comp_apply]
          exact Fintype.sum_equiv e _ _ fun x => by simp
        change ((M ^ k) *ᵥ (w.1 ∘ e)) i = 0
        rw [hmul, hw]; rfl⟩
      left_inv := fun v => Subtype.ext (by ext i; simp)
      right_inv := fun w => Subtype.ext (by ext j; simp)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact hker.finrank_eq.symm

/-- `cPowerNullity` is additive over `Matrix.blockDiagonal'`. -/
private theorem cPowerNullity_blockDiagonal' {ι : Type*} [Fintype ι] [DecidableEq ι]
    {o : ι → Type*} [∀ i, Fintype (o i)] [∀ i, DecidableEq (o i)]
    (M : ∀ i, Matrix (o i) (o i) ℂ) (k : ℕ) :
    cPowerNullity (Matrix.blockDiagonal' M) k = ∑ i, cPowerNullity (M i) k := by
  have hpow : (Matrix.blockDiagonal' M) ^ k = Matrix.blockDiagonal' (fun i => (M i) ^ k) := by
    induction k with
    | zero =>
      simp only [pow_zero]
      exact Matrix.blockDiagonal'_one.symm
    | succ k ih =>
      rw [pow_succ, ih, ← Matrix.blockDiagonal'_mul]
      rfl
  have hbd_mulVec : ∀ (B : ∀ i, Matrix (o i) (o i) ℂ) (v : (Σ i, o i) → ℂ) (i : ι) (j : o i),
      (Matrix.blockDiagonal' B *ᵥ v) ⟨i, j⟩ = (B i *ᵥ fun k => v ⟨i, k⟩) j := by
    intro B v i j
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sigma, Matrix.blockDiagonal'_apply]
    rw [Finset.sum_eq_single i]
    · simp
    · intro i' _ hi'
      refine Finset.sum_eq_zero fun k _ => ?_
      simp [hi'.symm]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  unfold cPowerNullity
  rw [hpow]
  have hker : LinearMap.ker (Matrix.toLinAlgEquiv' (Matrix.blockDiagonal' fun i => (M i) ^ k)) ≃ₗ[ℂ]
      ∀ i, LinearMap.ker (Matrix.toLinAlgEquiv' ((M i) ^ k)) :=
    { toFun := fun v i => ⟨fun j => v.1 ⟨i, j⟩, by
        rw [LinearMap.mem_ker]
        ext j
        change ((M i) ^ k *ᵥ fun k => v.1 ⟨i, k⟩) j = 0
        have hv : Matrix.blockDiagonal' (fun i => (M i) ^ k) *ᵥ v.1 = 0 := v.2
        have h0 := congrFun hv ⟨i, j⟩
        rw [hbd_mulVec] at h0
        exact h0⟩
      invFun := fun w => ⟨fun p => (w p.1).1 p.2, by
        rw [LinearMap.mem_ker]
        ext ⟨i, j⟩
        change (Matrix.blockDiagonal' (fun i => (M i) ^ k) *ᵥ fun p => (w p.1).1 p.2) ⟨i, j⟩ = 0
        rw [hbd_mulVec]
        have hw : ((M i) ^ k) *ᵥ (w i).1 = 0 := (w i).2
        exact congrFun hw j⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  rw [hker.finrank_eq, Module.finrank_pi_fintype]

private theorem re_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    (∑ i ∈ s, f i).re = ∑ i ∈ s, (f i).re :=
  map_sum Complex.reAddGroupHom f s

private theorem im_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    (∑ i ∈ s, f i).im = ∑ i ∈ s, (f i).im :=
  map_sum Complex.imAddGroupHom f s

/-- Extending scalars from `ℝ` to `ℂ` preserves power nullity. -/
private theorem powerNullity_eq_cPowerNullity {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    powerNullity M k = cPowerNullity (M.map Complex.ofRealHom) k := by
  have hpow : (M.map Complex.ofRealHom) ^ k = (M ^ k).map Complex.ofRealHom := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, pow_succ, ih, ← Matrix.map_mul]
  unfold powerNullity cPowerNullity
  rw [hpow]
  set N : Matrix (Fin n) (Fin n) ℝ := M ^ k
  let b := Module.finBasis ℝ (LinearMap.ker (Matrix.toLinAlgEquiv' N))
  let d := Module.finrank ℝ (LinearMap.ker (Matrix.toLinAlgEquiv' N))
  have hre : ∀ v : Fin n → ℂ, (N.map Complex.ofRealHom) *ᵥ v = 0 ↔
      N *ᵥ (fun j => (v j).re) = 0 ∧ N *ᵥ (fun j => (v j).im) = 0 := by
    intro v
    constructor
    · intro hv
      constructor <;> ext i
      · have hi := congrArg Complex.re (congrFun hv i)
        simpa [Matrix.mulVec, dotProduct, re_finset_sum] using hi
      · have hi := congrArg Complex.im (congrFun hv i)
        simpa [Matrix.mulVec, dotProduct, im_finset_sum] using hi
    · rintro ⟨h1, h2⟩
      ext i
      apply Complex.ext
      · have hi := congrFun h1 i
        simpa [Matrix.mulVec, dotProduct, re_finset_sum] using hi
      · have hi := congrFun h2 i
        simpa [Matrix.mulVec, dotProduct, im_finset_sum] using hi
  let lift (v : LinearMap.ker (Matrix.toLinAlgEquiv' N)) :
      LinearMap.ker (Matrix.toLinAlgEquiv' (N.map Complex.ofRealHom)) :=
    ⟨fun j => (v.1 j : ℂ), by
      rw [LinearMap.mem_ker]
      change (N.map Complex.ofRealHom) *ᵥ (fun j => (v.1 j : ℂ)) = 0
      rw [hre]
      refine ⟨?_, ?_⟩
      · exact v.2
      · ext i; simp [Matrix.mulVec, dotProduct]⟩
  have hli : LinearIndependent ℂ (fun i : Fin d => lift (b i)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h1 : ∀ j, ∑ r : Fin d, g r * ((b r).1 j : ℂ) = 0 := by
      intro j
      have h0 := congrFun (congrArg Subtype.val hg) j
      simpa [lift] using h0
    have hre0 : ∑ r : Fin d, (g r).re • b r = 0 := by
      ext j
      have := congrArg Complex.re (h1 j)
      simpa [re_finset_sum] using this
    have him0 : ∑ r : Fin d, (g r).im • b r = 0 := by
      ext j
      have := congrArg Complex.im (h1 j)
      simpa [im_finset_sum] using this
    have hgr := Fintype.linearIndependent_iff.mp b.linearIndependent (fun r => (g r).re) hre0 i
    have hgi := Fintype.linearIndependent_iff.mp b.linearIndependent (fun r => (g r).im) him0 i
    exact Complex.ext hgr hgi
  have hspan : ⊤ ≤ Submodule.span ℂ (Set.range fun i : Fin d => lift (b i)) := by
    intro v _
    have hv := (hre v.1).mp v.2
    let vr : LinearMap.ker (Matrix.toLinAlgEquiv' N) := ⟨fun j => (v.1 j).re, hv.1⟩
    let vi : LinearMap.ker (Matrix.toLinAlgEquiv' N) := ⟨fun j => (v.1 j).im, hv.2⟩
    have hvr := b.sum_repr vr
    have hvi := b.sum_repr vi
    have hveq : v = ∑ r : Fin d,
        ((b.repr vr r : ℂ) + Complex.I * (b.repr vi r : ℂ)) • lift (b r) := by
      ext j
      have hrj := congrFun (congrArg Subtype.val hvr) j
      have hij := congrFun (congrArg Subtype.val hvi) j
      simp only [Submodule.coe_sum, SetLike.val_smul, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul] at hrj hij ⊢
      apply Complex.ext
      · simpa [lift, vr, re_finset_sum] using hrj.symm
      · simpa [lift, vi, im_finset_sum] using hij.symm
    rw [hveq]
    exact Submodule.sum_mem _ fun r _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, rfl⟩)
  let bC : Module.Basis (Fin d) ℂ
      (LinearMap.ker (Matrix.toLinAlgEquiv' (N.map Complex.ofRealHom))) :=
    Module.Basis.mk hli hspan
  rw [Module.finrank_eq_card_basis bC, Fintype.card_fin]

/-- Complex conjugation preserves `cPowerNullity` for a real matrix shifted by `z`. -/
private theorem cPowerNullity_conj {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (z : ℂ) (k : ℕ) :
    cPowerNullity (A.map Complex.ofRealHom - z • 1) k =
      cPowerNullity (A.map Complex.ofRealHom - starRingEnd ℂ z • 1) k := by
  have hmap : ((A.map Complex.ofRealHom - z • 1) ^ k).map (starRingEnd ℂ) =
      (A.map Complex.ofRealHom - starRingEnd ℂ z • 1) ^ k := by
    have h1 : (A.map Complex.ofRealHom - z • 1).map (starRingEnd ℂ) =
        A.map Complex.ofRealHom - starRingEnd ℂ z • 1 := by
      ext i j
      by_cases hij : i = j <;> simp [hij]
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, pow_succ, Matrix.map_mul, ih, h1]
  unfold cPowerNullity
  let conjV : (Fin n → ℂ) ≃ₛₗ[starRingEnd ℂ] (Fin n → ℂ) :=
    { toFun := fun v j => starRingEnd ℂ (v j)
      invFun := fun v j => starRingEnd ℂ (v j)
      left_inv := fun v => by ext j; simp
      right_inv := fun v => by ext j; simp
      map_add' := fun u v => by ext j; simp
      map_smul' := fun c v => by ext j; simp }
  have hmul : ∀ (M : Matrix (Fin n) (Fin n) ℂ) (v : Fin n → ℂ),
      M.map (starRingEnd ℂ) *ᵥ conjV v = conjV (M *ᵥ v) := by
    intro M v
    ext i
    simp [Matrix.mulVec, dotProduct, conjV]
  have hker : LinearMap.ker (Matrix.toLinAlgEquiv' ((A.map Complex.ofRealHom - z • 1) ^ k))
      ≃ₛₗ[starRingEnd ℂ]
      LinearMap.ker (Matrix.toLinAlgEquiv'
        ((A.map Complex.ofRealHom - starRingEnd ℂ z • 1) ^ k)) :=
    { toFun := fun v => ⟨conjV v.1, by
        rw [LinearMap.mem_ker, ← hmap]
        change ((A.map Complex.ofRealHom - z • 1) ^ k).map (starRingEnd ℂ) *ᵥ conjV v.1 = 0
        rw [hmul]
        have hv : ((A.map Complex.ofRealHom - z • 1) ^ k) *ᵥ v.1 = 0 := v.2
        rw [hv, map_zero]⟩
      invFun := fun w => ⟨conjV w.1, by
        rw [LinearMap.mem_ker]
        change ((A.map Complex.ofRealHom - z • 1) ^ k) *ᵥ conjV w.1 = 0
        have hw : ((A.map Complex.ofRealHom - starRingEnd ℂ z • 1) ^ k) *ᵥ w.1 = 0 := w.2
        have hmap' : ((A.map Complex.ofRealHom - starRingEnd ℂ z • 1) ^ k).map (starRingEnd ℂ) =
            (A.map Complex.ofRealHom - z • 1) ^ k := by
          rw [← hmap, Matrix.map_map]
          ext i j; simp
        rw [← hmap', hmul, hw, map_zero]⟩
      left_inv := fun v => Subtype.ext (conjV.left_inv v.1)
      right_inv := fun w => Subtype.ext (conjV.right_inv w.1)
      map_add' := fun u v => Subtype.ext (conjV.map_add u.1 v.1)
      map_smul' := fun c v => Subtype.ext (conjV.map_smul' c v.1) }
  let b := Module.finBasis ℂ
    (LinearMap.ker (Matrix.toLinAlgEquiv' ((A.map Complex.ofRealHom - z • 1) ^ k)))
  let d := Module.finrank ℂ
    (LinearMap.ker (Matrix.toLinAlgEquiv' ((A.map Complex.ofRealHom - z • 1) ^ k)))
  have hli : LinearIndependent ℂ (fun i : Fin d => hker (b i)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h1 : hker (∑ r : Fin d, starRingEnd ℂ (g r) • b r) = 0 := by
      rw [map_sum]
      simpa [map_smulₛₗ] using hg
    have h2 : ∑ r : Fin d, starRingEnd ℂ (g r) • b r = 0 := hker.injective (by simpa using h1)
    have h3 := Fintype.linearIndependent_iff.mp b.linearIndependent
      (fun r => starRingEnd ℂ (g r)) h2 i
    simpa using congrArg (starRingEnd ℂ) h3
  have hspan : ⊤ ≤ Submodule.span ℂ (Set.range fun i : Fin d => hker (b i)) := by
    intro w _
    have hw : hker.symm w = ∑ r : Fin d, b.repr (hker.symm w) r • b r := (b.sum_repr _).symm
    have hw2 : w = ∑ r : Fin d, starRingEnd ℂ (b.repr (hker.symm w) r) • hker (b r) := by
      have := congrArg hker hw
      rw [hker.apply_symm_apply, map_sum] at this
      simpa [map_smulₛₗ] using this
    rw [hw2]
    exact Submodule.sum_mem _ fun r _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, rfl⟩)
  rw [Module.finrank_eq_card_basis (Module.Basis.mk hli hspan), Fintype.card_fin]

/-- Powers of the nilpotent Jordan block `jordanBlock m 0`. -/
private theorem jordanBlock_zero_pow (m : ℕ) :
    ∀ k : ℕ, (jordanBlock m (0 : ℂ)) ^ k =
      Matrix.of (fun i j : Fin m => if i.val + k = j.val then (1 : ℂ) else 0) := by
  intro k
  induction k with
  | zero =>
    ext i j
    simp [Matrix.one_apply, Fin.ext_iff]
  | succ k ih =>
    rw [pow_succ, ih]
    ext i j
    simp only [Matrix.mul_apply, Matrix.of_apply, jordanBlock]
    by_cases h : i.val + (k + 1) = j.val
    · simp only [h, ↓reduceIte]
      have hlt : i.val + k < m := by omega
      let t : Fin m := ⟨i.val + k, hlt⟩
      rw [Finset.sum_eq_single t]
      · have h2 : t.val + 1 = j.val := by dsimp [t]; omega
        have ht : i.val + k = t.val := rfl
        simp [h2, ht]
      · intro x _ hxt
        have hx : ¬ (i.val + k = x.val) := fun heq => hxt (Fin.ext heq.symm)
        simp [hx]
      · intro ht; exact absurd (Finset.mem_univ t) ht
    · simp only [h, ↓reduceIte]
      refine Finset.sum_eq_zero fun x _ => ?_
      by_cases hx : i.val + k = x.val
      · have hx2 : ¬ (x.val + 1 = j.val) := by omega
        simp [hx, hx2]
      · simp [hx]

/-- `jordanBlock m μ - z • 1 = jordanBlock m (μ - z)`. -/
private theorem jordanBlock_sub_smul (m : ℕ) (μ z : ℂ) :
    jordanBlock m μ - z • (1 : Matrix (Fin m) (Fin m) ℂ) = jordanBlock m (μ - z) := by
  ext i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, jordanBlock]
  by_cases h1 : i.val + 1 = j.val
  · have hne : i ≠ j := fun h => by subst h; omega
    simp [h1, hne]
  · by_cases h2 : i = j <;> simp [h1, h2]

/-- A Jordan block with nonzero diagonal entry is invertible. -/
private theorem isUnit_jordanBlock_of_ne_zero (m : ℕ) {μ : ℂ} (hμ : μ ≠ 0) :
    IsUnit (jordanBlock m μ) := by
  rw [Matrix.isUnit_iff_isUnit_det]
  have hut : (jordanBlock m μ).BlockTriangular id := by
    intro i j hij
    have hne : i ≠ j := ne_of_gt hij
    have h1 : ¬ (i.val + 1 = j.val) := by
      have : j.val < i.val := hij
      omega
    simp [jordanBlock, h1, hne]
  rw [Matrix.det_of_isUpperTriangular hut]
  have hdiag : ∀ i : Fin m, jordanBlock m μ i i = μ := fun i => by
    simp [jordanBlock]
  simp_rw [hdiag, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact isUnit_iff_ne_zero.mpr (pow_ne_zero m hμ)

/-- Nullity of `(jordanBlock m μ - z • 1) ^ k` is `min k m` if `μ = z`, else `0`. -/
private theorem cPowerNullity_jordanBlock_sub (m : ℕ) (μ z : ℂ) (k : ℕ) :
    cPowerNullity (jordanBlock m μ - z • 1) k = if μ = z then min k m else 0 := by
  rw [jordanBlock_sub_smul]
  by_cases hμz : μ = z
  · subst hμz
    simp only [↓reduceIte, sub_self]
    unfold cPowerNullity
    rw [jordanBlock_zero_pow]
    let S := {j : Fin m // j.val < k}
    let M0 : Matrix (Fin m) (Fin m) ℂ :=
      Matrix.of fun i j : Fin m => if i.val + k = j.val then (1 : ℂ) else 0
    have hmem : ∀ v : Fin m → ℂ, M0 *ᵥ v = 0 ↔ ∀ j : Fin m, k ≤ j.val → v j = 0 := by
      intro v
      constructor
      · intro hv j hj
        let i : Fin m := ⟨j.val - k, by omega⟩
        have hi := congrFun hv i
        simp only [M0, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply] at hi
        rw [Finset.sum_eq_single j] at hi
        · simpa [i, Nat.sub_add_cancel hj] using hi
        · intro x _ hxj
          have : ¬ (i.val + k = x.val) := by
            intro h; exact hxj (Fin.ext (by dsimp [i] at h; omega))
          simp [this]
        · intro hj'; exact absurd (Finset.mem_univ j) hj'
      · intro hv
        ext i
        simp only [M0, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
        refine Finset.sum_eq_zero fun j _ => ?_
        by_cases h : i.val + k = j.val
        · simp [h, hv j (by omega)]
        · simp [h]
    have hker : LinearMap.ker (Matrix.toLinAlgEquiv' M0) ≃ₗ[ℂ] (S → ℂ) :=
      { toFun := fun v j => v.1 j.1
        invFun := fun w => ⟨fun j => if hj : j.val < k then w ⟨j, hj⟩ else 0, by
          rw [LinearMap.mem_ker]
          change M0 *ᵥ _ = 0
          rw [hmem]
          intro j hj
          simp [not_lt.mpr hj]⟩
        left_inv := fun v => by
          ext j
          by_cases hj : j.val < k
          · simp [hj]
          · simp only [hj, ↓reduceDIte]
            exact ((hmem v.1).mp v.2 j (not_lt.mp hj)).symm
        right_inv := fun w => by ext j; simp [j.2]
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    rw [hker.finrank_eq, Module.finrank_pi_fintype]
    simp only [Module.finrank_self, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
    have hcard : Fintype.card S = min k m := by
      rw [Fintype.card_subtype]
      have hset : (Finset.univ.filter fun j : Fin m => j.val < k).card =
          (Finset.range (min k m)).card := by
        refine Finset.card_bij (fun j _ => j.val) ?_ ?_ ?_
        · intro j hj
          have h1 := (Finset.mem_filter.mp hj).2
          exact Finset.mem_range.mpr (lt_min h1 j.2)
        · intro a _ b _ h; exact Fin.ext h
        · intro x hx
          have h1 := Finset.mem_range.mp hx
          exact ⟨⟨x, lt_of_lt_of_le h1 (min_le_right k m)⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_lt_of_le h1 (min_le_left k m)⟩, rfl⟩
      rw [hset, Finset.card_range]
    exact hcard
  · simp only [hμz, ↓reduceIte]
    have hu : IsUnit ((jordanBlock m (μ - z)) ^ k) :=
      (isUnit_jordanBlock_of_ne_zero m (sub_ne_zero.mpr hμz)).pow k
    obtain ⟨U, hU⟩ := hu
    unfold cPowerNullity
    have hker : LinearMap.ker (Matrix.toLinAlgEquiv' ((jordanBlock m (μ - z)) ^ k)) = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro v hv
      rw [LinearMap.mem_ker] at hv
      have hv' : (jordanBlock m (μ - z)) ^ k *ᵥ v = 0 := hv
      have h1 : U.inv *ᵥ (U.val *ᵥ v) = 0 := by
        rw [hU]; simpa using congrArg (U.inv *ᵥ ·) hv'
      simpa [Matrix.mulVec_mulVec] using h1
    rw [hker, finrank_bot]

/-- Multiplying on the right by an invertible matrix preserves `finrank` of kernel. -/
private theorem finrank_ker_mul_unit {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) (U : (Matrix ι ι ℂ)ˣ) :
    Module.finrank ℂ (LinearMap.ker (Matrix.toLinAlgEquiv' (M * U.val))) =
      Module.finrank ℂ (LinearMap.ker (Matrix.toLinAlgEquiv' M)) := by
  have hker : LinearMap.ker (Matrix.toLinAlgEquiv' (M * U.val)) ≃ₗ[ℂ]
      LinearMap.ker (Matrix.toLinAlgEquiv' M) :=
    { toFun := fun v => ⟨U.val *ᵥ v.1, by
        rw [LinearMap.mem_ker]
        have hv : (M * U.val) *ᵥ v.1 = 0 := v.2
        simpa [Matrix.mulVec_mulVec] using hv⟩
      invFun := fun w => ⟨U.inv *ᵥ w.1, by
        rw [LinearMap.mem_ker]
        have hw : M *ᵥ w.1 = 0 := w.2
        change (M * U.val) *ᵥ (U.inv *ᵥ w.1) = 0
        rw [Matrix.mulVec_mulVec, mul_assoc, U.val_inv, mul_one, hw]⟩
      left_inv := fun v => Subtype.ext (by simp [Matrix.mulVec_mulVec])
      right_inv := fun w => Subtype.ext (by simp [Matrix.mulVec_mulVec])
      map_add' := fun u v => Subtype.ext (Matrix.mulVec_add _ _ _)
      map_smul' := fun c u => Subtype.ext (Matrix.mulVec_smul _ _ _) }
  exact hker.finrank_eq

/-- Nullity of `((jordanBlock m μ - a • 1)^2 + b^2 • 1)^k` for `b > 0`. -/
private theorem cPowerNullity_jordanBlock_quad (m : ℕ) (μ : ℂ) (a b : ℝ) (hb : 0 < b) (k : ℕ) :
    cPowerNullity ((jordanBlock m μ - (a : ℂ) • 1) ^ 2 + ((b : ℂ) ^ 2) • 1) k =
      (if μ = (a : ℂ) + b * Complex.I then min k m else 0) +
      (if μ = (a : ℂ) - b * Complex.I then min k m else 0) := by
  let z1 : ℂ := (a : ℂ) + b * Complex.I
  let z2 : ℂ := (a : ℂ) - b * Complex.I
  have hne : z1 ≠ z2 := by
    intro h
    have him := congrArg Complex.im h
    simp [z1, z2] at him
    linarith
  have hfac : (jordanBlock m μ - (a : ℂ) • 1) ^ 2 + ((b : ℂ) ^ 2) • 1 =
      (jordanBlock m μ - z1 • 1) * (jordanBlock m μ - z2 • 1) := by
    ext i j
    rw [pow_two (jordanBlock m μ - (a : ℂ) • 1)]
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, z1, z2]
    have hsum : ∀ x : Fin m,
        (jordanBlock m μ i x - (a : ℂ) * (if i = x then 1 else 0)) *
            (jordanBlock m μ x j - (a : ℂ) * (if x = j then 1 else 0)) -
          (jordanBlock m μ i x - ((a : ℂ) + (b : ℂ) * Complex.I) * (if i = x then 1 else 0)) *
            (jordanBlock m μ x j - ((a : ℂ) - (b : ℂ) * Complex.I) * (if x = j then 1 else 0)) =
        (b : ℂ) * Complex.I * (if i = x then 1 else 0) * jordanBlock m μ x j -
          (b : ℂ) * Complex.I * jordanBlock m μ i x * (if x = j then 1 else 0) -
          (b : ℂ) ^ 2 * (if i = x then 1 else 0) * (if x = j then 1 else 0) := by
      intro x
      ring_nf
      rw [Complex.I_sq]
      ring
    have hdiff : (∑ x : Fin m, (jordanBlock m μ i x - (a : ℂ) * (if i = x then 1 else 0)) *
          (jordanBlock m μ x j - (a : ℂ) * (if x = j then 1 else 0))) -
        (∑ x : Fin m,
          (jordanBlock m μ i x - ((a : ℂ) + (b : ℂ) * Complex.I) * (if i = x then 1 else 0)) *
            (jordanBlock m μ x j - ((a : ℂ) - (b : ℂ) * Complex.I) * (if x = j then 1 else 0))) =
        -((b : ℂ) ^ 2 * (if i = j then 1 else 0)) := by
      rw [← Finset.sum_sub_distrib]
      simp_rw [hsum, Finset.sum_sub_distrib]
      have s1 : ∑ x : Fin m, (b : ℂ) * Complex.I * (if i = x then 1 else 0) * jordanBlock m μ x j =
          (b : ℂ) * Complex.I * jordanBlock m μ i j := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro x _ hxi; simp [Ne.symm hxi]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      have s2 : ∑ x : Fin m, (b : ℂ) * Complex.I * jordanBlock m μ i x * (if x = j then 1 else 0) =
          (b : ℂ) * Complex.I * jordanBlock m μ i j := by
        rw [Finset.sum_eq_single j]
        · simp
        · intro x _ hxj; simp [hxj]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      have s3 : ∑ x : Fin m, (b : ℂ) ^ 2 * (if i = x then 1 else 0) * (if x = j then 1 else 0) =
          (b : ℂ) ^ 2 * (if i = j then 1 else 0) := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro x _ hxi; simp [Ne.symm hxi]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      rw [s1, s2, s3]
      ring
    exact eq_of_sub_eq_zero (by rw [add_sub_right_comm, hdiff, neg_add_cancel])
  have hcomm : Commute (jordanBlock m μ - z1 • 1) (jordanBlock m μ - z2 • 1) := by
    rw [Commute, SemiconjBy]
    simp only [sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one, smul_smul,
      mul_comm z1 z2]
    abel
  have hpow : ((jordanBlock m μ - (a : ℂ) • 1) ^ 2 + ((b : ℂ) ^ 2) • 1) ^ k =
      (jordanBlock m μ - z1 • 1) ^ k * (jordanBlock m μ - z2 • 1) ^ k := by
    rw [hfac, hcomm.mul_pow]
  have hne' : (a : ℂ) + b * Complex.I ≠ (a : ℂ) - b * Complex.I := hne
  unfold cPowerNullity
  rw [hpow]
  by_cases h1 : μ = z1
  · have h2 : μ ≠ z2 := fun h => hne (h1.symm.trans h)
    have h1' : μ = (a : ℂ) + b * Complex.I := h1
    simp only [h1', hne', ↓reduceIte, add_zero]
    have hu : IsUnit ((jordanBlock m z1 - z2 • 1) ^ k) := by
      rw [jordanBlock_sub_smul]
      exact (isUnit_jordanBlock_of_ne_zero m (sub_ne_zero.mpr (h1 ▸ h2))).pow k
    obtain ⟨U, hU⟩ := hu
    rw [h1, ← hU, finrank_ker_mul_unit]
    have := cPowerNullity_jordanBlock_sub m z1 z1 k
    simpa [cPowerNullity] using this
  · by_cases h2 : μ = z2
    · have h2' : μ = (a : ℂ) - b * Complex.I := h2
      simp only [h2', hne'.symm, ↓reduceIte, zero_add]
      have hu : IsUnit ((jordanBlock m z2 - z1 • 1) ^ k) := by
        rw [jordanBlock_sub_smul]
        exact (isUnit_jordanBlock_of_ne_zero m (sub_ne_zero.mpr (h2 ▸ h1))).pow k
      obtain ⟨U, hU⟩ := hu
      rw [hcomm.pow_pow k k, h2, ← hU, finrank_ker_mul_unit]
      have := cPowerNullity_jordanBlock_sub m z2 z2 k
      simpa [cPowerNullity] using this
    · have h1' : μ ≠ (a : ℂ) + b * Complex.I := h1
      have h2' : μ ≠ (a : ℂ) - b * Complex.I := h2
      simp only [h1', h2', ↓reduceIte, add_zero]
      have hu1 : IsUnit ((jordanBlock m μ - z1 • 1) ^ k) := by
        rw [jordanBlock_sub_smul]
        exact (isUnit_jordanBlock_of_ne_zero m (sub_ne_zero.mpr h1)).pow k
      have hu2 : IsUnit ((jordanBlock m μ - z2 • 1) ^ k) := by
        rw [jordanBlock_sub_smul]
        exact (isUnit_jordanBlock_of_ne_zero m (sub_ne_zero.mpr h2)).pow k
      obtain ⟨U, hU⟩ := hu1.mul hu2
      rw [← hU]
      have hker : LinearMap.ker (Matrix.toLinAlgEquiv' U.val) = ⊥ := by
        rw [Submodule.eq_bot_iff]
        intro v hv
        rw [LinearMap.mem_ker] at hv
        have hv' : U.val *ᵥ v = 0 := hv
        have h1'' : U.inv *ᵥ (U.val *ᵥ v) = 0 := by simpa using congrArg (U.inv *ᵥ ·) hv'
        simpa [Matrix.mulVec_mulVec] using h1''
      rw [hker, finrank_bot]

/-- In any complex Jordan form, `2 d_k = d_{k-1} + d_{k+1} + complexMultiplicity`. -/
private theorem complexForm_nullity_formula {n s : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {size : Fin s → ℕ} {root : Fin s → ℂ} (hcf : IsComplexForm A size root)
    (z : ℂ) (k : ℕ) (hk : 0 < k) :
    let d := cPowerNullity (A.map Complex.ofRealHom - z • 1)
    2 * d k = d (k - 1) + d (k + 1) + complexMultiplicity size root z k := by
  obtain ⟨_, e, P, hP⟩ := hcf
  have h1 : Matrix.reindex e e (Matrix.blockDiagonal' fun i => jordanBlock (size i) (root i)) -
      z • (1 : Matrix (Fin n) (Fin n) ℂ) =
      Matrix.reindex e e
        (Matrix.blockDiagonal' fun i => jordanBlock (size i) (root i) - z • 1) := by
    rw [← reindex_one_eq e, ← Matrix.blockDiagonal'_one]
    ext x y
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
      Matrix.blockDiagonal'_apply]
    split_ifs <;> simp
  have hsim : (A.map Complex.ofRealHom - z • 1) * P.val =
      P.val * Matrix.reindex e e
        (Matrix.blockDiagonal' fun i => jordanBlock (size i) (root i) - z • 1) := by
    rw [← h1, sub_mul, mul_sub, hP, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one]
  have hd : ∀ j : ℕ, cPowerNullity (A.map Complex.ofRealHom - z • 1) j =
      ∑ i : Fin s, if root i = z then min j (size i) else 0 := by
    intro j
    rw [cPowerNullity_of_similar P hsim j, cPowerNullity_reindex, cPowerNullity_blockDiagonal']
    refine Finset.sum_congr rfl fun i _ => cPowerNullity_jordanBlock_sub (size i) (root i) z j
  dsimp only
  rw [hd k, hd (k - 1), hd (k + 1), complexMultiplicity, Finset.card_filter,
    Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hrz : root i = z
  · simp only [hrz, ↓reduceIte, true_and]
    by_cases hsk : size i = k <;> simp [hsk] <;> omega
  · simp [hrz]

/-- In any complex Jordan form, the quadratic-factor nullity formula for `a ± b I` (`b > 0`). -/
private theorem complexForm_quad_nullity_formula {n s : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {size : Fin s → ℕ} {root : Fin s → ℂ} (hcf : IsComplexForm A size root)
    (a b : ℝ) (hb : 0 < b) (k : ℕ) (hk : 0 < k) :
    let d := cPowerNullity ((A.map Complex.ofRealHom - (a : ℂ) • 1) ^ 2 + ((b : ℂ) ^ 2) • 1)
    2 * d k = d (k - 1) + d (k + 1) +
      complexMultiplicity size root ((a : ℂ) + b * Complex.I) k +
      complexMultiplicity size root ((a : ℂ) - b * Complex.I) k := by
  obtain ⟨_, e, P, hP⟩ := hcf
  let J := Matrix.reindex e e (Matrix.blockDiagonal' fun i => jordanBlock (size i) (root i))
  have hsim1 : (A.map Complex.ofRealHom - (a : ℂ) • 1) * P.val = P.val * (J - (a : ℂ) • 1) := by
    rw [sub_mul, mul_sub, hP, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one]
  have hsim2 : ((A.map Complex.ofRealHom - (a : ℂ) • 1) ^ 2 + ((b : ℂ) ^ 2) • 1) * P.val =
      P.val * ((J - (a : ℂ) • 1) ^ 2 + ((b : ℂ) ^ 2) • 1) := by
    rw [add_mul, mul_add, pow_two, mul_assoc, hsim1, ← mul_assoc, hsim1, mul_assoc, ← pow_two,
      Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one]
  have hJquad : (J - (a : ℂ) • 1) ^ 2 + ((b : ℂ) ^ 2) • 1 =
      Matrix.reindex e e (Matrix.blockDiagonal' fun i =>
        (jordanBlock (size i) (root i) - (a : ℂ) • 1) ^ 2 + ((b : ℂ) ^ 2) • 1) := by
    have h1 : J - (a : ℂ) • 1 =
        Matrix.reindex e e (Matrix.blockDiagonal' fun i =>
          jordanBlock (size i) (root i) - (a : ℂ) • 1) := by
      dsimp only [J]
      rw [← reindex_one_eq e, ← Matrix.blockDiagonal'_one]
      ext x y
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
        Matrix.blockDiagonal'_apply]
      split_ifs <;> simp
    rw [h1, pow_two, reindex_mul_eq, ← Matrix.blockDiagonal'_mul, ← reindex_one_eq e,
      ← Matrix.blockDiagonal'_one]
    ext x y
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
      Matrix.blockDiagonal'_apply, pow_two]
    split_ifs <;> simp
  have hd : ∀ j : ℕ,
      cPowerNullity ((A.map Complex.ofRealHom - (a : ℂ) • 1) ^ 2 + ((b : ℂ) ^ 2) • 1) j =
      ∑ i : Fin s,
        ((if root i = (a : ℂ) + b * Complex.I then min j (size i) else 0) +
         (if root i = (a : ℂ) - b * Complex.I then min j (size i) else 0)) := by
    intro j
    rw [cPowerNullity_of_similar P hsim2 j, hJquad, cPowerNullity_reindex,
      cPowerNullity_blockDiagonal']
    refine Finset.sum_congr rfl fun i _ =>
      cPowerNullity_jordanBlock_quad (size i) (root i) a b hb j
  have hne : (a : ℂ) + b * Complex.I ≠ (a : ℂ) - b * Complex.I := by
    intro h
    have him := congrArg Complex.im h
    simp at him
    linarith
  dsimp only
  rw [hd k, hd (k - 1), hd (k + 1), complexMultiplicity, complexMultiplicity,
    Finset.card_filter, Finset.card_filter, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h1 : root i = (a : ℂ) + b * Complex.I
  · simp only [h1, hne, ↓reduceIte, add_zero, true_and, false_and]
    by_cases hsk : size i = k <;> simp [hsk] <;> omega
  · by_cases h2 : root i = (a : ℂ) - b * Complex.I
    · simp only [h2, hne.symm, ↓reduceIte, zero_add, add_zero, true_and, false_and]
      by_cases hsk : size i = k <;> simp [hsk] <;> omega
    · simp [h1, h2]

/-- Complexifying a real Jordan form yields a complex Jordan form with matching multiplicities. -/
private theorem isComplexForm_of_isRealForm {n r : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {blocks : Fin r → Block} (hrf : IsRealForm A blocks) :
    ∃ (s : ℕ) (size : Fin s → ℕ) (root : Fin s → ℂ),
      IsComplexForm A size root ∧
      (∀ (a : ℝ) (k : ℕ),
        complexMultiplicity size root (a : ℂ) k = multiplicity blocks (.real a k)) ∧
      (∀ (a b : ℝ) (k : ℕ), 0 < b →
        complexMultiplicity size root ((a : ℂ) + b * Complex.I) k =
          multiplicity blocks (.pair a b k) ∧
        complexMultiplicity size root ((a : ℂ) - b * Complex.I) k =
          multiplicity blocks (.pair a b k)) := by
  classical
  obtain ⟨hvalid, e, P, hP⟩ := hrf
  let pieceType (B : Block) : Type := match B with | .real _ _ => Unit | .pair _ _ _ => Fin 2
  have (B : Block) : Fintype (pieceType B) := by
    cases B <;> dsimp [pieceType] <;> infer_instance
  let (B : Block) : DecidableEq (pieceType B) :=
    match B with | .real _ _ => inferInstance | .pair _ _ _ => inferInstance
  let pieceSize (B : Block) : pieceType B → ℕ :=
    match B with | .real _ k => fun _ => k | .pair _ _ k => fun _ => k
  let pieceRoot (B : Block) : pieceType B → ℂ :=
    match B with
    | .real a _ => fun _ => (a : ℂ)
    | .pair a b _ => fun q => ![(a : ℂ) + b * Complex.I, (a : ℂ) - b * Complex.I] q
  have hsplit : ∀ B : Block,
      ∃ (Q : (Matrix B.Index B.Index ℂ)ˣ) (f : (Σ p : pieceType B, Fin (pieceSize B p)) ≃ B.Index),
        B.matrix.map Complex.ofRealHom * Q.val =
          Q.val * Matrix.reindex f f
            (Matrix.blockDiagonal' fun p => jordanBlock (pieceSize B p) (pieceRoot B p)) := by
    intro B
    cases B with
    | real a k =>
      let fReal : (Σ p : pieceType (.real a k), Fin (pieceSize (.real a k) p)) ≃
          (Block.real a k).Index :=
        { toFun := fun p => p.2
          invFun := fun x => ⟨(), x⟩
          left_inv := fun ⟨(), _⟩ => rfl
          right_inv := fun _ => rfl }
      refine ⟨1, fReal, ?_⟩
      rw [Units.val_one, mul_one, one_mul]
      ext i j
      rw [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.blockDiagonal'_apply]
      have hl : (Block.real a k).matrix.map Complex.ofRealHom i j =
          Complex.ofRealHom (jordanBlock k a i j) := rfl
      refine hl.trans ?_
      change Complex.ofRealHom (jordanBlock k a i j) =
        if _ : (() : Unit) = () then jordanBlock k (a : ℂ) i j else 0
      simp only [↓reduceDIte, jordanBlock]
      split_ifs <;> simp
    | pair a b k =>
      obtain ⟨Q, hQu, hQeq⟩ := realJordanBlock_complex_split k a b
      obtain ⟨U, rfl⟩ := hQu
      let f : (Σ p : pieceType (.pair a b k), Fin (pieceSize (.pair a b k) p)) ≃
          (Block.pair a b k).Index :=
        { toFun := fun p => (p.2, p.1)
          invFun := fun p => ⟨p.2, p.1⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      refine ⟨U, f, ?_⟩
      change (realJordanBlock k a b).map Complex.ofRealHom * U.val = _
      rw [hQeq]
      congr 1
  choose Q f hQ using fun i : Fin r => hsplit (blocks i)
  let s := Fintype.card (Σ i : Fin r, pieceType (blocks i))
  let eIdx : (Σ i : Fin r, pieceType (blocks i)) ≃ Fin s := Fintype.equivFin _
  let size : Fin s → ℕ := fun j => pieceSize (blocks (eIdx.symm j).1) (eIdx.symm j).2
  let root : Fin s → ℂ := fun j => pieceRoot (blocks (eIdx.symm j).1) (eIdx.symm j).2
  let e1 : (Σ j : Fin s, Fin (size j)) ≃
      (Σ p : (Σ i : Fin r, pieceType (blocks i)), Fin (pieceSize (blocks p.1) p.2)) :=
    { toFun := fun ⟨j, t⟩ => ⟨eIdx.symm j, t⟩
      invFun := fun ⟨p, t⟩ =>
        ⟨eIdx p, cast (congrArg Fin (by dsimp [size]; rw [eIdx.symm_apply_apply])) t⟩
      left_inv := fun ⟨j, t⟩ => by
        refine Sigma.ext (eIdx.apply_symm_apply j) ?_
        exact cast_heq _ _
      right_inv := fun ⟨p, t⟩ => by
        refine Sigma.ext (eIdx.symm_apply_apply p) ?_
        exact (cast_heq _ _).trans HEq.rfl }
  let e2 : (Σ p : (Σ i : Fin r, pieceType (blocks i)), Fin (pieceSize (blocks p.1) p.2)) ≃
      (Σ i : Fin r, Σ p : pieceType (blocks i), Fin (pieceSize (blocks i) p)) :=
    { toFun := fun ⟨⟨i, p⟩, t⟩ => ⟨i, p, t⟩
      invFun := fun ⟨i, p, t⟩ => ⟨⟨i, p⟩, t⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let e3 : (Σ i : Fin r, Σ p : pieceType (blocks i), Fin (pieceSize (blocks i) p)) ≃
      (Σ i : Fin r, (blocks i).Index) :=
    { toFun := fun ⟨i, x⟩ => ⟨i, f i x⟩
      invFun := fun ⟨i, y⟩ => ⟨i, (f i).symm y⟩
      left_inv := fun ⟨i, x⟩ => by simp
      right_inv := fun ⟨i, y⟩ => by simp }
  let eTot : (Σ j : Fin s, Fin (size j)) ≃ Fin n := ((e1.trans e2).trans e3).trans e
  let Qbig : (Matrix (Fin n) (Fin n) ℂ)ˣ :=
    { val := Matrix.reindex e e (Matrix.blockDiagonal' fun i => (Q i).val)
      inv := Matrix.reindex e e (Matrix.blockDiagonal' fun i => (Q i).inv)
      val_inv := by
        rw [reindex_mul_eq, ← Matrix.blockDiagonal'_mul]
        have : (fun i => (Q i).val * (Q i).inv) = 1 := funext fun i => (Q i).val_inv
        rw [this, Matrix.blockDiagonal'_one, reindex_one_eq]
      inv_val := by
        rw [reindex_mul_eq, ← Matrix.blockDiagonal'_mul]
        have : (fun i => (Q i).inv * (Q i).val) = 1 := funext fun i => (Q i).inv_val
        rw [this, Matrix.blockDiagonal'_one, reindex_one_eq] }
  let PC : (Matrix (Fin n) (Fin n) ℂ)ˣ :=
    { val := P.val.map Complex.ofRealHom
      inv := P.inv.map Complex.ofRealHom
      val_inv := by
        rw [← Matrix.map_mul, P.val_inv]
        ext i j; by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
      inv_val := by
        rw [← Matrix.map_mul, P.inv_val]
        ext i j; by_cases hij : i = j <;> simp [Matrix.one_apply, hij] }
  have hpiece_pos : ∀ (B : Block) (q : pieceType B), B.Valid → 0 < pieceSize B q := by
    intro B q hv
    cases B with
    | real a k => exact hv
    | pair a b k => exact hv.2
  have hcf : IsComplexForm A size root := by
    refine ⟨fun j => hpiece_pos _ _ (hvalid _), eTot, PC * Qbig, ?_⟩
    · have hPC : A.map Complex.ofRealHom * PC.val =
          PC.val * Matrix.reindex e e
            (Matrix.blockDiagonal' fun i => (blocks i).matrix.map Complex.ofRealHom) := by
        have h1 := congrArg (Matrix.map · Complex.ofRealHom) hP
        rw [Matrix.map_mul, Matrix.map_mul] at h1
        convert h1 using 2
        ext x y
        simp only [Matrix.map_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
          Matrix.blockDiagonal'_apply]
        split_ifs <;> simp
      change A.map Complex.ofRealHom * (PC.val * Qbig.val) =
        (PC.val * Qbig.val) * Matrix.reindex eTot eTot
          (Matrix.blockDiagonal' fun j => jordanBlock (size j) (root j))
      rw [← mul_assoc, hPC, mul_assoc, mul_assoc]
      congr 1
      dsimp only [Qbig]
      rw [reindex_mul_eq, ← Matrix.blockDiagonal'_mul]
      have hblk : (fun i => (blocks i).matrix.map Complex.ofRealHom * (Q i).val) =
          fun i => (Q i).val * Matrix.reindex (f i) (f i)
            (Matrix.blockDiagonal' fun p =>
              jordanBlock (pieceSize (blocks i) p) (pieceRoot (blocks i) p)) :=
        funext fun i => hQ i
      rw [hblk, Matrix.blockDiagonal'_mul, ← reindex_mul_eq]
      congr 1
      ext x y
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.blockDiagonal'_apply]
      have hsymm_x : eTot.symm x = e1.symm (e2.symm (e3.symm (e.symm x))) := rfl
      have hsymm_y : eTot.symm y = e1.symm (e2.symm (e3.symm (e.symm y))) := rfl
      rw [hsymm_x, hsymm_y]
      generalize hx : e.symm x = ax
      generalize hy : e.symm y = ay
      rcases ax with ⟨i1, u1⟩
      rcases ay with ⟨i2, u2⟩
      by_cases h1 : i1 = i2
      · subst h1
        simp only [↓reduceDIte]
        generalize hfx : (f i1).symm u1 = fx
        generalize hfy : (f i1).symm u2 = fy
        rcases fx with ⟨p1, t1⟩
        rcases fy with ⟨p2, t2⟩
        have hpx : e3.symm ⟨i1, u1⟩ = ⟨i1, ⟨p1, t1⟩⟩ := by
          simp [e3, hfx]
        have hpy : e3.symm ⟨i1, u2⟩ = ⟨i1, ⟨p2, t2⟩⟩ := by
          simp [e3, hfy]
        rw [hpx, hpy]
        simp only [cast_eq, hfy]
        by_cases h2 : p1 = p2
        · subst h2
          simp only [↓reduceDIte, e1, e2, Equiv.coe_fn_symm_mk]
          have hrt : root (eIdx ⟨i1, p1⟩) = pieceRoot (blocks i1) p1 := by
            dsimp [root]; rw [eIdx.symm_apply_apply]
          have hfy_val : ((f i1).symm u2).2.val = t2.val := by rw [hfy]
          simp only [jordanBlock, Fin.ext_iff, hrt, fin_cast_val_eq, hfy_val]
        · have hne_j : eIdx ⟨i1, p1⟩ ≠ eIdx ⟨i1, p2⟩ := fun heq =>
            h2 (eq_of_heq (Sigma.mk.inj (eIdx.injective heq)).2)
          simp only [h2, ↓reduceDIte, e1, e2, Equiv.coe_fn_symm_mk, hne_j]
      · have hne_j : (e1.symm (e2.symm (e3.symm ⟨i1, u1⟩))).1 ≠
            (e1.symm (e2.symm (e3.symm ⟨i2, u2⟩))).1 := by
          intro heq
          have h3 := eIdx.injective heq
          exact h1 (congrArg Sigma.fst h3)
        simp only [h1, ↓reduceDIte, hne_j]
  have hpiece_real : ∀ (B : Block) (q : pieceType B) (a : ℝ) (k : ℕ),
      B.Valid → pieceRoot B q = (a : ℂ) → pieceSize B q = k → B = .real a k := by
    intro B q a k hv hroot hsize
    cases B with
    | real a' k' =>
      have ha : a' = a := Complex.ofReal_injective hroot
      subst ha; subst hsize; rfl
    | pair a' b' k' =>
      exfalso
      have him := congrArg Complex.im hroot
      fin_cases q <;> simp [pieceRoot] at him <;> linarith [hv.1]
  have hpiece_pair : ∀ (B : Block) (q : pieceType B) (a b : ℝ) (k : ℕ) (q0 : Fin 2),
      B.Valid → 0 < b →
        pieceRoot B q = ![(a : ℂ) + b * Complex.I, (a : ℂ) - b * Complex.I] q0 →
        pieceSize B q = k → B = .pair a b k := by
    intro B q a b k q0 hv hb hroot hsize
    cases B with
    | real a' k' =>
      exfalso
      have him := congrArg Complex.im hroot
      fin_cases q0 <;> simp [pieceRoot] at him <;> linarith
    | pair a' b' k' =>
      have hre := congrArg Complex.re hroot
      have him := congrArg Complex.im hroot
      fin_cases q0 <;> fin_cases q
      · have ha : a' = a := by simpa [pieceRoot] using hre
        have hb' : b' = b := by simpa [pieceRoot] using him
        subst ha; subst hb'; subst hsize; rfl
      · exfalso
        have him' : -b' = b := by simpa [pieceRoot] using him
        linarith [hv.1]
      · exfalso
        have him' : b' = -b := by simpa [pieceRoot] using him
        linarith [hv.1]
      · have ha : a' = a := by simpa [pieceRoot] using hre
        have hb' : b' = b := by
          have him' : -b' = -b := by simpa [pieceRoot] using him
          linarith
        subst ha; subst hb'; subst hsize; rfl
  have hpiece_inj : ∀ (B : Block) (q1 q2 : pieceType B),
      B.Valid → pieceRoot B q1 = pieceRoot B q2 → q1 = q2 := by
    intro B q1 q2 hv heq
    cases B with
    | real a' k' => cases q1; cases q2; rfl
    | pair a' b' k' =>
      have him := congrArg Complex.im heq
      fin_cases q1 <;> fin_cases q2 <;> simp [pieceRoot] at him ⊢ <;> linarith [hv.1]
  refine ⟨s, size, root, hcf, ?_, ?_⟩
  · intro a k
    unfold complexMultiplicity multiplicity
    refine Finset.card_bij (fun j _ => (eIdx.symm j).1) ?_ ?_ ?_
    · intro j hj
      obtain ⟨_, hroot, hsize⟩ := Finset.mem_filter.mp hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        hpiece_real _ _ a k (hvalid _) hroot hsize⟩
    · intro j1 hj1 j2 hj2 heq
      obtain ⟨_, hroot1, _⟩ := Finset.mem_filter.mp hj1
      obtain ⟨_, hroot2, _⟩ := Finset.mem_filter.mp hj2
      apply eIdx.symm.injective
      have h1 : ∀ (x y : Σ i : Fin r, pieceType (blocks i)),
          x.1 = y.1 → pieceRoot (blocks x.1) x.2 = pieceRoot (blocks y.1) y.2 → x = y := by
        rintro ⟨i1, q1⟩ ⟨i2, q2⟩ h12 hrt
        dsimp only at h12 hrt
        subst h12
        exact congrArg (Sigma.mk i1) (hpiece_inj _ _ _ (hvalid i1) hrt)
      exact h1 _ _ heq (hroot1.trans hroot2.symm)
    · intro i hi
      have hbi : blocks i = .real a k := (Finset.mem_filter.mp hi).2
      have hex : ∀ (B : Block), B = .real a k →
          ∃ q : pieceType B, pieceRoot B q = (a : ℂ) ∧ pieceSize B q = k := by
        rintro _ rfl; exact ⟨(), rfl, rfl⟩
      obtain ⟨q, hq1, hq2⟩ := hex (blocks i) hbi
      refine ⟨eIdx ⟨i, q⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
      · dsimp only [root]; rw [eIdx.symm_apply_apply]; exact hq1
      · dsimp only [size]; rw [eIdx.symm_apply_apply]; exact hq2
      · rw [eIdx.symm_apply_apply]
  · intro a b k hb
    have hpair_count : ∀ q0 : Fin 2,
        complexMultiplicity size root
          (![(a : ℂ) + b * Complex.I, (a : ℂ) - b * Complex.I] q0) k =
        multiplicity blocks (.pair a b k) := by
      intro q0
      unfold complexMultiplicity multiplicity
      refine Finset.card_bij (fun j _ => (eIdx.symm j).1) ?_ ?_ ?_
      · intro j hj
        obtain ⟨_, hroot, hsize⟩ := Finset.mem_filter.mp hj
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          hpiece_pair _ _ a b k q0 (hvalid _) hb hroot hsize⟩
      · intro j1 hj1 j2 hj2 heq
        obtain ⟨_, hroot1, _⟩ := Finset.mem_filter.mp hj1
        obtain ⟨_, hroot2, _⟩ := Finset.mem_filter.mp hj2
        apply eIdx.symm.injective
        have h1 : ∀ (x y : Σ i : Fin r, pieceType (blocks i)),
            x.1 = y.1 → pieceRoot (blocks x.1) x.2 = pieceRoot (blocks y.1) y.2 → x = y := by
          rintro ⟨i1, q1⟩ ⟨i2, q2⟩ h12 hrt
          dsimp only at h12 hrt
          subst h12
          exact congrArg (Sigma.mk i1) (hpiece_inj _ _ _ (hvalid i1) hrt)
        exact h1 _ _ heq (hroot1.trans hroot2.symm)
      · intro i hi
        have hbi : blocks i = .pair a b k := (Finset.mem_filter.mp hi).2
        have hex : ∀ (B : Block), B = .pair a b k →
            ∃ q : pieceType B,
              pieceRoot B q = ![(a : ℂ) + b * Complex.I, (a : ℂ) - b * Complex.I] q0 ∧
              pieceSize B q = k := by
          rintro _ rfl; exact ⟨q0, rfl, rfl⟩
        obtain ⟨q, hq1, hq2⟩ := hex (blocks i) hbi
        refine ⟨eIdx ⟨i, q⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
        · dsimp only [root]; rw [eIdx.symm_apply_apply]; exact hq1
        · dsimp only [size]; rw [eIdx.symm_apply_apply]; exact hq2
        · rw [eIdx.symm_apply_apply]
    exact ⟨hpair_count 0, hpair_count 1⟩

end Helpers

/-- **Real descent of similarity.** Two real square matrices that are similar after
extending scalars to `ℂ` are already similar over `ℝ`.

Source: J. Labute, *The real Jordan canonical form and the rational canonical form*,
MATH 251, Corollary 1. -/
public theorem real_similarity_of_complex_similarity {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) ℝ)
    (h : ∃ P : (Matrix (Fin n) (Fin n) ℂ)ˣ,
      A.map Complex.ofRealHom * P.val = P.val * B.map Complex.ofRealHom) :
    ∃ P : (Matrix (Fin n) (Fin n) ℝ)ˣ, A * P.val = P.val * B := by
  obtain ⟨P, hP⟩ := h
  let X : Matrix (Fin n) (Fin n) ℝ := P.val.map Complex.re
  let Y : Matrix (Fin n) (Fin n) ℝ := P.val.map Complex.im
  have hAX : A * X = X * B := by
    ext i j
    have hij := congrArg Complex.re (congrFun (congrFun hP i) j)
    simpa [X, Matrix.mul_apply, re_finset_sum, Complex.mul_re] using hij
  have hAY : A * Y = Y * B := by
    ext i j
    have hij := congrArg Complex.im (congrFun (congrFun hP i) j)
    simpa [Y, Matrix.mul_apply, im_finset_sum, Complex.mul_im] using hij
  let M : Matrix (Fin n) (Fin n) (Polynomial ℝ) :=
    X.map (Polynomial.C : ℝ →+* Polynomial ℝ) +
      (Polynomial.X : Polynomial ℝ) • Y.map (Polynomial.C : ℝ →+* Polynomial ℝ)
  let f : Polynomial ℝ := M.det
  have hfeval : ∀ t : ℝ, f.eval t = (X + t • Y).det := by
    intro t
    have h1 := RingHom.map_det (Polynomial.evalRingHom t) M
    change f.eval t = (M.map (Polynomial.evalRingHom t)).det at h1
    rw [h1]
    congr 1
    ext i j
    simp [M]
    ring
  have hfI : Polynomial.eval₂ Complex.ofRealHom Complex.I f = P.val.det := by
    have h1 := RingHom.map_det (Polynomial.eval₂RingHom Complex.ofRealHom Complex.I) M
    change Polynomial.eval₂ Complex.ofRealHom Complex.I f =
      (M.map (Polynomial.eval₂RingHom Complex.ofRealHom Complex.I)).det at h1
    rw [h1]
    congr 1
    ext i j
    simp only [M, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Polynomial.coe_eval₂RingHom, Polynomial.eval₂_add, Polynomial.eval₂_mul,
      Polynomial.eval₂_C, Polynomial.eval₂_X, X, Y]
    exact Complex.ext (by simp) (by simp)
  have hf_ne : f ≠ 0 := by
    intro hf0
    rw [hf0, Polynomial.eval₂_zero] at hfI
    exact (Matrix.isUnit_iff_isUnit_det P.val |>.mp P.isUnit).ne_zero hfI.symm
  obtain ⟨t, ht⟩ : ∃ t : ℝ, f.eval t ≠ 0 := by
    by_contra hall
    push Not at hall
    have hsub : (Set.univ : Set ℝ) ⊆ (f.roots.toFinset : Set ℝ) := by
      intro x _
      simp [Polynomial.mem_roots hf_ne, hall x]
    exact Set.infinite_univ (Set.Finite.subset (Finset.finite_toSet _) hsub)
  have hunit : IsUnit (X + t • Y) := by
    rw [Matrix.isUnit_iff_isUnit_det, ← hfeval t]
    exact isUnit_iff_ne_zero.mpr ht
  obtain ⟨U, hU⟩ := hunit
  refine ⟨U, ?_⟩
  rw [hU, mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, hAX, hAY]

/-- **Real Jordan form.** A real endomorphism has a basis with real Jordan blocks and
real blocks for conjugate pairs. In *every* such presentation, at a positive length `k`,
the number of real blocks at `a` is `2 dₖ - dₖ₋₁ - dₖ₊₁`, where `dⱼ` is the nullity of
`(A - a I)^j`. For `b > 0`, twice the number of conjugate-pair blocks at `a ± b I` is
`2 Dₖ - Dₖ₋₁ - Dₖ₊₁`, where `Dⱼ` is the nullity of `((A - a I)^2 + b^2 I)^j`.
Every complex Jordan presentation of the same matrix gives the same multiplicity at a
real root, and one block at each of the two conjugate roots for every real conjugate-pair block.

Source: J. Labute, *The real Jordan canonical form and the rational canonical form*,
MATH 251, the theorem on the real Jordan canonical form. -/
public theorem real_jordan_form {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    (∃ (r : ℕ) (blocks : Fin r → Block), IsRealForm A blocks) ∧
    ∀ {r : ℕ} (blocks : Fin r → Block), IsRealForm A blocks →
      (∀ (a : ℝ) (k : ℕ), 0 < k →
        let d := powerNullity (A - a • (1 : Matrix (Fin n) (Fin n) ℝ))
        2 * d k = d (k - 1) + d (k + 1) + multiplicity blocks (.real a k)) ∧
      (∀ (a b : ℝ) (k : ℕ), 0 < b → 0 < k →
        let d := powerNullity ((A - a • (1 : Matrix (Fin n) (Fin n) ℝ)) ^ 2 +
          b ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ))
        2 * d k = d (k - 1) + d (k + 1) + 2 * multiplicity blocks (.pair a b k)) ∧
      ∀ {s : ℕ} (size : Fin s → ℕ) (root : Fin s → ℂ), IsComplexForm A size root →
        (∀ (a : ℝ) (k : ℕ),
          complexMultiplicity size root (a : ℂ) k = multiplicity blocks (.real a k)) ∧
        ∀ (a b : ℝ) (k : ℕ), 0 < b →
          complexMultiplicity size root ((a : ℂ) + b * Complex.I) k =
            multiplicity blocks (.pair a b k) ∧
          complexMultiplicity size root ((a : ℂ) - b * Complex.I) k =
            multiplicity blocks (.pair a b k) := by
  classical
  have huniq : ∀ {r : ℕ} (blocks : Fin r → Block), IsRealForm A blocks →
      (∀ (a : ℝ) (k : ℕ), 0 < k →
        let d := powerNullity (A - a • (1 : Matrix (Fin n) (Fin n) ℝ))
        2 * d k = d (k - 1) + d (k + 1) + multiplicity blocks (.real a k)) ∧
      (∀ (a b : ℝ) (k : ℕ), 0 < b → 0 < k →
        let d := powerNullity ((A - a • (1 : Matrix (Fin n) (Fin n) ℝ)) ^ 2 +
          b ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ))
        2 * d k = d (k - 1) + d (k + 1) + 2 * multiplicity blocks (.pair a b k)) ∧
      ∀ {s : ℕ} (size : Fin s → ℕ) (root : Fin s → ℂ), IsComplexForm A size root →
        (∀ (a : ℝ) (k : ℕ),
          complexMultiplicity size root (a : ℂ) k = multiplicity blocks (.real a k)) ∧
        ∀ (a b : ℝ) (k : ℕ), 0 < b →
          complexMultiplicity size root ((a : ℂ) + b * Complex.I) k =
            multiplicity blocks (.pair a b k) ∧
          complexMultiplicity size root ((a : ℂ) - b * Complex.I) k =
            multiplicity blocks (.pair a b k) := by
    intro r blocks hrf
    obtain ⟨s', size', root', hcf', hreal', hpair'⟩ := isComplexForm_of_isRealForm hrf
    refine ⟨?_, ?_, ?_⟩
    · intro a k hk
      have hmap : (A - a • (1 : Matrix (Fin n) (Fin n) ℝ)).map Complex.ofRealHom =
          A.map Complex.ofRealHom - (a : ℂ) • 1 := by
        ext i j; by_cases hij : i = j <;> simp [hij]
      have hd : ∀ j, powerNullity (A - a • (1 : Matrix (Fin n) (Fin n) ℝ)) j =
          cPowerNullity (A.map Complex.ofRealHom - (a : ℂ) • 1) j := fun j => by
        rw [powerNullity_eq_cPowerNullity, hmap]
      dsimp only
      rw [hd k, hd (k - 1), hd (k + 1), ← hreal' a k]
      exact complexForm_nullity_formula hcf' (a : ℂ) k hk
    · intro a b k hb hk
      have hmap : ((A - a • (1 : Matrix (Fin n) (Fin n) ℝ)) ^ 2 +
          b ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ)).map Complex.ofRealHom =
          (A.map Complex.ofRealHom - (a : ℂ) • 1) ^ 2 + ((b : ℂ) ^ 2) • 1 := by
        have h1 : (A - a • (1 : Matrix (Fin n) (Fin n) ℝ)).map Complex.ofRealHom =
            A.map Complex.ofRealHom - (a : ℂ) • 1 := by
          ext i j; by_cases hij : i = j <;> simp [hij]
        ext i j
        simp only [Matrix.map_apply, Matrix.add_apply, pow_two, Matrix.mul_apply, map_add,
          map_sum, map_mul, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
        have h1' : ∀ u v, Complex.ofRealHom ((A - a • (1 : Matrix (Fin n) (Fin n) ℝ)) u v) =
            (A.map Complex.ofRealHom - (a : ℂ) • 1) u v := fun u v =>
          congrFun (congrFun h1 u) v
        simp_rw [h1']
        by_cases hij : i = j <;> simp [hij]
      have hd : ∀ j, powerNullity ((A - a • (1 : Matrix (Fin n) (Fin n) ℝ)) ^ 2 +
          b ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ)) j =
          cPowerNullity ((A.map Complex.ofRealHom - (a : ℂ) • 1) ^ 2 + ((b : ℂ) ^ 2) • 1) j :=
        fun j => by rw [powerNullity_eq_cPowerNullity, hmap]
      dsimp only
      rw [hd k, hd (k - 1), hd (k + 1)]
      have hq := complexForm_quad_nullity_formula hcf' a b hb k hk
      obtain ⟨hp1, hp2⟩ := hpair' a b k hb
      rw [hp1, hp2] at hq
      omega
    · intro s size root hcf
      have hcmp : ∀ z k,
          complexMultiplicity size root z k = complexMultiplicity size' root' z k := by
        intro z k
        by_cases hk : k = 0
        · subst hk
          have h0 : complexMultiplicity size root z 0 = 0 := by
            unfold complexMultiplicity
            rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro i _ h; exact (hcf.1 i).ne' h.2
          have h0' : complexMultiplicity size' root' z 0 = 0 := by
            unfold complexMultiplicity
            rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro i _ h; exact (hcf'.1 i).ne' h.2
          rw [h0, h0']
        · have hkpos : 0 < k := Nat.pos_of_ne_zero hk
          have h1 := complexForm_nullity_formula hcf z k hkpos
          have h2 := complexForm_nullity_formula hcf' z k hkpos
          omega
      refine ⟨fun a k => (hcmp (a : ℂ) k).trans (hreal' a k), fun a b k hb => ?_⟩
      obtain ⟨hp1, hp2⟩ := hpair' a b k hb
      exact ⟨(hcmp _ k).trans hp1, (hcmp _ k).trans hp2⟩
  refine ⟨?_, huniq⟩
  obtain ⟨s, size, root, hcf⟩ := exists_complexForm A
  have hconj_mult : ∀ z k, complexMultiplicity size root z k =
      complexMultiplicity size root (starRingEnd ℂ z) k := by
    intro z k
    by_cases hk : k = 0
    · subst hk
      have h0 : ∀ w, complexMultiplicity size root w 0 = 0 := fun w => by
        unfold complexMultiplicity
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro i _ h; exact (hcf.1 i).ne' h.2
      rw [h0, h0]
    · have hkpos : 0 < k := Nat.pos_of_ne_zero hk
      have h1 := complexForm_nullity_formula hcf z k hkpos
      have h2 := complexForm_nullity_formula hcf (starRingEnd ℂ z) k hkpos
      dsimp only at h1 h2
      rw [cPowerNullity_conj A z k, cPowerNullity_conj A z (k - 1),
        cPowerNullity_conj A z (k + 1)] at h1
      omega
  let U := {i : Fin s // 0 ≤ (root i).im}
  let r := Fintype.card U
  let eU : U ≃ Fin r := Fintype.equivFin U
  let blocks : Fin r → Block := fun j =>
    let i := (eU.symm j).1
    if (root i).im = 0 then .real (root i).re (size i)
    else .pair (root i).re (root i).im (size i)
  have hvalid : ∀ j : Fin r, (blocks j).Valid := by
    intro j
    dsimp only [blocks]
    have hge : 0 ≤ (root (eU.symm j).1).im := (eU.symm j).2
    have hpos : 0 < size (eU.symm j).1 := hcf.1 _
    split_ifs with h0
    · exact hpos
    · exact ⟨lt_of_le_of_ne hge (Ne.symm h0), hpos⟩
  have hdim_eq : Fintype.card (Σ j : Fin r, (blocks j).Index) = n := by
    obtain ⟨_, eC, _, _⟩ := hcf
    have hcard_s : ∑ i : Fin s, size i = n := by
      simpa [Fintype.card_sigma, Fintype.card_fin] using Fintype.card_congr eC
    rw [Fintype.card_sigma]
    have hsum_blocks : ∑ j : Fin r, Fintype.card (blocks j).Index =
        (∑ i ∈ Finset.univ.filter (fun i : Fin s => (root i).im = 0), size i) +
        2 * (∑ i ∈ Finset.univ.filter (fun i : Fin s => 0 < (root i).im), size i) := by
      rw [← Equiv.sum_comp eU]
      have h1 : ∑ u : U, Fintype.card (blocks (eU u)).Index =
          ∑ u : U, (if (root u.1).im = 0 then size u.1 else 2 * size u.1) := by
        refine Finset.sum_congr rfl fun u _ => ?_
        have hbu : blocks (eU u) =
            if (root u.1).im = 0 then .real (root u.1).re (size u.1)
            else .pair (root u.1).re (root u.1).im (size u.1) := by
          simp [blocks]
        rw [hbu]
        split_ifs with h0
        · simp [Block.Index]
        · simp [Block.Index, mul_comm]
      rw [h1, Finset.sum_ite, Finset.mul_sum]
      congr 1
      · refine Finset.sum_bij (fun u _ => u.1) ?_ ?_ ?_ ?_
        · intro u hu; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2⟩
        · intro _ _ _ _ h; exact Subtype.ext h
        · intro i hi
          have h0 := (Finset.mem_filter.mp hi).2
          exact ⟨⟨i, le_of_eq h0.symm⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩, rfl⟩
        · intro _ _; rfl
      · refine Finset.sum_bij (fun u _ => u.1) ?_ ?_ ?_ ?_
        · intro u hu
          have hne := (Finset.mem_filter.mp hu).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_le_of_ne u.2 (Ne.symm hne)⟩
        · intro _ _ _ _ h; exact Subtype.ext h
        · intro i hi
          have hpos := (Finset.mem_filter.mp hi).2
          exact ⟨⟨i, hpos.le⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos.ne'⟩, rfl⟩
        · intro _ _; rfl
    have hneg_eq : ∑ i ∈ Finset.univ.filter (fun i : Fin s => (root i).im < 0), size i =
        ∑ i ∈ Finset.univ.filter (fun i : Fin s => 0 < (root i).im), size i := by
      let Spos := (Finset.univ.filter (fun i : Fin s => 0 < (root i).im)).image
        (fun i => (root i, size i))
      let Sneg := (Finset.univ.filter (fun i : Fin s => (root i).im < 0)).image
        (fun i => (starRingEnd ℂ (root i), size i))
      let S := Spos ∪ Sneg
      have hfib_pos : ∑ i ∈ Finset.univ.filter (fun i : Fin s => 0 < (root i).im), size i =
          ∑ p ∈ S, p.2 * complexMultiplicity size root p.1 p.2 := by
        rw [← Finset.sum_fiberwise_of_maps_to
          (s := Finset.univ.filter (fun i : Fin s => 0 < (root i).im))
          (t := S) (g := fun i => (root i, size i))
          (fun i hi => Finset.mem_union_left _ (Finset.mem_image_of_mem _ hi))]
        refine Finset.sum_congr rfl fun p hp => ?_
        have hp_im : 0 < p.1.im := by
          rcases Finset.mem_union.mp hp with h | h
          · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h
            exact (Finset.mem_filter.mp hi).2
          · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h
            have := (Finset.mem_filter.mp hi).2
            simpa using this
        have hfeq : (Finset.univ.filter (fun i : Fin s => 0 < (root i).im)).filter
            (fun i => (root i, size i) = p) =
            Finset.univ.filter (fun i => root i = p.1 ∧ size i = p.2) := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.ext_iff]
          exact ⟨fun h => h.2, fun h => ⟨by rw [h.1]; exact hp_im, h⟩⟩
        rw [hfeq, complexMultiplicity]
        have hconst : ∑ i ∈ Finset.univ.filter (fun i => root i = p.1 ∧ size i = p.2), size i =
            ∑ _i ∈ Finset.univ.filter (fun i => root i = p.1 ∧ size i = p.2), p.2 :=
          Finset.sum_congr rfl fun i hi => (Finset.mem_filter.mp hi).2.2
        rw [hconst, Finset.sum_const, smul_eq_mul, mul_comm]
      have hfib_neg : ∑ i ∈ Finset.univ.filter (fun i : Fin s => (root i).im < 0), size i =
          ∑ p ∈ S, p.2 * complexMultiplicity size root (starRingEnd ℂ p.1) p.2 := by
        rw [← Finset.sum_fiberwise_of_maps_to
          (s := Finset.univ.filter (fun i : Fin s => (root i).im < 0))
          (t := S) (g := fun i => (starRingEnd ℂ (root i), size i))
          (fun i hi => Finset.mem_union_right _ (Finset.mem_image_of_mem _ hi))]
        refine Finset.sum_congr rfl fun p hp => ?_
        have hp_im : 0 < p.1.im := by
          rcases Finset.mem_union.mp hp with h | h
          · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h
            exact (Finset.mem_filter.mp hi).2
          · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h
            have := (Finset.mem_filter.mp hi).2
            simpa using this
        have hfeq : (Finset.univ.filter (fun i : Fin s => (root i).im < 0)).filter
            (fun i => (starRingEnd ℂ (root i), size i) = p) =
            Finset.univ.filter (fun i => root i = starRingEnd ℂ p.1 ∧ size i = p.2) := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.ext_iff]
          constructor
          · rintro ⟨_, h1, h2⟩
            exact ⟨by rw [← h1, Complex.conj_conj], h2⟩
          · rintro ⟨h1, h2⟩
            refine ⟨?_, by rw [h1, Complex.conj_conj], h2⟩
            rw [h1]; simpa using hp_im
        rw [hfeq, complexMultiplicity]
        have hconst : ∑ i ∈ Finset.univ.filter
              (fun i => root i = starRingEnd ℂ p.1 ∧ size i = p.2), size i =
            ∑ _i ∈ Finset.univ.filter
              (fun i => root i = starRingEnd ℂ p.1 ∧ size i = p.2), p.2 :=
          Finset.sum_congr rfl fun i hi => (Finset.mem_filter.mp hi).2.2
        rw [hconst, Finset.sum_const, smul_eq_mul, mul_comm]
      rw [hfib_neg, hfib_pos]
      refine Finset.sum_congr rfl fun p _ => by rw [← hconj_mult]
    have htrich : ∑ i : Fin s, size i =
        (∑ i ∈ Finset.univ.filter (fun i : Fin s => (root i).im = 0), size i) +
        (∑ i ∈ Finset.univ.filter (fun i : Fin s => 0 < (root i).im), size i) +
        (∑ i ∈ Finset.univ.filter (fun i : Fin s => (root i).im < 0), size i) := by
      have h1 := (Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
        (p := fun i : Fin s => (root i).im = 0) (f := size)).symm
      have h2 := (Finset.sum_filter_add_sum_filter_not
        (s := Finset.univ.filter (fun i : Fin s => ¬ (root i).im = 0))
        (p := fun i : Fin s => 0 < (root i).im) (f := size)).symm
      have hf1 : (Finset.univ.filter (fun i : Fin s => ¬ (root i).im = 0)).filter
          (fun i => 0 < (root i).im) = Finset.univ.filter (fun i : Fin s => 0 < (root i).im) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h => h.2, fun h => ⟨h.ne', h⟩⟩
      have hf2 : (Finset.univ.filter (fun i : Fin s => ¬ (root i).im = 0)).filter
          (fun i => ¬ 0 < (root i).im) = Finset.univ.filter (fun i : Fin s => (root i).im < 0) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
        exact ⟨fun h => lt_of_le_of_ne h.2 h.1, fun h => ⟨h.ne, h.le⟩⟩
      rw [h1, h2, hf1, hf2, add_assoc]
    rw [hsum_blocks]
    omega
  let eR : (Σ j : Fin r, (blocks j).Index) ≃ Fin n :=
    (Fintype.equivFin _).trans (finCongr hdim_eq)
  let JR : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.reindex eR eR (Matrix.blockDiagonal' fun j => (blocks j).matrix)
  have hJR_rf : IsRealForm JR blocks := ⟨hvalid, eR, 1, by simp [JR]⟩
  obtain ⟨s2, size2, root2, hcf2, hreal2, hpair2⟩ := isComplexForm_of_isRealForm hJR_rf
  have hmult_eq : ∀ z k,
      complexMultiplicity size2 root2 z k = complexMultiplicity size root z k := by
    intro z k
    rcases lt_trichotomy z.im 0 with him_neg | him_zero | him_pos
    · have hz : z = (z.re : ℂ) - ((-z.im : ℝ) : ℂ) * Complex.I := by
        apply Complex.ext <;> simp
      rw [hz, (hpair2 z.re (-z.im) k (by linarith)).2]
      have hconj_z : starRingEnd ℂ z = (z.re : ℂ) + ((-z.im : ℝ) : ℂ) * Complex.I := by
        apply Complex.ext <;> simp
      rw [← hz, hconj_mult z k, hconj_z]
      unfold multiplicity complexMultiplicity
      refine Finset.card_bij (fun j _ => (eU.symm j).1) ?_ ?_ ?_
      · intro j hj
        have hbj : blocks j = .pair z.re (-z.im) k := (Finset.mem_filter.mp hj).2
        dsimp only [blocks] at hbj
        by_cases h0 : (root (eU.symm j).1).im = 0
        · simp [h0] at hbj
        · simp only [h0, ↓reduceIte] at hbj
          obtain ⟨hre_eq, him_eq, hsize_eq⟩ := Block.pair.inj hbj
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, hsize_eq⟩
          apply Complex.ext <;> simp [hre_eq, him_eq]
      · intro j1 _ j2 _ heq; exact eU.symm.injective (Subtype.ext heq)
      · intro i hi
        obtain ⟨_, hr, hs⟩ := Finset.mem_filter.mp hi
        have him_i : (root i).im = -z.im := by
          have := congrArg Complex.im hr; simpa using this
        have hre_i : (root i).re = z.re := by
          have := congrArg Complex.re hr; simpa using this
        have hpos_i : 0 < (root i).im := by linarith
        refine ⟨eU ⟨i, hpos_i.le⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · simp [blocks, hre_i, him_i, hs, him_neg.ne]
        · simp
    · have hz : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [him_zero])
      rw [hz, hreal2 z.re k]
      unfold multiplicity complexMultiplicity
      refine Finset.card_bij (fun j _ => (eU.symm j).1) ?_ ?_ ?_
      · intro j hj
        have hbj : blocks j = .real z.re k := (Finset.mem_filter.mp hj).2
        dsimp only [blocks] at hbj
        by_cases h0 : (root (eU.symm j).1).im = 0
        · simp only [h0, ↓reduceIte] at hbj
          obtain ⟨hre_eq, hsize_eq⟩ := Block.real.inj hbj
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, hsize_eq⟩
          exact Complex.ext (by simp [hre_eq]) (by simp [h0])
        · simp [h0] at hbj
      · intro j1 _ j2 _ heq; exact eU.symm.injective (Subtype.ext heq)
      · intro i hi
        obtain ⟨_, hr, hs⟩ := Finset.mem_filter.mp hi
        have him_i : (root i).im = 0 := by
          have := congrArg Complex.im hr; simpa using this
        have hre_i : (root i).re = z.re := by
          have := congrArg Complex.re hr; simpa using this
        refine ⟨eU ⟨i, le_of_eq him_i.symm⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · simp [blocks, him_i, hre_i, hs]
        · simp
    · have hz : z = (z.re : ℂ) + (z.im : ℂ) * Complex.I := by
        apply Complex.ext <;> simp
      rw [hz, (hpair2 z.re z.im k him_pos).1]
      unfold multiplicity complexMultiplicity
      refine Finset.card_bij (fun j _ => (eU.symm j).1) ?_ ?_ ?_
      · intro j hj
        have hbj : blocks j = .pair z.re z.im k := (Finset.mem_filter.mp hj).2
        dsimp only [blocks] at hbj
        by_cases h0 : (root (eU.symm j).1).im = 0
        · simp [h0] at hbj
        · simp only [h0, ↓reduceIte] at hbj
          obtain ⟨hre_eq, him_eq, hsize_eq⟩ := Block.pair.inj hbj
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, hsize_eq⟩
          apply Complex.ext <;> simp [hre_eq, him_eq]
      · intro j1 _ j2 _ heq; exact eU.symm.injective (Subtype.ext heq)
      · intro i hi
        obtain ⟨_, hr, hs⟩ := Finset.mem_filter.mp hi
        have him_i : (root i).im = z.im := by
          have := congrArg Complex.im hr; simpa using this
        have hre_i : (root i).re = z.re := by
          have := congrArg Complex.re hr; simpa using this
        have hpos_i : 0 < (root i).im := by linarith
        refine ⟨eU ⟨i, hpos_i.le⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · simp [blocks, hre_i, him_i, hs, him_pos.ne']
        · simp
  have hbij_fib : ∀ p : ℂ × ℕ,
      Nonempty ({j : Fin s2 // (root2 j, size2 j) = p} ≃ {i : Fin s // (root i, size i) = p}) := by
    intro p
    refine ⟨Fintype.equivOfCardEq ?_⟩
    rw [Fintype.card_subtype, Fintype.card_subtype]
    have h1 : (Finset.univ.filter fun j : Fin s2 => (root2 j, size2 j) = p).card =
        complexMultiplicity size2 root2 p.1 p.2 := by
      unfold complexMultiplicity
      simp only [Prod.ext_iff]
    have h2 : (Finset.univ.filter fun i : Fin s => (root i, size i) = p).card =
        complexMultiplicity size root p.1 p.2 := by
      unfold complexMultiplicity
      simp only [Prod.ext_iff]
    rw [h1, h2, hmult_eq]
  let σf := fun p => Classical.choice (hbij_fib p)
  have hcast_symm : ∀ {p q : ℂ × ℕ} (h : p = q) (x : Fin s) (hx : (root x, size x) = p),
      ((σf p).symm ⟨x, hx⟩).1 = ((σf q).symm ⟨x, hx.trans h⟩).1 := by
    rintro _ _ rfl _ _; rfl
  have hcast_to : ∀ {p q : ℂ × ℕ} (h : p = q) (x : Fin s2) (hx : (root2 x, size2 x) = p),
      (σf p ⟨x, hx⟩).1 = (σf q ⟨x, hx.trans h⟩).1 := by
    rintro _ _ rfl _ _; rfl
  let σ : Fin s2 ≃ Fin s :=
    { toFun := fun j => (σf (root2 j, size2 j) ⟨j, rfl⟩).1
      invFun := fun i => ((σf (root i, size i)).symm ⟨i, rfl⟩).1
      left_inv := fun j => by
        dsimp only
        rw [hcast_symm (σf (root2 j, size2 j) ⟨j, rfl⟩).2 _ rfl]
        exact congrArg Subtype.val ((σf (root2 j, size2 j)).symm_apply_apply ⟨j, rfl⟩)
      right_inv := fun i => by
        dsimp only
        rw [hcast_to ((σf (root i, size i)).symm ⟨i, rfl⟩).2 _ rfl]
        exact congrArg Subtype.val ((σf (root i, size i)).apply_symm_apply ⟨i, rfl⟩) }
  have hσ_root : ∀ j, root (σ j) = root2 j := fun j =>
    congrArg Prod.fst (σf (root2 j, size2 j) ⟨j, rfl⟩).2
  have hσ_size : ∀ j, size (σ j) = size2 j := fun j =>
    congrArg Prod.snd (σf (root2 j, size2 j) ⟨j, rfl⟩).2
  obtain ⟨_, e1, P1, hP1⟩ := hcf
  obtain ⟨_, e2, P2, hP2⟩ := hcf2
  let eσ : (Σ j : Fin s2, Fin (size2 j)) ≃ (Σ i : Fin s, Fin (size i)) :=
    { toFun := fun ⟨j, q⟩ => ⟨σ j, finCongr (hσ_size j).symm q⟩
      invFun := fun ⟨i, p⟩ =>
        ⟨σ.symm i, finCongr (by rw [← hσ_size, σ.apply_symm_apply]) p⟩
      left_inv := fun ⟨j, q⟩ => by
        dsimp only
        refine Sigma.ext (σ.symm_apply_apply j) ?_
        exact (Fin.heq_ext_iff (congrArg size2 (σ.symm_apply_apply j))).mpr rfl
      right_inv := fun ⟨i, p⟩ => by
        dsimp only
        refine Sigma.ext (σ.apply_symm_apply i) ?_
        exact (Fin.heq_ext_iff (congrArg size (σ.apply_symm_apply i))).mpr rfl }
  let π : Fin n ≃ Fin n := (e2.symm.trans eσ).trans e1
  let Pperm : (Matrix (Fin n) (Fin n) ℂ)ˣ :=
    { val := Matrix.reindex π (Equiv.refl _) 1
      inv := Matrix.reindex π.symm (Equiv.refl _) 1
      val_inv := by
        ext x y
        simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
          Matrix.one_apply, Equiv.refl_symm, Equiv.refl_apply]
        rw [Finset.sum_eq_single (π.symm x)]
        · simp
        · intro j _ hj; simp [Ne.symm hj]
        · intro h; exact absurd (Finset.mem_univ _) h
      inv_val := by
        ext x y
        simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
          Matrix.one_apply, Equiv.refl_symm, Equiv.refl_apply]
        rw [Finset.sum_eq_single (π x)]
        · simp
        · intro j _ hj; simp [Ne.symm hj]
        · intro h; exact absurd (Finset.mem_univ _) h }
  have hJ_sim : Matrix.reindex e1 e1
      (Matrix.blockDiagonal' fun i => jordanBlock (size i) (root i)) * Pperm.val =
      Pperm.val * Matrix.reindex e2 e2
        (Matrix.blockDiagonal' fun j => jordanBlock (size2 j) (root2 j)) := by
    ext x y
    simp only [Pperm, Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
      Matrix.one_apply, Equiv.refl_symm, Equiv.refl_apply]
    rw [Finset.sum_eq_single (π y), Finset.sum_eq_single (π.symm x)]
    · simp only [Equiv.symm_apply_apply, ↓reduceIte, mul_one, one_mul]
      have hsymm_eq : ∀ z, e1.symm (π z) = eσ (e2.symm z) := fun z => by simp [π]
      have hπx2 : e2.symm (π.symm x) = eσ.symm (e1.symm x) := by
        apply eσ.injective
        rw [eσ.apply_symm_apply, ← hsymm_eq, π.apply_symm_apply]
      rw [hsymm_eq y, hπx2]
      generalize ha : e1.symm x = a
      generalize hb : e2.symm y = b
      rcases a with ⟨i, p⟩
      rcases b with ⟨j, q⟩
      simp only [eσ, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, Matrix.blockDiagonal'_apply]
      by_cases h1 : i = σ j
      · subst h1
        have h2 : σ.symm (σ j) = j := σ.symm_apply_apply j
        have hrt : root (σ j) = root2 (σ.symm (σ j)) := by rw [h2]; exact hσ_root j
        simp only [↓reduceDIte, h2, jordanBlock, finCongr, Equiv.coe_fn_mk, Fin.ext_iff,
          Fin.val_cast, fin_cast_val_eq, hrt]
      · have h2 : σ.symm i ≠ j := fun h => h1 (by rw [← h, σ.apply_symm_apply])
        simp [h1, h2]
    · intro j _ hj; simp [Ne.symm hj]
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro j _ hj
      have hne : π.symm j ≠ y := fun h => hj (by rw [← h, π.apply_symm_apply])
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hsimC : ∃ Q : (Matrix (Fin n) (Fin n) ℂ)ˣ,
      A.map Complex.ofRealHom * Q.val = Q.val * JR.map Complex.ofRealHom := by
    refine ⟨P1 * Pperm * P2⁻¹, ?_⟩
    change A.map Complex.ofRealHom * (P1.val * Pperm.val * P2.inv) =
      (P1.val * Pperm.val * P2.inv) * JR.map Complex.ofRealHom
    have hP2' : P2.inv * JR.map Complex.ofRealHom =
        Matrix.reindex e2 e2 (Matrix.blockDiagonal' fun j => jordanBlock (size2 j) (root2 j)) *
          P2.inv := by
      have h1 := congrArg (fun M => P2.inv * M * P2.inv) hP2
      simpa [mul_assoc, P2.inv_val, P2.val_inv] using h1
    calc
      A.map Complex.ofRealHom * (P1.val * Pperm.val * P2.inv)
        = (A.map Complex.ofRealHom * P1.val) * Pperm.val * P2.inv := by simp [mul_assoc]
      _ = P1.val * (Matrix.reindex e1 e1
            (Matrix.blockDiagonal' fun i => jordanBlock (size i) (root i)) * Pperm.val) *
            P2.inv := by
          rw [hP1]; simp [mul_assoc]
      _ = P1.val * Pperm.val * (Matrix.reindex e2 e2
            (Matrix.blockDiagonal' fun j => jordanBlock (size2 j) (root2 j)) * P2.inv) := by
          rw [hJ_sim]; simp [mul_assoc]
      _ = (P1.val * Pperm.val * P2.inv) * JR.map Complex.ofRealHom := by
          rw [← hP2']; simp [mul_assoc]
  obtain ⟨PR, hPR⟩ := real_similarity_of_complex_similarity A JR hsimC
  exact ⟨r, blocks, hvalid, eR, PR, hPR⟩

end WantedExt.LinearAlgebra.RealJordanFormWanted
