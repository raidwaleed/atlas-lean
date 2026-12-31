/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.DeterminantalTangent

import MathlibExt.LinearAlgebra.Matrix.RankManifold
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.LinearAlgebra.Projection

/-!
# Dimension of determinantal tangent spaces

This module computes the dimension of the polynomial tangent space at a matrix of rank `r`.

References:
* Harris, *Algebraic Geometry: A First Course*, Example 14.16 (tangent spaces
  to determinantal varieties).
* Bruns–Vetter, *Determinantal Rings*, Chapter 2,
  https://doi.org/10.1007/BFb0080378.
* Covered minor-polynomial identities: TauCetiProject/TauCeti at
  62bbc0596dc3539d488232e4e924a338548ea0a9,
  `TauCeti/RingTheory/MvPolynomial/DeterminantalIdeal.lean`.
* Covered algebraic rank operations: AxiomMath/Stacks at
  c496df0d9beea9deaeabcea8492605f9a0a2313b,
  `StacksFrontier/LinearAlgebra/Matrix/DeterminantalRank.lean`.
-/

@[expose] public noncomputable section

namespace WantedExt.AlgebraicGeometry.DeterminantalTangentWanted

open MathlibExt.AlgebraicGeometry.DeterminantalTangent
open MathlibExt.AlgebraicGeometry.AffineTangent


private def dual {k : Type*} (a b : k) : TrivSqZeroExt k k := (a, b)

private def dualMatrix {k M N : Type*} (A B : Matrix M N k) :
    Matrix M N (TrivSqZeroExt k k) := fun i j ↦ dual (A i j) (B i j)

private theorem dualMatrix_mul {k M N L : Type*} [CommRing k] [Fintype N]
    (A B : Matrix M N k) (C D : Matrix N L k) :
    dualMatrix A B * dualMatrix C D = dualMatrix (A * C) (A * D + B * C) := by
  apply Matrix.ext
  intro i j
  apply TrivSqZeroExt.ext
  · exact TrivSqZeroExt.fst_sum _ _
  · exact (TrivSqZeroExt.snd_sum _ _).trans Finset.sum_add_distrib

private theorem dualMatrix_one {k N : Type*} [CommRing k] [DecidableEq N] :
    dualMatrix (1 : Matrix N N k) 0 = 1 := by
  apply Matrix.ext
  intro i j
  by_cases h : i = j <;> simp [dualMatrix, Matrix.one_apply, h] <;> rfl

private theorem eval_dual {k σ : Type*} [Field k] [Fintype σ]
    (p v : σ → k) (f : MvPolynomial σ k) :
    MvPolynomial.aeval (fun i ↦ dual (p i) (v i)) f =
      dual (MvPolynomial.eval p f) (differential f p v) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp only [MvPolynomial.aeval_C, MvPolynomial.eval_C, differential_C,
      LinearMap.zero_apply]; rfl
  | add f g hf hg => simp only [map_add, differential_add, LinearMap.add_apply, hf, hg]; rfl
  | mul_X f i hf =>
    simp only [map_mul, MvPolynomial.aeval_X, hf, MvPolynomial.eval_X,
      differential_mul, LinearMap.add_apply, LinearMap.smul_apply, differential_X]
    apply TrivSqZeroExt.ext
    · rfl
    · change MvPolynomial.eval p f * v i + differential f p v * p i =
        MvPolynomial.eval p f * v i + p i * differential f p v
      rw [mul_comm (differential f p v)]

private def minorsZero {R M N : Type*} [CommRing R] (r : ℕ) (A : Matrix M N R) : Prop :=
  ∀ (rows : Fin (r + 1) → M) (cols : Fin (r + 1) → N),
    (A.submatrix rows cols).det = 0

private theorem minorsZero_of_embeddings {R M N : Type*} [CommRing R]
    (r : ℕ) (A : Matrix M N R)
    (h : ∀ (rows : Fin (r + 1) ↪ M) (cols : Fin (r + 1) ↪ N),
      (A.submatrix rows cols).det = 0) : minorsZero r A := by
  classical
  intro rows cols
  by_cases hr : Function.Injective rows
  · by_cases hc : Function.Injective cols
    · exact h ⟨rows, hr⟩ ⟨cols, hc⟩
    · obtain ⟨i, j, heq, hij⟩ := Function.not_injective_iff.mp hc
      exact Matrix.det_zero_of_column_eq hij (fun t ↦ congrArg (fun c ↦ A (rows t) c) heq)
  · obtain ⟨i, j, heq, hij⟩ := Function.not_injective_iff.mp hr
    exact Matrix.det_zero_of_row_eq hij (funext fun t ↦ congrArg (fun row ↦ A row (cols t)) heq)

private theorem minorsZero_of_rank {k M N : Type*} [Field k] [Fintype N]
    (r : ℕ) (A : Matrix M N k) (hA : Matrix.rank A ≤ r) : minorsZero r A := by
  intro rows cols
  by_contra h
  have hminor := Matrix.rank_of_det_ne_zero h
  have hle := Matrix.rank_submatrix_le A rows cols
  simp only [Fintype.card_fin] at hminor
  omega

private theorem minorsZero_mul_left {R L M N : Type*} [CommRing R] [Fintype M]
    (r : ℕ) (U : Matrix L M R) (A : Matrix M N R) (hA : minorsZero r A) :
    minorsZero r (U * A) := by
  classical
  intro rows cols
  have he : (U * A).submatrix rows cols =
      fun i ↦ ∑ t : M, U (rows i) t • (fun j ↦ A t (cols j)) := by
    apply Matrix.ext
    intro i j
    simp [Matrix.mul_apply, Finset.sum_apply, smul_eq_mul]
  rw [he]
  change Matrix.detRowAlternating.toMultilinearMap
    (fun i ↦ ∑ t : M, U (rows i) t • (fun j ↦ A t (cols j))) = 0
  rw [MultilinearMap.map_sum]
  apply Finset.sum_eq_zero
  intro t _
  rw [MultilinearMap.map_smul_univ]
  change (∏ i, U (rows i) (t i)) • (A.submatrix t cols).det = 0
  rw [hA t cols, smul_zero]

private theorem minorsZero_transpose {R M N : Type*} [CommRing R]
    (r : ℕ) (A : Matrix M N R) (hA : minorsZero r A) : minorsZero r A.transpose := by
  intro rows cols
  simpa only [← Matrix.transpose_submatrix, Matrix.det_transpose] using hA cols rows

private theorem minorsZero_mul_right {R L M N : Type*} [CommRing R] [Fintype N]
    (r : ℕ) (A : Matrix M N R) (U : Matrix N L R) (hA : minorsZero r A) :
    minorsZero r (A * U) := by
  have h := minorsZero_transpose r _
    (minorsZero_mul_left r U.transpose A.transpose (minorsZero_transpose r A hA))
  simpa only [Matrix.transpose_mul, Matrix.transpose_transpose] using h

/-- Let `R` be a commutative ring, and let `Ui * U = 1` and `V * Vi = 1` for matrices with finite
index types. Then the minors of size `r + 1` of `U * A * V` all vanish if and only if those of `A`
do. -/
private theorem minorsZero_transform {R M N L P : Type*} [CommRing R]
    [Fintype M] [Fintype N] [Fintype L] [Fintype P] [DecidableEq M] [DecidableEq N]
    (r : ℕ) (U : Matrix L M R) (Ui : Matrix M L R) (V : Matrix N P R) (Vi : Matrix P N R)
    (hU : Ui * U = 1) (hV : V * Vi = 1) (A : Matrix M N R) :
    minorsZero r (U * A * V) ↔ minorsZero r A := by
  refine ⟨fun h ↦ ?_, fun h ↦ minorsZero_mul_right r _ _ (minorsZero_mul_left r _ _ h)⟩
  have hA : Ui * (U * A * V) * Vi = (Ui * U) * A * (V * Vi) := by simp only [Matrix.mul_assoc]
  simpa only [hA, hU, hV, Matrix.one_mul, Matrix.mul_one] using
    minorsZero_mul_right r _ Vi (minorsZero_mul_left r Ui _ h)

private theorem minorsZero_small {R M N : Type*} [CommRing R] [Fintype M]
    (r : ℕ) (A : Matrix M N R) (hr : Fintype.card M ≤ r) : minorsZero r A := by
  apply minorsZero_of_embeddings
  intro rows cols
  have h := Fintype.card_le_of_embedding rows
  simp only [Fintype.card_fin] at h
  omega

/-- Over a commutative ring `R`, the minors of size `r + 1` of the block matrix with diagonal blocks
the `r × r` identity and `X`, and zero blocks elsewhere, all vanish if and only if `X = 0`. -/
private theorem minorsZero_fromBlocks {R : Type*} [CommRing R] (r a b : ℕ)
    (X : Matrix (Fin a) (Fin b) R) :
    minorsZero r (Matrix.fromBlocks (1 : Matrix (Fin r) (Fin r) R) 0 0 X) ↔ X = 0 := by
  constructor
  · intro h
    ext i j
    have hm := h (Sum.map id (fun _ : Fin 1 ↦ i) ∘ finSumFinEquiv.symm)
      (Sum.map id (fun _ : Fin 1 ↦ j) ∘ finSumFinEquiv.symm)
    have he : (Matrix.fromBlocks (1 : Matrix (Fin r) (Fin r) R) 0 0 X).submatrix
        (Sum.map id fun _ : Fin 1 ↦ i) (Sum.map id fun _ : Fin 1 ↦ j) =
        Matrix.fromBlocks 1 0 0 (Matrix.of fun _ _ ↦ X i j) := by
      ext (x | x) (y | y) <;> rfl
    rw [← Matrix.submatrix_submatrix, Matrix.det_submatrix_equiv_self, he] at hm
    simpa using hm
  · rintro rfl
    have h := minorsZero_mul_left r (Matrix.fromRows (1 : Matrix (Fin r) (Fin r) R)
      (0 : Matrix (Fin a) (Fin r) R)) _
      (minorsZero_small r (Matrix.fromCols (1 : Matrix (Fin r) (Fin r) R)
        (0 : Matrix (Fin r) (Fin b) R)) (by simp))
    simpa only [Matrix.fromRows_mul_fromCols, Matrix.one_mul, Matrix.mul_zero,
      Matrix.zero_mul] using h

/-- Let `k` be a commutative ring, let `Ui * U = 1` and `V * Vi = 1` for matrices over `k` with
finite index types, and let `U * A * V` be the block matrix with the `r × r` identity as its upper
left block and zeros elsewhere. Then the minors of size `r + 1` of the dual-number matrix with
value `A` and derivative `B` all vanish if and only if the lower right block of `U * B * V` is
zero. -/
private theorem minorsZero_dualMatrix {k M N : Type*} [CommRing k] [Fintype M] [Fintype N]
    [DecidableEq M] [DecidableEq N] {r a b : ℕ}
    (U : Matrix (Fin r ⊕ Fin a) M k) (Ui : Matrix M (Fin r ⊕ Fin a) k)
    (V : Matrix N (Fin r ⊕ Fin b) k) (Vi : Matrix (Fin r ⊕ Fin b) N k)
    (hU : Ui * U = 1) (hV : V * Vi = 1) (A B : Matrix M N k)
    (hA : U * A * V = Matrix.fromBlocks 1 0 0 0) :
    minorsZero r (dualMatrix A B) ↔ (U * B * V).toBlocks₂₂ = 0 := by
  obtain ⟨P, Q, S, T, hB⟩ : ∃ P Q S T, U * B * V = Matrix.fromBlocks P Q S T :=
    ⟨_, _, _, _, (Matrix.fromBlocks_toBlocks _).symm⟩
  let C : Matrix (Fin r ⊕ Fin a) (Fin r ⊕ Fin a) k := Matrix.fromBlocks P 0 S 0
  let D : Matrix (Fin r ⊕ Fin b) (Fin r ⊕ Fin b) k := Matrix.fromBlocks 0 Q 0 0
  have he : dualMatrix U (-(C * U)) * dualMatrix A B * dualMatrix V (-(V * D)) =
      Matrix.fromBlocks 1 0 0 (dualMatrix 0 T) := by
    have h : U * A * -(V * D) + (U * B + -(C * U) * A) * V = Matrix.fromBlocks 0 0 0 T := by
      calc
        _ = U * B * V - C * (U * A * V) - U * A * V * D := by
          simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.add_mul, Matrix.mul_assoc]; abel
        _ = _ := by
          rw [hA, hB]
          simp [C, D, Matrix.fromBlocks_multiply, sub_eq_add_neg, Matrix.fromBlocks_neg,
            Matrix.fromBlocks_add]
    rw [dualMatrix_mul, dualMatrix_mul, hA, h, ← dualMatrix_one]
    apply Matrix.ext
    rintro (i | i) (j | j) <;> rfl
  rw [← minorsZero_transform r (dualMatrix U (-(C * U))) (dualMatrix Ui (Ui * C))
    (dualMatrix V (-(V * D))) (dualMatrix Vi (D * Vi)) ?_ ?_, he, minorsZero_fromBlocks, hB,
    Matrix.toBlocks_fromBlocks₂₂]
  · exact ⟨fun h ↦ Matrix.ext fun i j ↦ congrArg TrivSqZeroExt.snd (congrFun₂ h i j),
      fun h ↦ by rw [h]; rfl⟩
  · simp [dualMatrix_mul, hU, Matrix.mul_assoc, dualMatrix_one]
  · simp [dualMatrix_mul, hV, Matrix.mul_assoc, dualMatrix_one]

private theorem mem_tangent_dual {k : Type*} [Field k] {m n r : ℕ}
    (A B : Matrix (Fin m) (Fin n) k) (hA : Matrix.rank A ≤ r) :
    (fun ij ↦ B ij.1 ij.2) ∈ tangent r A ↔
      minorsZero r (dualMatrix A B) := by
  have hz := minorsZero_of_rank r A hA
  have he (rows : Fin (r + 1) ↪ Fin m) (cols : Fin (r + 1) ↪ Fin n) :
      ((dualMatrix A B).submatrix rows cols).det =
        dual 0 (differential (minorPolynomial r rows cols) (fun ij ↦ A ij.1 ij.2)
          (fun ij ↦ B ij.1 ij.2)) := by
    have h := eval_dual (fun ij ↦ A ij.1 ij.2) (fun ij ↦ B ij.1 ij.2)
      (minorPolynomial r rows cols)
    rw [eval_minorPolynomial, hz rows cols] at h
    rw [← h, minorPolynomial, AlgHom.map_det]
    congr 1
    apply Matrix.ext
    intro i j
    exact Eq.symm (MvPolynomial.aeval_X _ _)
  rw [tangent, minorIdeal, tangentIdeal_span]
  · simp only [Submodule.mem_iInf, LinearMap.mem_ker, Set.forall_mem_range]
    exact ⟨fun h ↦ minorsZero_of_embeddings r _ fun rows cols ↦
        (he rows cols).trans (congrArg (dual 0) (h (rows, cols))),
      fun h p ↦ congrArg TrivSqZeroExt.snd ((he p.1 p.2).symm.trans (h p.1 p.2))⟩
  · rintro f ⟨⟨rows, cols⟩, rfl⟩
    simpa using hz rows cols

/-- The rank-exactly-`r` stratum has the expected tangent dimension.

No bound `r < m`, `r < n` is needed: in the boundary cases `r = m` or `r = n` (full row or
column rank) the formula reads `r * (m + n - r) = m * n`. The statement of Harris, Example 14.16,
for `r < min m n` is the special case. -/
theorem finrank_tangent {k : Type*} [Field k] {m n r : ℕ}
    (A : Matrix (Fin m) (Fin n) k)
    (hA : Matrix.rank A = r) :
    Module.finrank k (tangent r A) = r * (m + n - r) := by
  subst r
  obtain ⟨U, Ui, V, Vi, hU, hUi, hV, hVi, hn⟩ := Matrix.RankManifold.exists_normalForm A rfl
  let f : ((Fin m × Fin n) → k) →ₗ[k] Matrix (Fin (Fintype.card (Fin m) - A.rank))
      (Fin (Fintype.card (Fin n) - A.rank)) k :=
    { toFun v := (U * Matrix.of (fun i j ↦ v (i, j)) * V).toBlocks₂₂
      map_add' x y := congrArg Matrix.toBlocks₂₂
        ((congrArg (· * V) (Matrix.mul_add U _ _)).trans (Matrix.add_mul _ _ V))
      map_smul' c x := congrArg Matrix.toBlocks₂₂
        ((congrArg (· * V) (Matrix.mul_smul U c _)).trans (Matrix.smul_mul c _ V)) }
  have hker : LinearMap.ker f = tangent A.rank A := by
    ext v
    exact ((mem_tangent_dual A (Matrix.of fun i j ↦ v (i, j)) le_rfl).trans
      (minorsZero_dualMatrix U Ui V Vi hUi hV A _ hn)).symm
  have hf : Function.Surjective f := fun D ↦ by
    refine ⟨fun ij ↦ (Ui * Matrix.fromBlocks 0 0 0 D * Vi : Matrix _ _ k) ij.1 ij.2, ?_⟩
    change (U * (Ui * Matrix.fromBlocks 0 0 0 D * Vi) * V).toBlocks₂₂ = D
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hU, Matrix.one_mul, Matrix.mul_assoc, hVi,
      Matrix.mul_one, Matrix.toBlocks_fromBlocks₂₂]
  have hd := f.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hf, hker, finrank_top] at hd
  simp only [Module.finrank_matrix, Module.finrank_pi, Fintype.card_prod,
    Fintype.card_fin, CommSemiring.finrank_self, mul_one] at hd
  have hc := Matrix.RankManifold.dim_add_codim A.rank_le_height A.rank_le_width
  omega

end WantedExt.AlgebraicGeometry.DeterminantalTangentWanted
