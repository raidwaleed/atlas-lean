/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.TangentCone.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Algebra.Order.Star.Real

/-!
# The local manifold structure of rank-`k` matrices

Let `F` be an `n × r` real matrix of rank exactly `k` (`n = card ι`, `r = card κ`).

* Block (Schur complement) coordinates, over any field: for `A` invertible,
  `rank [[A, B], [C, D]] = card m + rank (D - C A⁻¹ B)`, hence `[[A, B], [C, D]]` has rank
  `card m` iff `D - C A⁻¹ B = 0`, and rank `≤ card m` iff rank `= card m`
  (`Matrix.rank_fromBlocks_of_isUnit_det`, `Matrix.rank_fromBlocks_eq_card_iff`,
  `Matrix.rank_fromBlocks_le_card_iff`). A rank-`k` matrix has an invertible `k × k`
  submatrix, so its rows and columns can be permuted into this block form
  (`Matrix.exists_isUnit_det_submatrix_of_rank_eq`, `Matrix.exists_reindex_isUnit_det_toBlocks₁₁`).
* Local structure (real matrices): `{M | k ≤ rank M}` is open, so near `F` the sets
  `{rank ≤ k}` and `{rank = k}` coincide; on the open block chart where the top-left block is
  invertible, rank `≤ card m` iff rank `= card m` iff the Schur complement vanishes.
  `RankManifold.exists_localGraph`: near `F`, in linear coordinates
  `ℝ^(k(n+r-k)) × ℝ^((n-k)(r-k))`, `{rank ≤ k} = {rank = k}` is the graph of a `C^∞` map on
  an open set, i.e. a smooth embedded submanifold of dimension `k(n+r-k)`.
* Tangent and normal spaces: `RankManifold.tangentSpace F` is
  `{X | uᵀ X v = 0 whenever uᵀ F = 0 and F v = 0}` and `RankManifold.normalSpace F` is
  `{Y | Fᵀ Y = 0 ∧ Y Fᵀ = 0}`. Over any field they have dimensions `k(n+r-k)` and
  `(n-k)(r-k)`, and the normal space is exactly the trace-form orthogonal complement of the
  tangent space; over `ℝ` they are complementary, and the tangent cone of `{rank ≤ k}` at
  `F` is the tangent space.
* Endpoints: `k = 0` (`F = 0`, the locus is a point, the normal space is everything) and
  `k = min n r` (the locus is open, the normal space is zero) are covered by the same
  statements. For `n = r = 2`, `k = 1` the normal space has dimension `1` (codimension `1`).

## References

* The rank-`k` locus as a smooth submanifold via Schur-complement coordinates is standard;
  see e.g. J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Springer, 2013, Ch. 5
  (regular level sets), applied to the block chart.
-/

@[expose] public section

open Matrix
open scoped Topology ContDiff

namespace Matrix

variable {K : Type*} [Field K]

/-- The rank of a block-diagonal matrix is the sum of the ranks of the diagonal blocks. -/
theorem rank_fromBlocks_zero₁₂_zero₂₁ {m n p q : Type*} [Fintype m] [Fintype n] [Fintype p]
    [Fintype q] (A : Matrix m n K) (D : Matrix p q K) :
    (fromBlocks A 0 0 D).rank = A.rank + D.rank := by
  classical
  let e₁ := LinearEquiv.sumArrowLequivProdArrow m p K K
  let e₂ := LinearEquiv.sumArrowLequivProdArrow n q K K
  have hcomp : (fromBlocks A 0 0 D).mulVecLin =
      e₁.symm.toLinearMap ∘ₗ (A.mulVecLin.prodMap D.mulVecLin) ∘ₗ e₂.toLinearMap := by
    apply LinearMap.ext
    intro x
    funext i
    cases i with
    | inl i => simp [e₁, e₂, fromBlocks_mulVec]; rfl
    | inr i => simp [e₁, e₂, fromBlocks_mulVec]; rfl
  rw [← finrank_range_mulVecLin, ← finrank_range_mulVecLin A, ← finrank_range_mulVecLin D, hcomp,
    LinearMap.range_comp, LinearMap.range_comp, LinearEquiv.range, Submodule.map_top,
    LinearMap.range_prodMap, LinearEquiv.finrank_map_eq,
    (Submodule.prodEquiv _ _).finrank_eq, Module.finrank_prod]

/-- A matrix has rank zero iff it is zero. -/
theorem rank_eq_zero_iff {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n K) :
    A.rank = 0 ↔ A = 0 := by
  classical
  refine ⟨fun h => ?_, fun h => h ▸ rank_zero⟩
  rw [← finrank_range_mulVecLin, Submodule.finrank_eq_zero, LinearMap.range_eq_bot] at h
  exact ext_of_mulVec_single fun j => by simpa using DFunLike.congr_fun h (Pi.single j 1)

/-- **Schur rank additivity.** If the top-left block `A` is invertible, the rank of
`[[A, B], [C, D]]` is `card m` plus the rank of the Schur complement `D - C A⁻¹ B`. -/
theorem rank_fromBlocks_of_isUnit_det {m p q : Type*} [Fintype m] [Fintype p] [Fintype q]
    [DecidableEq m] [DecidableEq p] [DecidableEq q]
    (A : Matrix m m K) (B : Matrix m q K) (C : Matrix p m K) (D : Matrix p q K)
    (hA : IsUnit A.det) :
    (fromBlocks A B C D).rank = Fintype.card m + (D - C * A⁻¹ * B).rank := by
  let _ := A.invertibleOfIsUnitDet hA
  have hL : IsUnit (fromBlocks 1 0 (C * ⅟A) 1 : Matrix (m ⊕ p) (m ⊕ p) K).det := by simp
  have hU : IsUnit (fromBlocks 1 (⅟A * B) 0 1 : Matrix (m ⊕ q) (m ⊕ q) K).det := by simp
  rw [fromBlocks_eq_of_invertible₁₁ A B C D, rank_mul_eq_left_of_isUnit_det _ _ hU,
    rank_mul_eq_right_of_isUnit_det _ _ hL, rank_fromBlocks_zero₁₂_zero₂₁,
    rank_of_isUnit A ((isUnit_iff_isUnit_det A).mpr hA), invOf_eq_nonsing_inv]

/-- **Schur-complement characterization.** With `A` invertible, `[[A, B], [C, D]]` has rank
`card m` iff `D - C A⁻¹ B = 0`. -/
theorem rank_fromBlocks_eq_card_iff {m p q : Type*} [Fintype m] [Fintype p] [Fintype q]
    [DecidableEq m] [DecidableEq p] [DecidableEq q]
    (A : Matrix m m K) (B : Matrix m q K) (C : Matrix p m K) (D : Matrix p q K)
    (hA : IsUnit A.det) :
    (fromBlocks A B C D).rank = Fintype.card m ↔ D - C * A⁻¹ * B = 0 := by
  rw [rank_fromBlocks_of_isUnit_det A B C D hA, ← rank_eq_zero_iff]
  omega

/-- With `A` invertible, `[[A, B], [C, D]]` has rank at most `card m` iff `D - C A⁻¹ B = 0`. -/
theorem rank_fromBlocks_le_card_iff {m p q : Type*} [Fintype m] [Fintype p] [Fintype q]
    [DecidableEq m] [DecidableEq p] [DecidableEq q]
    (A : Matrix m m K) (B : Matrix m q K) (C : Matrix p m K) (D : Matrix p q K)
    (hA : IsUnit A.det) :
    (fromBlocks A B C D).rank ≤ Fintype.card m ↔ D - C * A⁻¹ * B = 0 := by
  rw [rank_fromBlocks_of_isUnit_det A B C D hA, ← rank_eq_zero_iff]
  omega

section MinorHelpers

private theorem exists_linearIndependent_row_of_rank_eq {ι κ : Type*} [Fintype ι] [Fintype κ] {k : ℕ}
    (G : Matrix ι κ K) (hG : G.rank = k) :
    ∃ r : Fin k ↪ ι, LinearIndependent K (G.row ∘ r) := by
  classical
  obtain ⟨ι', a, ha, hspan, hli⟩ := exists_linearIndependent' K G.row
  have : Fintype ι' := Fintype.ofInjective a ha
  have hcard : Fintype.card ι' = k := by
    rw [← hG, rank_eq_finrank_span_row, ← hspan, finrank_span_eq_card hli]
  let e : Fin k ≃ ι' := (Fintype.equivFinOfCardEq hcard).symm
  exact ⟨⟨a ∘ e, ha.comp e.injective⟩, hli.comp e e.injective⟩

private theorem exists_linearIndependent_row_of_le_rank {ι κ : Type*} [Fintype ι] [Fintype κ] {k : ℕ}
    (G : Matrix ι κ K) (hG : k ≤ G.rank) :
    ∃ r : Fin k ↪ ι, LinearIndependent K (G.row ∘ r) := by
  obtain ⟨r, hr⟩ := exists_linearIndependent_row_of_rank_eq G rfl
  exact ⟨(Fin.castLEEmb hG).trans r, hr.comp _ (Fin.castLEEmb hG).injective⟩

/-- A matrix of rank at least `k` has an invertible `k × k` submatrix. -/
private theorem exists_isUnit_det_submatrix_of_le_rank {ι κ : Type*} [Fintype ι] [Fintype κ] {k : ℕ}
    (F : Matrix ι κ K) (hF : k ≤ F.rank) :
    ∃ (r : Fin k ↪ ι) (c : Fin k ↪ κ), IsUnit (F.submatrix r c).det := by
  classical
  obtain ⟨c, hc⟩ := exists_linearIndependent_row_of_le_rank (k := k) Fᵀ
    (by rw [rank_transpose]; exact hF)
  have hG : (F.submatrix id c).rank = k := by
    rw [← rank_transpose, LinearIndependent.rank_matrix (M := (F.submatrix id c)ᵀ) hc,
      Fintype.card_fin]
  obtain ⟨r, hr⟩ := exists_linearIndependent_row_of_rank_eq _ hG
  exact ⟨r, c, by rwa [← isUnit_iff_isUnit_det, ← linearIndependent_row_iff_isUnit]⟩

end MinorHelpers

/-- A matrix of rank `k` has an invertible `k × k` submatrix (a nonzero `k`-minor). -/
theorem exists_isUnit_det_submatrix_of_rank_eq {ι κ : Type*} [Fintype ι] [Fintype κ] {k : ℕ}
    (F : Matrix ι κ K) (hF : F.rank = k) :
    ∃ (r : Fin k ↪ ι) (c : Fin k ↪ κ), IsUnit (F.submatrix r c).det := by
  exact exists_isUnit_det_submatrix_of_le_rank F hF.ge

/-- An embedding `Fin k ↪ Fin n` extends to a splitting `Fin n ≃ Fin k ⊕ Fin (n - k)`. -/
private theorem exists_equiv_sum_symm_inl_fin {n k : ℕ} (r : Fin k ↪ Fin n) :
    ∃ e : Fin n ≃ Fin k ⊕ Fin (n - k), ∀ i, e.symm (Sum.inl i) = r i := by
  classical
  have hcard : Fintype.card {a // a ∉ Set.range r} = n - k := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Set.card_range_of_injective r.injective,
      Fintype.card_fin]
  let e : Fin n ≃ Fin k ⊕ Fin (n - k) :=
    (Equiv.sumCompl (· ∈ Set.range r)).symm.trans
      ((Equiv.ofInjective r r.injective).symm.sumCongr (Fintype.equivFinOfCardEq hcard))
  refine ⟨e, fun i => ?_⟩
  simp [e, Equiv.sumCompl_apply_inl]

/-- The rows and columns of an `n × r` matrix of rank `k` can be permuted into block form
`[[A, B], [C, D]]` with invertible `k × k` block `A`. -/
theorem exists_reindex_isUnit_det_toBlocks₁₁ {n r k : ℕ} (F : Matrix (Fin n) (Fin r) K)
    (hF : F.rank = k) :
    ∃ (e₁ : Fin n ≃ Fin k ⊕ Fin (n - k)) (e₂ : Fin r ≃ Fin k ⊕ Fin (r - k)),
      IsUnit (reindex e₁ e₂ F).toBlocks₁₁.det := by
  obtain ⟨ρ, γ, h⟩ := exists_isUnit_det_submatrix_of_rank_eq F hF
  obtain ⟨e₁, he₁⟩ := exists_equiv_sum_symm_inl_fin ρ
  obtain ⟨e₂, he₂⟩ := exists_equiv_sum_symm_inl_fin γ
  refine ⟨e₁, e₂, ?_⟩
  rwa [show (reindex e₁ e₂ F).toBlocks₁₁ = F.submatrix ρ γ by ext; simp [toBlocks₁₁, he₁, he₂]]

end Matrix

namespace Matrix.RankManifold

section Defs

variable {K : Type*} [Field K] {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The tangent space at `F` to the locus of matrices of rank `F.rank`:
`{X | uᵀ X v = 0 for all u with uᵀ F = 0 and all v with F v = 0}`. -/
def tangentSpace (F : Matrix ι κ K) : Submodule K (Matrix ι κ K) where
  carrier := {X | ∀ (u : ι → K) (v : κ → K), u ᵥ* F = 0 → F *ᵥ v = 0 → u ⬝ᵥ (X *ᵥ v) = 0}
  add_mem' {X Y} hX hY u v hu hv := by
    rw [add_mulVec, dotProduct_add, hX u v hu hv, hY u v hu hv, add_zero]
  zero_mem' u v _ _ := by simp
  smul_mem' c X hX u v hu hv := by
    rw [smul_mulVec, dotProduct_smul, hX u v hu hv, smul_zero]

/-- The normal space at `F`: matrices whose columns lie in the left kernel of `F` and whose
rows lie in the kernel of `F`, i.e. `{Y | Fᵀ Y = 0 ∧ Y Fᵀ = 0}`. -/
def normalSpace (F : Matrix ι κ K) : Submodule K (Matrix ι κ K) where
  carrier := {Y | Fᵀ * Y = 0 ∧ Y * Fᵀ = 0}
  add_mem' {X Y} hX hY := ⟨by rw [Matrix.mul_add, hX.1, hY.1, add_zero],
    by rw [Matrix.add_mul, hX.2, hY.2, add_zero]⟩
  zero_mem' := ⟨Matrix.mul_zero _, Matrix.zero_mul _⟩
  smul_mem' c X hX := ⟨by rw [Matrix.mul_smul, hX.1, smul_zero],
    by rw [Matrix.smul_mul, hX.2, smul_zero]⟩

end Defs

section Algebra

variable {K : Type*} [Field K]

/-- Block chart, part 1: if the top-left block is invertible, rank `≤ card m` iff
rank `= card m`. -/
theorem rank_le_iff_rank_eq_of_isUnit_det_toBlocks₁₁ {m p q : Type*} [Fintype m] [Fintype p]
    [Fintype q] [DecidableEq m] [DecidableEq p] [DecidableEq q]
    (M : Matrix (m ⊕ p) (m ⊕ q) K) (hM : IsUnit M.toBlocks₁₁.det) :
    M.rank ≤ Fintype.card m ↔ M.rank = Fintype.card m := by
  obtain ⟨A, B, C, D, rfl⟩ : ∃ A B C D, M = fromBlocks A B C D :=
    ⟨_, _, _, _, (fromBlocks_toBlocks M).symm⟩
  rw [toBlocks_fromBlocks₁₁] at hM
  rw [rank_fromBlocks_le_card_iff A B C D hM, rank_fromBlocks_eq_card_iff A B C D hM]

/-- Block chart, part 2: if the top-left block is invertible, rank `= card m` iff the Schur
complement vanishes. -/
theorem rank_eq_iff_toBlocks₂₂_eq_of_isUnit_det_toBlocks₁₁ {m p q : Type*} [Fintype m]
    [Fintype p] [Fintype q] [DecidableEq m] [DecidableEq p] [DecidableEq q]
    (M : Matrix (m ⊕ p) (m ⊕ q) K) (hM : IsUnit M.toBlocks₁₁.det) :
    M.rank = Fintype.card m ↔ M.toBlocks₂₂ = M.toBlocks₂₁ * M.toBlocks₁₁⁻¹ * M.toBlocks₁₂ := by
  obtain ⟨A, B, C, D, rfl⟩ : ∃ A B C D, M = fromBlocks A B C D :=
    ⟨_, _, _, _, (fromBlocks_toBlocks M).symm⟩
  rw [toBlocks_fromBlocks₁₁] at hM
  rw [rank_fromBlocks_eq_card_iff A B C D hM, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂,
    toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂, sub_eq_zero]

/-- Dimension count: `k(n+r-k) + (n-k)(r-k) = nr` for `k ≤ n` and `k ≤ r`. -/
theorem dim_add_codim {n r k : ℕ} (hn : k ≤ n) (hr : k ≤ r) :
    k * (n + r - k) + (n - k) * (r - k) = n * r := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hn
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hr
  have h1 : k + a + (k + b) - k = k + a + b := by omega
  rw [h1, Nat.add_sub_cancel_left, Nat.add_sub_cancel_left]
  ring

section Aux

private theorem mem_normalSpace {ι κ : Type*} [Fintype ι] [Fintype κ] {F Y : Matrix ι κ K} :
    Y ∈ normalSpace F ↔ Fᵀ * Y = 0 ∧ Y * Fᵀ = 0 :=
  Iff.rfl

variable {ι κ ι' κ' : Type*} [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ']
  [DecidableEq ι] [DecidableEq κ] [DecidableEq ι'] [DecidableEq κ']

omit [DecidableEq ι'] [DecidableEq κ'] in
private theorem trace_change {P : Matrix ι' ι K} {P' : Matrix ι ι' K} {Q : Matrix κ κ' K}
    {Q' : Matrix κ' κ K} (hP' : P' * P = 1) (hQ : Q * Q' = 1) (X Y : Matrix ι κ K) :
    ((P * X * Q)ᵀ * (P'ᵀ * Y * Q'ᵀ)).trace = (Xᵀ * Y).trace := by
  rw [transpose_mul, transpose_mul, Matrix.mul_assoc, trace_mul_comm]
  simp only [Matrix.mul_assoc]
  rw [← transpose_mul Q Q', hQ, transpose_one, Matrix.mul_one, ← Matrix.mul_assoc Pᵀ,
    ← transpose_mul P', hP', transpose_one, Matrix.one_mul]

omit [DecidableEq ι'] [DecidableEq κ'] in
/-- For matrices over a field `K` with finite index types `ι`, `κ`, `ι'`, `κ'`, where `ι` and
`κ` have decidable equality: if `P' * P = 1` and `Q * Q' = 1`, then `X ↦ P' X Q'` undoes
`X ↦ P X Q`. -/
private theorem mul_mul_mul_mul_cancel {P : Matrix ι' ι K} {P' : Matrix ι ι' K}
    {Q : Matrix κ κ' K} {Q' : Matrix κ' κ K} (hP' : P' * P = 1) (hQ : Q * Q' = 1)
    (X : Matrix ι κ K) : P' * (P * X * Q) * Q' = X := by
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hP', Matrix.one_mul, Matrix.mul_assoc, hQ,
    Matrix.mul_one]

/-- The linear equivalence `X ↦ P X Q` with inverse `X ↦ P' X Q'`. -/
private def changeEquiv (P : Matrix ι' ι K) (P' : Matrix ι ι' K) (Q : Matrix κ κ' K)
    (Q' : Matrix κ' κ K) (hP : P * P' = 1) (hP' : P' * P = 1) (hQ : Q * Q' = 1)
    (hQ' : Q' * Q = 1) : Matrix ι κ K ≃ₗ[K] Matrix ι' κ' K where
  toFun X := P * X * Q
  invFun X := P' * X * Q'
  map_add' X Y := by rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' c X := by rw [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]
  left_inv := mul_mul_mul_mul_cancel hP' hQ
  right_inv := mul_mul_mul_mul_cancel hP hQ'

omit [DecidableEq ι'] [DecidableEq κ'] in
/-- For matrices over a field `K` with finite index types `ι`, `κ`, `ι'`, `κ'`, where `ι` and
`κ` have decidable equality: if `P' * P = 1`, `Q * Q' = 1` and `X` lies in the tangent space at
`F`, then `P X Q` lies in the tangent space at `P F Q`. -/
private theorem mul_mul_mem_tangentSpace {F X : Matrix ι κ K} {P : Matrix ι' ι K}
    {P' : Matrix ι ι' K} {Q : Matrix κ κ' K} {Q' : Matrix κ' κ K} (hP' : P' * P = 1)
    (hQ : Q * Q' = 1) (hX : X ∈ tangentSpace F) : P * X * Q ∈ tangentSpace (P * F * Q) := by
  intro u v hu hv
  have h1 := congrArg (· ᵥ* Q') hu
  have h2 := congrArg (P' *ᵥ ·) hv
  simp only [vecMul_vecMul, Matrix.mul_assoc, hQ, Matrix.mul_one, zero_vecMul] at h1
  simp only [mulVec_mulVec, ← Matrix.mul_assoc, hP', Matrix.one_mul, mulVec_zero] at h2
  rw [← vecMul_vecMul] at h1
  rw [← mulVec_mulVec] at h2
  simpa only [mulVec_mulVec, ← dotProduct_mulVec, Matrix.mul_assoc] using hX _ _ h1 h2

omit [DecidableEq ι'] [DecidableEq κ'] in
/-- For matrices over a field `K` with finite index types `ι`, `κ`, `ι'`, `κ'`, where `ι` and
`κ` have decidable equality: if `P' * P = 1`, `Q * Q' = 1` and `Y` lies in the normal space at
`F`, then `P'ᵀ Y Q'ᵀ` lies in the normal space at `P F Q`. -/
private theorem mul_mul_mem_normalSpace {F Y : Matrix ι κ K} {P : Matrix ι' ι K}
    {P' : Matrix ι ι' K} {Q : Matrix κ κ' K} {Q' : Matrix κ' κ K} (hP' : P' * P = 1)
    (hQ : Q * Q' = 1) (hY : Y ∈ normalSpace F) :
    P'ᵀ * Y * Q'ᵀ ∈ normalSpace (P * F * Q) := by
  have tP : Pᵀ * P'ᵀ = 1 := by rw [← transpose_mul, hP', transpose_one]
  have tQ : Q'ᵀ * Qᵀ = 1 := by rw [← transpose_mul, hQ, transpose_one]
  constructor
  · rw [show (P * F * Q)ᵀ * (P'ᵀ * Y * Q'ᵀ) = Qᵀ * (Fᵀ * ((Pᵀ * P'ᵀ) * Y)) * Q'ᵀ by
      simp only [transpose_mul, Matrix.mul_assoc], tP, Matrix.one_mul, hY.1, Matrix.mul_zero,
      Matrix.zero_mul]
  · rw [show P'ᵀ * Y * Q'ᵀ * (P * F * Q)ᵀ = P'ᵀ * (Y * ((Q'ᵀ * Qᵀ) * Fᵀ)) * Pᵀ by
      simp only [transpose_mul, Matrix.mul_assoc], tQ, Matrix.one_mul, hY.2, Matrix.mul_zero,
      Matrix.zero_mul]

private theorem finrank_tangentSpace_mul_mul (F : Matrix ι κ K)
    {P : Matrix ι' ι K} {P' : Matrix ι ι' K} {Q : Matrix κ κ' K} {Q' : Matrix κ' κ K}
    (hP : P * P' = 1) (hP' : P' * P = 1) (hQ : Q * Q' = 1) (hQ' : Q' * Q = 1) :
    Module.finrank K (tangentSpace (P * F * Q)) = Module.finrank K (tangentSpace F) := by
  have h : tangentSpace (P * F * Q) = (tangentSpace F).map
      (changeEquiv P P' Q Q' hP hP' hQ hQ' : Matrix ι κ K →ₗ[K] Matrix ι' κ' K) := by
    ext X
    rw [Submodule.mem_map_equiv]
    change _ ↔ P' * X * Q' ∈ _
    exact ⟨fun h => by simpa only [mul_mul_mul_mul_cancel hP' hQ] using
      mul_mul_mem_tangentSpace hP hQ' h, fun h => by
        simpa only [mul_mul_mul_mul_cancel hP hQ'] using mul_mul_mem_tangentSpace hP' hQ h⟩
  rw [h, LinearEquiv.finrank_map_eq]

private theorem finrank_normalSpace_mul_mul (F : Matrix ι κ K)
    {P : Matrix ι' ι K} {P' : Matrix ι ι' K} {Q : Matrix κ κ' K} {Q' : Matrix κ' κ K}
    (hP : P * P' = 1) (hP' : P' * P = 1) (hQ : Q * Q' = 1) (hQ' : Q' * Q = 1) :
    Module.finrank K (normalSpace (P * F * Q)) = Module.finrank K (normalSpace F) := by
  have tP : P'ᵀ * Pᵀ = 1 := by rw [← transpose_mul, hP, transpose_one]
  have tP' : Pᵀ * P'ᵀ = 1 := by rw [← transpose_mul, hP', transpose_one]
  have tQ : Q'ᵀ * Qᵀ = 1 := by rw [← transpose_mul, hQ, transpose_one]
  have tQ' : Qᵀ * Q'ᵀ = 1 := by rw [← transpose_mul, hQ', transpose_one]
  have h : normalSpace (P * F * Q) =
      (normalSpace F).map
        (changeEquiv P'ᵀ Pᵀ Q'ᵀ Qᵀ tP tP' tQ tQ' : Matrix ι κ K →ₗ[K] Matrix ι' κ' K) := by
    ext Y
    rw [Submodule.mem_map_equiv]
    change _ ↔ Pᵀ * Y * Qᵀ ∈ _
    exact ⟨fun h => by simpa only [mul_mul_mul_mul_cancel hP' hQ] using
      mul_mul_mem_normalSpace hP hQ' h, fun h => by
        simpa only [mul_mul_mul_mul_cancel tP tQ'] using mul_mul_mem_normalSpace hP' hQ h⟩
  rw [h, LinearEquiv.finrank_map_eq]

end Aux

section NormalForm

private theorem exists_equiv_sum_symm_inl' {ι : Type*} [Fintype ι] {k : ℕ} (r : Fin k ↪ ι) :
    ∃ e : ι ≃ Fin k ⊕ Fin (Fintype.card ι - k), ∀ i, e.symm (Sum.inl i) = r i := by
  classical
  obtain ⟨e, he⟩ := exists_equiv_sum_symm_inl_fin (r.trans (Fintype.equivFin ι).toEmbedding)
  exact ⟨(Fintype.equivFin ι).trans e, fun i => by simp [he]⟩

theorem exists_normalForm {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (F : Matrix ι κ K) {k : ℕ} (hF : F.rank = k) :
    ∃ (P : Matrix (Fin k ⊕ Fin (Fintype.card ι - k)) ι K)
      (P' : Matrix ι (Fin k ⊕ Fin (Fintype.card ι - k)) K)
      (Q : Matrix κ (Fin k ⊕ Fin (Fintype.card κ - k)) K)
      (Q' : Matrix (Fin k ⊕ Fin (Fintype.card κ - k)) κ K),
      P * P' = 1 ∧ P' * P = 1 ∧ Q * Q' = 1 ∧ Q' * Q = 1 ∧
        P * F * Q = fromBlocks 1 0 0 0 := by
  classical
  obtain ⟨r, c, hrc⟩ := exists_isUnit_det_submatrix_of_rank_eq F hF
  obtain ⟨e₁, he₁⟩ := exists_equiv_sum_symm_inl' r
  obtain ⟨e₂, he₂⟩ := exists_equiv_sum_symm_inl' c
  -- block coordinates: `F` is a permuted `[[A, B], [C, C A⁻¹ B]]`
  obtain ⟨A, B, C, D, hG⟩ : ∃ A B C D, reindex e₁ e₂ F = fromBlocks A B C D :=
    ⟨_, _, _, _, (fromBlocks_toBlocks _).symm⟩
  have hF' : F = (fromBlocks A B C D).submatrix e₁ e₂ := by rw [← hG]; ext; simp
  have hA : IsUnit A.det := by
    rwa [show A = F.submatrix r c by ext i j; simp [hF', ← he₁, ← he₂]]
  obtain rfl : D = C * A⁻¹ * B := sub_eq_zero.1 ((rank_fromBlocks_eq_card_iff A B C D hA).1
    (by rw [← hG, rank_reindex, hF, Fintype.card_fin]))
  have h1 := nonsing_inv_mul A hA
  have h2 := mul_nonsing_inv A hA
  refine ⟨(fromBlocks A⁻¹ 0 (-(C * A⁻¹)) 1).submatrix id e₁,
    (fromBlocks A 0 C 1).submatrix e₁ id, (fromBlocks 1 (-(A⁻¹ * B)) 0 1).submatrix e₂ id,
    (fromBlocks 1 (A⁻¹ * B) 0 1).submatrix id e₂, ?_, ?_, ?_, ?_, ?_⟩
  · rw [submatrix_mul_equiv]
    simp [fromBlocks_multiply, h1, Matrix.mul_assoc]
  · exact (submatrix_mul_equiv _ _ e₁ (Equiv.refl _) e₁).trans (by simp [fromBlocks_multiply, h2])
  · exact (submatrix_mul_equiv _ _ e₂ (Equiv.refl _) e₂).trans (by simp [fromBlocks_multiply])
  · rw [submatrix_mul_equiv]
    simp [fromBlocks_multiply]
  · rw [hF', submatrix_mul_equiv, submatrix_mul_equiv]
    simp [fromBlocks_multiply, h1, Matrix.mul_assoc]

end NormalForm

section BlockModel

variable {m p q : Type*} [Fintype m] [Fintype p] [Fintype q]
  [DecidableEq m] [DecidableEq p] [DecidableEq q]

private theorem mem_tangentSpace_fromBlocks_one (X : Matrix (m ⊕ p) (m ⊕ q) K) :
    X ∈ tangentSpace (fromBlocks (1 : Matrix m m K) 0 0 0) ↔ X.toBlocks₂₂ = 0 := by
  refine ⟨fun hX => ?_, fun hX u v hu hv => ?_⟩
  · ext i j
    simpa [mulVec_single, single_dotProduct, toBlocks₂₂] using hX (Pi.single (Sum.inr i) 1)
      (Pi.single (Sum.inr j) 1) (by ext (a | a) <;> simp) (by ext (a | a) <;> simp)
  · have hu' (a) : u (Sum.inl a) = 0 := by simpa [vecMul_fromBlocks] using congrFun hu (Sum.inl a)
    have hv' (b) : v (Sum.inl b) = 0 := by simpa [fromBlocks_mulVec] using congrFun hv (Sum.inl b)
    have hX' (i j) : X (Sum.inr i) (Sum.inr j) = 0 := congrFun (congrFun hX i) j
    simp [dotProduct, mulVec, Fintype.sum_sum_type, hu', hv', hX']

omit [DecidableEq p] [DecidableEq q] in
private theorem mem_normalSpace_fromBlocks_one (Y : Matrix (m ⊕ p) (m ⊕ q) K) :
    Y ∈ normalSpace (fromBlocks (1 : Matrix m m K) 0 0 0) ↔ fromBlocks 0 0 0 Y.toBlocks₂₂ = Y := by
  obtain ⟨A, B, C, D, rfl⟩ : ∃ A B C D, Y = fromBlocks A B C D :=
    ⟨_, _, _, _, (fromBlocks_toBlocks Y).symm⟩
  rw [mem_normalSpace]
  simp only [fromBlocks_transpose, fromBlocks_multiply, toBlocks_fromBlocks₂₂, ← fromBlocks_zero,
    fromBlocks_inj]
  simp [eq_comm, and_assoc, and_left_comm]

/-- `toBlocks₂₂` as a linear map. -/
private def toBlocks₂₂ₗ : Matrix (m ⊕ p) (m ⊕ q) K →ₗ[K] Matrix p q K where
  toFun := toBlocks₂₂
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- `Z ↦ fromBlocks 0 0 0 Z` as a linear map. -/
private def fromBlocks₂₂ₗ : Matrix p q K →ₗ[K] Matrix (m ⊕ p) (m ⊕ q) K where
  toFun Z := fromBlocks 0 0 0 Z
  map_add' Z W := by simp [fromBlocks_add]
  map_smul' c Z := by simp [fromBlocks_smul]

private theorem finrank_tangentSpace_fromBlocks_one :
    Module.finrank K (tangentSpace (fromBlocks (1 : Matrix m m K) 0 0 (0 : Matrix p q K))) +
      Fintype.card p * Fintype.card q =
      (Fintype.card m + Fintype.card p) * (Fintype.card m + Fintype.card q) := by
  have hker : tangentSpace (fromBlocks (1 : Matrix m m K) 0 0 (0 : Matrix p q K)) =
      LinearMap.ker (toBlocks₂₂ₗ (K := K) (m := m) (p := p) (q := q)) := by
    ext X
    rw [mem_tangentSpace_fromBlocks_one, LinearMap.mem_ker]
    rfl
  have hrange : LinearMap.range (toBlocks₂₂ₗ (K := K) (m := m) (p := p) (q := q)) = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro Z
    exact ⟨fromBlocks 0 0 0 Z, toBlocks_fromBlocks₂₂ _ _ _ _⟩
  have h := LinearMap.finrank_range_add_finrank_ker
    (toBlocks₂₂ₗ (K := K) (m := m) (p := p) (q := q))
  rw [hrange, finrank_top, ← hker, Module.finrank_matrix, Module.finrank_matrix,
    Module.finrank_self, Fintype.card_sum, Fintype.card_sum] at h
  simpa [add_comm] using h

omit [DecidableEq p] [DecidableEq q] in
private theorem finrank_normalSpace_fromBlocks_one :
    Module.finrank K (normalSpace (fromBlocks (1 : Matrix m m K) 0 0 (0 : Matrix p q K))) =
      Fintype.card p * Fintype.card q := by
  have hrange : normalSpace (fromBlocks (1 : Matrix m m K) 0 0 (0 : Matrix p q K)) =
      LinearMap.range (fromBlocks₂₂ₗ (K := K) (m := m) (p := p) (q := q)) := by
    ext Y
    rw [mem_normalSpace_fromBlocks_one]
    exact ⟨fun h => ⟨_, h⟩, by rintro ⟨Z, rfl⟩; rfl⟩
  have hinj : Function.Injective (fromBlocks₂₂ₗ (K := K) (m := m) (p := p) (q := q)) :=
    fun Z W h => by simpa [fromBlocks₂₂ₗ] using congrArg toBlocks₂₂ h
  rw [hrange, LinearMap.finrank_range_of_inj hinj, Module.finrank_matrix, Module.finrank_self,
    mul_one]

private theorem trace_eq_zero_fromBlocks_one {X Y : Matrix (m ⊕ p) (m ⊕ q) K}
    (hX : X ∈ tangentSpace (fromBlocks (1 : Matrix m m K) 0 0 0))
    (hY : Y ∈ normalSpace (fromBlocks (1 : Matrix m m K) 0 0 0)) :
    (Xᵀ * Y).trace = 0 := by
  rw [mem_tangentSpace_fromBlocks_one] at hX
  rw [mem_normalSpace_fromBlocks_one] at hY
  rw [← hY, ← fromBlocks_toBlocks X, hX]
  simp [fromBlocks_transpose, fromBlocks_multiply, Matrix.trace, Fintype.sum_sum_type]

end BlockModel

section TangentMembers

private theorem mul_mem_tangentSpace {ι κ : Type*} [Fintype ι] [Fintype κ] (F : Matrix ι κ K)
    (Z : Matrix κ κ K) : F * Z ∈ tangentSpace F := by
  intro u v hu _
  rw [← mulVec_mulVec, dotProduct_mulVec, hu, zero_dotProduct]

private theorem mul_mem_tangentSpace' {ι κ : Type*} [Fintype ι] [Fintype κ] (F : Matrix ι κ K)
    (Z : Matrix ι ι K) : Z * F ∈ tangentSpace F := by
  intro u v _ hv
  rw [← mulVec_mulVec, hv, mulVec_zero, dotProduct_zero]

end TangentMembers

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The tangent space at a rank-`k` matrix has dimension `k(n+r-k)`. -/
theorem finrank_tangentSpace (F : Matrix ι κ K) {k : ℕ} (hF : F.rank = k) :
    Module.finrank K (tangentSpace F) = k * (Fintype.card ι + Fintype.card κ - k) := by
  classical
  obtain ⟨P, P', Q, Q', hP, hP', hQ, hQ', hPFQ⟩ := exists_normalForm F hF
  have hk1 : k ≤ Fintype.card ι := hF ▸ rank_le_card_height F
  have hk2 : k ≤ Fintype.card κ := hF ▸ rank_le_card_width F
  have h := finrank_tangentSpace_fromBlocks_one (K := K) (m := Fin k)
    (p := Fin (Fintype.card ι - k)) (q := Fin (Fintype.card κ - k))
  rw [← hPFQ, finrank_tangentSpace_mul_mul F hP hP' hQ hQ'] at h
  simp only [Fintype.card_fin, Nat.add_sub_cancel' hk1, Nat.add_sub_cancel' hk2] at h
  have hd := dim_add_codim hk1 hk2
  omega

/-- The normal space at a rank-`k` matrix has dimension `(n-k)(r-k)`. -/
theorem finrank_normalSpace (F : Matrix ι κ K) {k : ℕ} (hF : F.rank = k) :
    Module.finrank K (normalSpace F) = (Fintype.card ι - k) * (Fintype.card κ - k) := by
  classical
  obtain ⟨P, P', Q, Q', hP, hP', hQ, hQ', hPFQ⟩ := exists_normalForm F hF
  rw [← finrank_normalSpace_mul_mul F hP hP' hQ hQ', hPFQ, finrank_normalSpace_fromBlocks_one,
    Fintype.card_fin, Fintype.card_fin]

/-- The normal space is the orthogonal complement of the tangent space for the trace form
`(X, Y) ↦ trace (Xᵀ Y)` (the Frobenius inner product over `ℝ`). -/
theorem mem_normalSpace_iff (F Y : Matrix ι κ K) :
    Y ∈ normalSpace F ↔ ∀ X ∈ tangentSpace F, (Xᵀ * Y).trace = 0 := by
  classical
  refine ⟨fun hY X hX => ?_, fun h => ⟨?_, ?_⟩⟩
  · obtain ⟨P, P', Q, Q', hP, hP', hQ, hQ', hPFQ⟩ := exists_normalForm F rfl
    rw [← trace_change hP' hQ X Y]
    exact trace_eq_zero_fromBlocks_one (hPFQ ▸ mul_mul_mem_tangentSpace hP' hQ hX)
      (hPFQ ▸ mul_mul_mem_normalSpace hP' hQ hY)
  · ext i j
    have h1 := h (F * single i j 1) (mul_mem_tangentSpace F _)
    rwa [transpose_mul, transpose_single, Matrix.mul_assoc, trace_single_mul, one_smul] at h1
  · ext i j
    have h1 := h (single i j 1 * F) (mul_mem_tangentSpace' F _)
    rwa [transpose_mul, transpose_single, Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc,
      trace_single_mul, one_smul] at h1

end Algebra

section Real

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Lower semicontinuity of rank: `{M | k ≤ rank M}` is open. -/
theorem isOpen_setOf_le_rank (k : ℕ) : IsOpen {M : Matrix ι κ ℝ | k ≤ M.rank} := by
  classical
  have h : {M : Matrix ι κ ℝ | k ≤ M.rank} =
      ⋃ (r : Fin k ↪ ι) (c : Fin k ↪ κ), {M | (M.submatrix r c).det ≠ 0} := by
    ext M
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    refine ⟨fun hM => ?_, fun ⟨r, c, h⟩ => ?_⟩
    · obtain ⟨r, c, h⟩ := exists_isUnit_det_submatrix_of_le_rank M hM
      exact ⟨r, c, h.ne_zero⟩
    · rw [← Fintype.card_fin k, ← rank_of_isUnit _ ((isUnit_iff_isUnit_det _).2 (.mk0 _ h))]
      exact rank_submatrix_le M r c
  rw [h]
  exact isOpen_iUnion fun r => isOpen_iUnion fun c =>
    isOpen_ne_fun ((continuous_id.matrix_submatrix r c).matrix_det) continuous_const

/-- Near `F`, rank at most `rank F` is the same as rank exactly `rank F`. -/
theorem eventually_rank_le_iff_rank_eq (F : Matrix ι κ ℝ) :
    ∀ᶠ M in 𝓝 F, (M.rank ≤ F.rank ↔ M.rank = F.rank) := by
  filter_upwards [(isOpen_setOf_le_rank F.rank).mem_nhds (le_refl F.rank)] with M hM
  have hM' : F.rank ≤ M.rank := hM
  omega

/-- The block chart `{M | toBlocks₁₁ M invertible}` is open. -/
theorem isOpen_setOf_isUnit_det_toBlocks₁₁ {m p q : Type*} [Fintype m] [Fintype p] [Fintype q]
    [DecidableEq m] : IsOpen {M : Matrix (m ⊕ p) (m ⊕ q) ℝ | IsUnit M.toBlocks₁₁.det} := by
  simp only [isUnit_iff_ne_zero]
  exact isOpen_ne_fun ((continuous_id.matrix_submatrix Sum.inl Sum.inl).matrix_det)
    continuous_const

/-- Over `ℝ` the tangent and normal spaces are complementary. -/
theorem isCompl_tangentSpace_normalSpace (F : Matrix ι κ ℝ) :
    IsCompl (tangentSpace F) (normalSpace F) := by
  classical
  have hdisj : tangentSpace F ⊓ normalSpace F = ⊥ := by
    refine eq_bot_iff.2 fun X ⟨hXT, hXN⟩ => ?_
    have h := (mem_normalSpace_iff F X).mp hXN X hXT
    rwa [← conjTranspose_eq_transpose_of_trivial, trace_conjTranspose_mul_self_eq_zero_iff] at h
  refine ⟨disjoint_iff.mpr hdisj, codisjoint_iff.mpr (Submodule.eq_top_of_finrank_eq ?_)⟩
  have h := Submodule.finrank_sup_add_finrank_inf_eq (tangentSpace F) (normalSpace F)
  rw [hdisj, finrank_bot, add_zero] at h
  rw [h, finrank_tangentSpace F rfl, finrank_normalSpace F rfl, Module.finrank_matrix,
    Module.finrank_self, mul_one, dim_add_codim (rank_le_card_height F) (rank_le_card_width F)]

section TangentConeHelpers

open Filter

private theorem mul_mul_mem_tangentConeAt {ι' κ' : Type*} [Fintype ι'] [Fintype κ']
    {s : Set (Matrix ι κ ℝ)} {t : Set (Matrix ι' κ' ℝ)} {x y : Matrix ι κ ℝ}
    (A : Matrix ι' ι ℝ) (B : Matrix κ κ' ℝ) (hst : ∀ M ∈ s, A * M * B ∈ t)
    (hy : y ∈ tangentConeAt ℝ s x) : A * y * B ∈ tangentConeAt ℝ t (A * x * B) := by
  obtain ⟨α, l, hl, c, d, hd0, hds, hcd⟩ := exists_fun_of_mem_tangentConeAt hy
  have hcont : Continuous fun M : Matrix ι κ ℝ => A * M * B :=
    (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const
  refine mem_tangentConeAt_of_seq l c (fun n => A * d n * B)
    ((hcont.tendsto' 0 0 (by simp)).comp hd0) (hds.mono fun n hn => ?_)
    (((hcont.tendsto y).comp hcd).congr fun n => ?_)
  · rw [← Matrix.add_mul, ← Matrix.mul_add]
    exact hst _ hn
  · simp [Matrix.mul_smul, Matrix.smul_mul]

variable {k a b : ℕ}

/-- The tangent cone at the model point `fromBlocks 1 0 0 0`. -/
private theorem tangentConeAt_fromBlocks_one :
    tangentConeAt ℝ {M : Matrix (Fin k ⊕ Fin a) (Fin k ⊕ Fin b) ℝ | M.rank ≤ k}
      (fromBlocks 1 0 0 0) =
      (tangentSpace (fromBlocks (1 : Matrix (Fin k) (Fin k) ℝ) 0 0 (0 : Matrix (Fin a) (Fin b) ℝ)) :
        Set (Matrix (Fin k ⊕ Fin a) (Fin k ⊕ Fin b) ℝ)) := by
  ext y
  rw [SetLike.mem_coe, mem_tangentSpace_fromBlocks_one]
  set F₀ : Matrix (Fin k ⊕ Fin a) (Fin k ⊕ Fin b) ℝ := fromBlocks 1 0 0 0
  constructor
  · intro hy
    obtain ⟨α, l, hl, c, d, hd0, hds, hcd⟩ := exists_fun_of_mem_tangentConeAt hy
    have hF₀d : Tendsto (fun n => F₀ + d n) l (𝓝 F₀) := by
      simpa using tendsto_const_nhds.add hd0
    -- the Schur complement equation for `F₀ + d n`, scaled by `c n`
    have hkey : ∀ᶠ n in l, (c n • d n).toBlocks₂₂ =
        (c n • d n).toBlocks₂₁ * ((F₀ + d n).toBlocks₁₁)⁻¹ * (d n).toBlocks₁₂ := by
      filter_upwards [hds, hF₀d.eventually_mem
        (isOpen_setOf_isUnit_det_toBlocks₁₁.mem_nhds (by simp [F₀]))] with n hn hu
      have h := (rank_eq_iff_toBlocks₂₂_eq_of_isUnit_det_toBlocks₁₁ _ hu).mp
        ((rank_le_iff_rank_eq_of_isUnit_det_toBlocks₁₁ _ hu).1 (by rw [Fintype.card_fin]; exact hn))
      rw [show (F₀ + d n).toBlocks₂₂ = (d n).toBlocks₂₂ by ext; simp [F₀, toBlocks₂₂],
        show (F₀ + d n).toBlocks₂₁ = (d n).toBlocks₂₁ by ext; simp [F₀, toBlocks₂₁],
        show (F₀ + d n).toBlocks₁₂ = (d n).toBlocks₁₂ by ext; simp [F₀, toBlocks₁₂]] at h
      rw [show (c n • d n).toBlocks₂₁ = c n • (d n).toBlocks₂₁ from rfl, Matrix.smul_mul,
        Matrix.smul_mul, ← h]
      rfl
    have hinv : Tendsto (fun n => ((F₀ + d n).toBlocks₁₁)⁻¹) l (𝓝 1) := by
      have hc : ContinuousAt Inv.inv F₀.toBlocks₁₁ := continuousAt_matrix_inv _ (by
        simp [F₀, Ring.inverse_eq_inv'])
      have h := hc.tendsto.comp (((continuous_id.matrix_submatrix Sum.inl Sum.inl).tendsto F₀).comp
        hF₀d)
      rwa [show F₀.toBlocks₁₁ = 1 by simp [F₀], inv_one] at h
    have h21 : Tendsto (fun n => (c n • d n).toBlocks₂₁) l (𝓝 y.toBlocks₂₁) :=
      ((continuous_id.matrix_submatrix Sum.inr Sum.inl).tendsto y).comp hcd
    have h12 : Tendsto (fun n => (d n).toBlocks₁₂) l (𝓝 0) :=
      ((continuous_id.matrix_submatrix Sum.inl Sum.inr).tendsto' 0 0 rfl).comp hd0
    have h22 : Tendsto (fun n => (c n • d n).toBlocks₂₂) l (𝓝 y.toBlocks₂₂) :=
      ((continuous_id.matrix_submatrix Sum.inr Sum.inr).tendsto y).comp hcd
    have hc : Continuous fun p : Matrix (Fin a) (Fin k) ℝ × Matrix (Fin k) (Fin k) ℝ ×
        Matrix (Fin k) (Fin b) ℝ => p.1 * p.2.1 * p.2.2 := by fun_prop
    have hlim := (hc.tendsto (y.toBlocks₂₁, 1, 0)).comp (h21.prodMk_nhds (hinv.prodMk_nhds h12))
    rw [Matrix.mul_zero] at hlim
    exact tendsto_nhds_unique (h22.congr' hkey) hlim
  · intro hy
    set Z : Matrix (Fin k ⊕ Fin a) (Fin k ⊕ Fin b) ℝ :=
      fromBlocks 0 0 (y.toBlocks₂₁ * y.toBlocks₁₁) (y.toBlocks₂₁ * y.toBlocks₁₂) with hZ
    have hyb : y = fromBlocks y.toBlocks₁₁ y.toBlocks₁₂ y.toBlocks₂₁ 0 := by
      rw [← hy, fromBlocks_toBlocks]
    refine mem_tangentConeAt_of_seq (𝓝[≠] (0 : ℝ)) (fun t => t⁻¹)
      (fun t => t • y + (t ^ 2) • Z) ?_ (.of_forall fun t => ?_) ?_
    · have hcont : Continuous fun t : ℝ => t • y + (t ^ 2) • Z := by fun_prop
      exact (hcont.tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds
    · have hfac : F₀ + (t • y + (t ^ 2) • Z) =
          fromRows (1 : Matrix (Fin k) (Fin k) ℝ) (t • y.toBlocks₂₁) *
            fromCols (1 + t • y.toBlocks₁₁) (t • y.toBlocks₁₂) := by
        rw [fromRows_mul_fromCols]
        conv_lhs => rw [hyb]
        simp [F₀, hZ, fromBlocks_smul, fromBlocks_add, Matrix.mul_add, smul_smul, sq]
      rw [Set.mem_ofPred_eq, hfac]
      exact (rank_mul_le_left _ _).trans ((rank_le_card_width _).trans_eq (Fintype.card_fin k))
    · have hcont : Continuous fun t : ℝ => y + t • Z := by fun_prop
      refine ((hcont.tendsto' 0 y (by simp)).mono_left nhdsWithin_le_nhds).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht' : t ≠ 0 := ht
      rw [smul_add, smul_smul, smul_smul, inv_mul_cancel₀ ht', one_smul, sq,
        inv_mul_cancel_left₀ ht']

end TangentConeHelpers

/-- For matrices over a field `K` with finite index types `ι`, `κ`, `ι'`, `κ'`, where `ι` and
`κ` have decidable equality: if `P' * P = 1` and `Q * Q' = 1`, then
`rank (P * M * Q) = rank M`. -/
private theorem rank_mul_mul_eq_of_mul_eq_one {K : Type*} [Field K] {ι' κ' : Type*}
    [Fintype ι'] [Fintype κ'] [DecidableEq ι] [DecidableEq κ]
    {P : Matrix ι' ι K} {P' : Matrix ι ι' K} {Q : Matrix κ κ' K} {Q' : Matrix κ' κ K}
    (hP' : P' * P = 1) (hQ : Q * Q' = 1) (M : Matrix ι κ K) : (P * M * Q).rank = M.rank := by
  apply le_antisymm
  · exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)
  · calc M.rank = (P' * (P * M * Q) * Q').rank := by rw [mul_mul_mul_mul_cancel hP' hQ]
      _ ≤ (P * M * Q).rank := (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)

/-- The tangent cone of `{rank ≤ k}` at a matrix of rank exactly `k` is the tangent space. -/
theorem tangentConeAt_setOf_rank_le (F : Matrix ι κ ℝ) {k : ℕ} (hF : F.rank = k) :
    tangentConeAt ℝ {M : Matrix ι κ ℝ | M.rank ≤ k} F = (tangentSpace F : Set (Matrix ι κ ℝ)) := by
  classical
  obtain ⟨P, P', Q, Q', hP, hP', hQ, hQ', hPFQ⟩ := exists_normalForm F hF
  have hcancel := mul_mul_mul_mul_cancel hP' hQ
  refine Set.Subset.antisymm (fun y hy => ?_) fun y hy => ?_
  · have h1 := mul_mul_mem_tangentConeAt (t := {M | M.rank ≤ k}) P Q
      (fun M hM => (rank_mul_mul_eq_of_mul_eq_one hP' hQ M).le.trans hM) hy
    rw [hPFQ, tangentConeAt_fromBlocks_one, ← hPFQ] at h1
    simpa only [hcancel, SetLike.mem_coe] using mul_mul_mem_tangentSpace hP hQ' h1
  · have h1 : P * y * Q ∈ (tangentSpace (P * F * Q) : Set _) := mul_mul_mem_tangentSpace hP' hQ hy
    rw [hPFQ, ← tangentConeAt_fromBlocks_one, ← hPFQ] at h1
    simpa only [hcancel] using mul_mul_mem_tangentConeAt (t := {M | M.rank ≤ k}) P' Q'
      (fun M hM => (rank_mul_mul_eq_of_mul_eq_one hP hQ' M).le.trans hM) h1

section LocalGraphHelpers

open Filter

/-- Parameter space `(A, B, C)` of the Schur block chart. -/
private abbrev ChartParam (k a b : ℕ) : Type :=
  (Fin k → Fin k → ℝ) × (Fin k → Fin b → ℝ) × (Fin a → Fin k → ℝ)

/-- Fibre space `D` of the Schur block chart. -/
private abbrev ChartFiber (a b : ℕ) : Type := Fin a → Fin b → ℝ

private theorem finrank_fun_fun (a b : ℕ) : Module.finrank ℝ (Fin a → Fin b → ℝ) = a * b := by
  rw [Module.finrank_pi_fintype]
  simp

/-- Block coordinates `M ↦ ((M₁₁, M₁₂, M₂₁), M₂₂)`. -/
private def blockEquiv (k a b : ℕ) :
    Matrix (Fin k ⊕ Fin a) (Fin k ⊕ Fin b) ℝ ≃ₗ[ℝ] ChartParam k a b × ChartFiber a b where
  toFun M := ((M.toBlocks₁₁, M.toBlocks₁₂, M.toBlocks₂₁), M.toBlocks₂₂)
  invFun w := fromBlocks w.1.1 w.1.2.1 w.1.2.2 w.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv M := fromBlocks_toBlocks M
  right_inv _ := rfl

/-- The Schur-complement map `(A, B, C) ↦ C A⁻¹ B`. -/
private noncomputable def schurMap (k a b : ℕ) (w : ChartParam k a b) : ChartFiber a b :=
  Matrix.of w.2.2 * (Matrix.of w.1)⁻¹ * Matrix.of w.2.1

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem contDiff_det_of_entries {n : Type*} [Fintype n] [DecidableEq n] {M : E → Matrix n n ℝ}
    (hM : ∀ i j, ContDiff ℝ ∞ fun x => M x i j) : ContDiff ℝ ∞ fun x => (M x).det := by
  simp only [det_apply']
  exact ContDiff.sum fun σ _ => contDiff_const.mul (contDiff_prod fun i _ => hM _ _)

private theorem contDiff_adjugate_of_entries {n : Type*} [Fintype n] [DecidableEq n]
    {M : E → Matrix n n ℝ} (hM : ∀ i j, ContDiff ℝ ∞ fun x => M x i j) (i j : n) :
    ContDiff ℝ ∞ fun x => (M x).adjugate i j := by
  simp only [adjugate_apply]
  apply contDiff_det_of_entries
  intro a c
  by_cases h : a = j
  · subst h
    simp only [updateRow_self]
    exact contDiff_const
  · simp only [updateRow_ne h]
    exact hM a c

private theorem contDiffOn_inv_of_entries {n : Type*} [Fintype n] [DecidableEq n]
    {M : E → Matrix n n ℝ} (hM : ∀ i j, ContDiff ℝ ∞ fun x => M x i j) (i j : n) :
    ContDiffOn ℝ ∞ (fun x => (M x)⁻¹ i j) {x | (M x).det ≠ 0} := by
  have h : ∀ x, (M x)⁻¹ i j = ((M x).det)⁻¹ * (M x).adjugate i j := by
    intro x
    rw [inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
  simp only [h]
  exact ((contDiff_det_of_entries hM).contDiffOn.inv fun x hx => hx).mul
    (contDiff_adjugate_of_entries hM i j).contDiffOn

private theorem contDiffOn_schurMap (k a b : ℕ) :
    ContDiffOn ℝ ∞ (schurMap k a b)
      {w : ChartParam k a b | IsUnit (Matrix.of w.1).det} := by
  have hA : ∀ i j, ContDiff ℝ ∞ fun w : ChartParam k a b => Matrix.of w.1 i j :=
    fun i j => (contDiff_apply_apply ℝ i j).comp contDiff_fst
  have hB : ∀ i j, ContDiff ℝ ∞ fun w : ChartParam k a b => w.2.1 i j :=
    fun i j => (contDiff_apply_apply ℝ i j).comp (contDiff_fst.comp contDiff_snd)
  have hC : ∀ i j, ContDiff ℝ ∞ fun w : ChartParam k a b => w.2.2 i j :=
    fun i j => (contDiff_apply_apply ℝ i j).comp (contDiff_snd.comp contDiff_snd)
  have hsub : {w : ChartParam k a b | IsUnit (Matrix.of w.1).det} ⊆
      {w | (Matrix.of w.1).det ≠ 0} := fun w hw => hw.ne_zero
  refine contDiffOn_pi.mpr fun i => contDiffOn_pi.mpr fun j => ?_
  simp only [schurMap, Matrix.mul_apply, Matrix.of_apply]
  refine ContDiffOn.sum fun l _ => ContDiffOn.mul (ContDiffOn.sum fun m _ => ?_)
    (hB l j).contDiffOn
  exact (hC i m).contDiffOn.mul ((contDiffOn_inv_of_entries hA m l).mono hsub)

/-- The local graph at the model point `fromBlocks 1 0 0 0`. -/
private theorem exists_localGraph_fromBlocks_one {k a b d₁ d₂ : ℕ} (hd₁ : k * k + (k * b + a * k) = d₁)
    (hd₂ : a * b = d₂) :
    ∃ (e : Matrix (Fin k ⊕ Fin a) (Fin k ⊕ Fin b) ℝ ≃L[ℝ]
        EuclideanSpace ℝ (Fin d₁) × EuclideanSpace ℝ (Fin d₂))
      (U : Set (EuclideanSpace ℝ (Fin d₁)))
      (g : EuclideanSpace ℝ (Fin d₁) → EuclideanSpace ℝ (Fin d₂)),
      IsOpen U ∧ (e (fromBlocks 1 0 0 0)).1 ∈ U ∧ ContDiffOn ℝ ∞ g U ∧
      ∃ V ∈ 𝓝 (fromBlocks 1 0 0 0 : Matrix (Fin k ⊕ Fin a) (Fin k ⊕ Fin b) ℝ),
        V ∩ {M | M.rank ≤ k} = V ∩ {M | M.rank = k} ∧
        V ∩ {M | M.rank = k} = V ∩ e ⁻¹' {p | p.1 ∈ U ∧ p.2 = g p.1} := by
  classical
  have hφ : Module.finrank ℝ (ChartParam k a b) = Module.finrank ℝ (EuclideanSpace ℝ (Fin d₁)) := by
    simp only [ChartParam, Module.finrank_prod, finrank_fun_fun, finrank_euclideanSpace_fin, hd₁]
  have hψ : Module.finrank ℝ (ChartFiber a b) = Module.finrank ℝ (EuclideanSpace ℝ (Fin d₂)) := by
    simp only [ChartFiber, finrank_fun_fun, finrank_euclideanSpace_fin, hd₂]
  let φ : ChartParam k a b ≃L[ℝ] EuclideanSpace ℝ (Fin d₁) :=
    (LinearEquiv.ofFinrankEq _ _ hφ).toContinuousLinearEquiv
  let ψ : ChartFiber a b ≃L[ℝ] EuclideanSpace ℝ (Fin d₂) :=
    (LinearEquiv.ofFinrankEq _ _ hψ).toContinuousLinearEquiv
  let β : Matrix (Fin k ⊕ Fin a) (Fin k ⊕ Fin b) ℝ ≃L[ℝ] ChartParam k a b × ChartFiber a b :=
    (blockEquiv k a b).toContinuousLinearEquiv
  let e := β.trans (φ.prodCongr ψ)
  let S : Set (ChartParam k a b) := {w | IsUnit (Matrix.of w.1).det}
  let U : Set (EuclideanSpace ℝ (Fin d₁)) := φ.symm ⁻¹' S
  let g : EuclideanSpace ℝ (Fin d₁) → EuclideanSpace ℝ (Fin d₂) :=
    fun x => ψ (schurMap k a b (φ.symm x))
  have he : ∀ M, e M = (φ (M.toBlocks₁₁, M.toBlocks₁₂, M.toBlocks₂₁), ψ M.toBlocks₂₂) :=
    fun M => rfl
  have hSopen : IsOpen S := by
    have hc : Continuous fun w : ChartParam k a b => (Matrix.of w.1).det :=
      Continuous.matrix_det (A := fun w : ChartParam k a b => Matrix.of w.1) continuous_fst
    simpa [S, isUnit_iff_ne_zero] using isOpen_ne_fun hc continuous_const
  refine ⟨e, U, g, hSopen.preimage φ.symm.continuous, ?_, ?_, ?_⟩
  · show φ.symm (e (fromBlocks 1 0 0 0)).1 ∈ S
    rw [he, ContinuousLinearEquiv.symm_apply_apply]
    show IsUnit (fromBlocks (1 : Matrix (Fin k) (Fin k) ℝ) 0 0
      (0 : Matrix (Fin a) (Fin b) ℝ)).toBlocks₁₁.det
    simp
  · exact ψ.contDiff.comp_contDiffOn ((contDiffOn_schurMap k a b).comp φ.symm.contDiff.contDiffOn
      (fun x hx => hx))
  · refine ⟨{M | IsUnit M.toBlocks₁₁.det},
      isOpen_setOf_isUnit_det_toBlocks₁₁.mem_nhds (by simp), ?_, ?_⟩
    · refine Set.ext fun M => and_congr_right fun hM => ?_
      simpa using rank_le_iff_rank_eq_of_isUnit_det_toBlocks₁₁ M hM
    · refine Set.ext fun M => and_congr_right fun hM => ?_
      have h := rank_eq_iff_toBlocks₂₂_eq_of_isUnit_det_toBlocks₁₁ M hM
      rw [Fintype.card_fin] at h
      have hS : φ.symm (e M).1 ∈ S := by rw [he, ContinuousLinearEquiv.symm_apply_apply]; exact hM
      refine h.trans ⟨fun h2 => ⟨hS, ?_⟩, fun h2 => ψ.injective ?_⟩
      · rw [he, h2]
        simp only [g, ContinuousLinearEquiv.symm_apply_apply]
        rfl
      · have h3 : (e M).2 = g (e M).1 := h2.2
        rw [he] at h3
        simp only [g, ContinuousLinearEquiv.symm_apply_apply] at h3
        exact h3

end LocalGraphHelpers

/-- **Local manifold structure.** Near a matrix `F` of rank exactly `k`, the set `{rank ≤ k}`
coincides with `{rank = k}`, and in linear coordinates `ℝ^(k(n+r-k)) × ℝ^((n-k)(r-k))` it is
the graph of a `C^∞` map on an open set: a smooth embedded submanifold of dimension
`k(n+r-k)` and codimension `(n-k)(r-k)`. -/
theorem exists_localGraph (F : Matrix ι κ ℝ) {k : ℕ} (hF : F.rank = k) :
    ∃ (e : Matrix ι κ ℝ ≃L[ℝ]
        EuclideanSpace ℝ (Fin (k * (Fintype.card ι + Fintype.card κ - k))) ×
          EuclideanSpace ℝ (Fin ((Fintype.card ι - k) * (Fintype.card κ - k))))
      (U : Set (EuclideanSpace ℝ (Fin (k * (Fintype.card ι + Fintype.card κ - k)))))
      (g : EuclideanSpace ℝ (Fin (k * (Fintype.card ι + Fintype.card κ - k))) →
        EuclideanSpace ℝ (Fin ((Fintype.card ι - k) * (Fintype.card κ - k)))),
      IsOpen U ∧ (e F).1 ∈ U ∧ ContDiffOn ℝ ∞ g U ∧
      ∃ V ∈ 𝓝 F, V ∩ {M | M.rank ≤ k} = V ∩ {M | M.rank = k} ∧
        V ∩ {M | M.rank = k} = V ∩ e ⁻¹' {p | p.1 ∈ U ∧ p.2 = g p.1} := by
  classical
  obtain ⟨P, P', Q, Q', hP, hP', hQ, hQ', hPFQ⟩ := exists_normalForm F hF
  have hk1 : k ≤ Fintype.card ι := hF ▸ rank_le_card_height F
  have hk2 : k ≤ Fintype.card κ := hF ▸ rank_le_card_width F
  have hd₁ : k * k + (k * (Fintype.card κ - k) + (Fintype.card ι - k) * k) =
      k * (Fintype.card ι + Fintype.card κ - k) := by
    rw [show Fintype.card ι + Fintype.card κ - k =
      k + ((Fintype.card κ - k) + (Fintype.card ι - k)) by omega]
    ring
  obtain ⟨e₀, U, g, hU, hUF, hg, V₀, hV₀, h1, h2⟩ :=
    exists_localGraph_fromBlocks_one (k := k) (a := Fintype.card ι - k)
      (b := Fintype.card κ - k) hd₁ rfl
  let c : Matrix ι κ ℝ ≃L[ℝ]
      Matrix (Fin k ⊕ Fin (Fintype.card ι - k)) (Fin k ⊕ Fin (Fintype.card κ - k)) ℝ :=
    (changeEquiv P P' Q Q' hP hP' hQ hQ').toContinuousLinearEquiv
  have hc : ∀ M, c M = P * M * Q := fun M => rfl
  have hrank : ∀ M : Matrix ι κ ℝ, (c M).rank = M.rank :=
    rank_mul_mul_eq_of_mul_eq_one hP' hQ
  refine ⟨c.trans e₀, U, g, hU, ?_, hg, c ⁻¹' V₀, ?_, Set.ext fun M => ?_, Set.ext fun M => ?_⟩
  · rw [ContinuousLinearEquiv.trans_apply, hc, hPFQ]
    exact hUF
  · exact c.continuous.continuousAt.preimage_mem_nhds (by rw [hc, hPFQ]; exact hV₀)
  · simpa [hrank] using Set.ext_iff.mp h1 (c M)
  · simpa [hrank] using Set.ext_iff.mp h2 (c M)

end Real

section Acceptance

variable {K : Type*} [Field K]

/-- Acceptance (`n = r = 2`, `k = 1`): the normal space has dimension `1` (codimension `1`)
and the tangent space has dimension `3`. -/
theorem finrank_normalSpace_tangentSpace_two_two_one (F : Matrix (Fin 2) (Fin 2) K)
    (hF : F.rank = 1) :
    Module.finrank K (normalSpace F) = 1 ∧ Module.finrank K (tangentSpace F) = 3 := by
  rw [finrank_normalSpace F hF, finrank_tangentSpace F hF]
  simp

/-- Non-vacuity of the acceptance instance: `!![1, 0; 0, 0]` has rank `1`. -/
theorem rank_two_two_one_example : (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) K).rank = 1 := by
  classical
  have h : (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) K) = diagonal ![1, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  rw [h, rank_diagonal, Fintype.card_subtype]
  have hs : (Finset.univ.filter fun x : Fin 2 => ![(1 : K), 0] x ≠ 0) = {0} := by
    ext x
    fin_cases x <;> simp
  rw [hs, Finset.card_singleton]

end Acceptance

end Matrix.RankManifold
