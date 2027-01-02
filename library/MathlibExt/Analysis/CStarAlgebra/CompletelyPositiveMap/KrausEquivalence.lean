/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
  Author: @toskua
-/
module

public import MathlibExt.Analysis.CStarAlgebra.CompletelyPositiveMap.ChoiRank
public import MathlibExt.LinearAlgebra.Matrix.UnitaryBetween

/-!
# Kraus equivalence

This module introduces mixing of a finite Kraus family by a coefficient matrix and
shows that the associated completely positive map is preserved when the
coefficient matrix is an isometry. When the vectorized original family is
linearly independent, every other family representing the same CP map is obtained
by such isometric mixing. In particular, same-index arbitrary Kraus families
defining the same completely positive map are related by a unitary coefficient matrix.
-/

@[expose] public section

open Matrix
open scoped Matrix ComplexOrder InnerProductSpace



namespace CompletelyPositiveMap

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
variable {r s : Type*} [Fintype r] [Fintype s] [DecidableEq r] [DecidableEq s]

/-- **Mixing a Kraus family.** For a finite family index type `r`, arbitrary index types `n,m,s`, a
family `K : r → Matrix m n ℂ`, and a coefficient matrix `U : Matrix s r ℂ`, the mixed family is `Lⱼ
= ∑ i, U(j,i) Kᵢ`. Coefficients are not conjugated; its matrices have output index `m` and input
index `n`. -/
noncomputable def mixKraus (U : Matrix s r ℂ) (K : r → Matrix m n ℂ) :
    s → Matrix m n ℂ :=
  fun j => ∑ i : r, U j i • K i

omit [Fintype m] [Fintype n] [Fintype s]
    [DecidableEq m] [DecidableEq n] [DecidableEq r] [DecidableEq s] in
@[simp]
theorem mixKraus_apply (U : Matrix s r ℂ) (K : r → Matrix m n ℂ) (j : s) :
    mixKraus U K j = ∑ i : r, U j i • K i :=
  rfl

/-- The matrix whose row `i` is the vectorization of `K i`. -/
private def vecRowMat (K : r → Matrix m n ℂ) : Matrix r (n × m) ℂ :=
  Matrix.of fun i => Matrix.vec (K i)

omit [Fintype m] [Fintype n] [Fintype s] [DecidableEq m] [DecidableEq n] [DecidableEq r]
    [DecidableEq s] in
private lemma vecRowMat_mixKraus (U : Matrix s r ℂ) (K : r → Matrix m n ℂ) :
    vecRowMat (mixKraus U K) = U * vecRowMat K := by
  ext j x
  simp [vecRowMat, Matrix.mul_apply, Matrix.sum_apply]

omit [DecidableEq r] in
private lemma choiMatrix_kraus_eq_vecRowMat (K : r → Matrix m n ℂ) :
    choiMatrix (kraus K) = ((vecRowMat K)ᴴ * vecRowMat K)ᵀ := by
  ext x y
  simp [vecRowMat, choiMatrix_kraus, Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.sum_apply,
    mul_comm]

omit [DecidableEq r] [DecidableEq s] in
/-- For finite index types `m`, `n`, `r` and `s`, with decidable equality on `m` and `n`, the Kraus
families `K : r → Matrix m n ℂ` and `L : s → Matrix m n ℂ` define the same completely positive map
exactly when `Wᴴ * W` is the same matrix for `W = vecRowMat K` and `W = vecRowMat L`. -/
private lemma kraus_eq_kraus_iff {K : r → Matrix m n ℂ} {L : s → Matrix m n ℂ} :
    kraus K = kraus L ↔ (vecRowMat K)ᴴ * vecRowMat K = (vecRowMat L)ᴴ * vecRowMat L := by
  rw [← Matrix.transpose_inj, ← choiMatrix_kraus_eq_vecRowMat, ← choiMatrix_kraus_eq_vecRowMat]
  exact ⟨congrArg _, fun h => LinearMap.ofClass_injective (LinearMap.choiMatrix_injective h)⟩

/-- Let `r`, `s` and `h` be finite index types, with decidable equality on `r`, and let
`A : Matrix r h ℂ` and `B : Matrix s h ℂ` have equal Gram matrices, `Aᴴ * A = Bᴴ * B`. If the rows
of `A` are complex-linearly independent, then `B = U * A` for some `U : Matrix s r ℂ` with
`Uᴴ * U = 1`. The proof takes `U = B * P` for a right inverse `P` of `A`. -/
private theorem exists_isometry_of_gram_eq {h r s : Type*} [Finite h] [Fintype r] [Fintype s]
    [DecidableEq r] {A : Matrix r h ℂ} {B : Matrix s h ℂ}
    (hA : LinearIndependent ℂ A.row) (hAB : Aᴴ * A = Bᴴ * B) :
    ∃ U : Matrix s r ℂ, Matrix.IsIsometry U ∧ B = U * A := by
  classical
  cases nonempty_fintype h
  -- `A * Aᴴ` is positive definite, hence invertible, so `A` has a right inverse `P`.
  obtain ⟨Q, hQ⟩ := (Matrix.PosDef.mul_conjTranspose_self A
    (Matrix.vecMul_injective_iff.2 hA)).isUnit.exists_right_inv
  obtain ⟨P, hP⟩ : ∃ P : Matrix h r ℂ, A * P = 1 := ⟨Aᴴ * Q, by rw [← Matrix.mul_assoc, hQ]⟩
  refine ⟨B * P, ?_, ?_⟩
  · calc
      (B * P)ᴴ * (B * P) = Pᴴ * (Bᴴ * B) * P := by
        simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = (A * P)ᴴ * (A * P) := by
        simp only [← hAB, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [hP, Matrix.conjTranspose_one, Matrix.one_mul]
  · -- `Bᴴ * B * (1 - P * A) = Aᴴ * (A - A * P * A) = 0`, which forces `B * (1 - P * A) = 0`.
    have hB : B * (1 - P * A) = 0 := by
      rw [← Matrix.conjTranspose_mul_self_mul_eq_zero, ← hAB, Matrix.mul_assoc, Matrix.mul_sub,
        Matrix.mul_one, ← Matrix.mul_assoc A, hP, Matrix.one_mul, sub_self, Matrix.mul_zero]
    rwa [Matrix.mul_sub, Matrix.mul_one, sub_eq_zero, ← Matrix.mul_assoc] at hB

omit [DecidableEq s] in
/-- **Isometric Kraus mixing preserves the CP map.** Let `n,m,r,s` be finite index types with decidable
equality, let `K : r → Matrix m n ℂ`, and let `U : Matrix s r ℂ`. If `Uᴴ U = 1`, then `kraus
(mixKraus U K) = kraus K`. Empty matrix and family index types are allowed. -/
theorem kraus_mixKraus_of_isometry (U : Matrix s r ℂ) (K : r → Matrix m n ℂ)
    (hU : Matrix.IsIsometry U) :
    kraus (mixKraus U K) = kraus K := by
  rw [kraus_eq_kraus_iff, vecRowMat_mixKraus, Matrix.conjTranspose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc Uᴴ, hU, Matrix.one_mul]

-- Minimal-to-arbitrary Kraus equivalence

omit [DecidableEq s] in
/-- **Isometric comparison with an independent Kraus family.** For finite decidable index types
`n,m,r,s`, let `K : r → Matrix m n ℂ` and `L : s → Matrix m n ℂ`. If the matrices `vec(Kᵢ)` are
complex-linearly independent and `kraus K = kraus L`, there is a complex matrix `U : Matrix s r ℂ`
with `Uᴴ U = 1` and `Lⱼ = ∑ i, U(j,i) Kᵢ`. No nonempty index assumption is required. -/
theorem exists_isometry_of_kraus_eq {K : r → Matrix m n ℂ} {L : s → Matrix m n ℂ}
    (hK : LinearIndependent ℂ (fun i => Matrix.vec (K i)))
    (hEq : kraus K = kraus L) :
    ∃ U : Matrix s r ℂ, Matrix.IsIsometry U ∧ L = mixKraus U K := by
  obtain ⟨U, hU, h⟩ := exists_isometry_of_gram_eq (A := vecRowMat K) hK
    (kraus_eq_kraus_iff.1 hEq)
  rw [← vecRowMat_mixKraus] at h
  exact ⟨U, hU, funext fun j => Matrix.vec_inj.1 (congrFun h j)⟩

omit [DecidableEq s] in
/-- **Characterization of isometric Kraus mixing.** Let `n,m,r,s` be finite index types with decidable
equality, let `K : r → Matrix m n ℂ`, and let `U : Matrix s r ℂ`. If `vec(Kᵢ)` are complex-linearly
independent, `kraus (mixKraus U K) = kraus K` exactly when `Uᴴ U = 1`. The convention is `Lⱼ = ∑ i,
U(j,i) Kᵢ`, without conjugation on coefficients, and empty family indices are included. -/
theorem kraus_mixKraus_eq_iff_isometry {K : r → Matrix m n ℂ}
    (hK : LinearIndependent ℂ (fun i => Matrix.vec (K i)))
    (U : Matrix s r ℂ) :
    kraus (mixKraus U K) = kraus K ↔ Matrix.IsIsometry U := by
  refine ⟨fun hEq => ?_, kraus_mixKraus_of_isometry U K⟩
  obtain ⟨V, hV, hUV⟩ := exists_isometry_of_kraus_eq hK hEq.symm
  suffices U = V from this ▸ hV
  ext j i
  refine hK.eq_coords_of_eq ?_ i
  simpa [Matrix.vec_sum, Matrix.vec_smul] using congrArg Matrix.vec (congrFun hUV j)

/-- **Unitary equivalence of independent Kraus families.** For finite decidable index types `n,m,r,s`,
suppose `K : r → Matrix m n ℂ` and `L : s → Matrix m n ℂ` have complex-linearly independent
vectorizations and define the same CP map. Then there is `U : Matrix s r ℂ` with `Uᴴ U = 1` and `U
Uᴴ = 1` such that `Lⱼ = ∑ i, U(j,i) Kᵢ`. The two family sizes are consequently equal; zero rank and
empty index types are allowed.

Source: John Watrous, *The Theory of Quantum Information*, Corollary 2.23, with coefficient
convention (2.99) and Theorem 2.12. -/
theorem exists_unitaryBetween_of_kraus_eq {K : r → Matrix m n ℂ} {L : s → Matrix m n ℂ}
    (hK : LinearIndependent ℂ (fun i => Matrix.vec (K i)))
    (hL : LinearIndependent ℂ (fun i => Matrix.vec (L i)))
    (hEq : kraus K = kraus L) :
    ∃ U : Matrix s r ℂ, Matrix.IsUnitaryBetween U ∧ L = mixKraus U K := by
  have hCard : Fintype.card r = Fintype.card s := by
    rw [← (linearIndependent_vec_iff_choiRank_kraus_eq_card K).mp hK, hEq,
      (linearIndependent_vec_iff_choiRank_kraus_eq_card L).mp hL]
  obtain ⟨U, hU, hmix⟩ := exists_isometry_of_kraus_eq hK hEq
  exact ⟨U, ⟨hU, (Matrix.mul_eq_one_comm_of_card_eq _ _ _ hCard).1 hU⟩, hmix⟩

/-! ### Same-index arbitrary Kraus equivalence -/

omit [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    [Fintype s] [DecidableEq s] [Fintype r] [DecidableEq r] in
private lemma mixKraus_comp {r₁ r₂ r₃ : Type*} [Fintype r₁] [Fintype r₂]
    (U : Matrix r₃ r₁ ℂ) (V : Matrix r₁ r₂ ℂ) (M : r₂ → Matrix m n ℂ) :
    mixKraus (U * V) M = mixKraus U (mixKraus V M) := by
  funext j
  simp only [mixKraus_apply, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, smul_smul]
  exact Finset.sum_comm

/-- **Unitary equivalence of same-size Kraus families.** For finite decidable matrix index types `n,m`
and family index type `r`, two families `K,L : r → Matrix m n ℂ` defining the same completely
positive map are related by a unitary complex matrix `U` indexed by `r`: `Lⱼ = ∑ i, U(j,i) Kᵢ`. The
families need not be linearly independent; the empty family and zero map are included.

Source: John Watrous, *The Theory of Quantum Information*, Corollary 2.23, with the coefficient
convention of (2.99). -/
theorem exists_unitaryGroup_of_kraus_eq {K L : r → Matrix m n ℂ}
    (hEq : kraus K = kraus L) :
    ∃ U : Matrix r r ℂ, U ∈ Matrix.unitaryGroup r ℂ ∧ L = mixKraus U K := by
  obtain ⟨M, hM, hM_li⟩ := exists_kraus_choiRank_linearIndependent (kraus K)
  obtain ⟨V, hV, hK⟩ := exists_isometry_of_kraus_eq hM_li hM.symm
  obtain ⟨W, hW, hL⟩ := exists_isometry_of_kraus_eq hM_li (hM.symm.trans hEq)
  obtain ⟨U, hU, rfl⟩ := Matrix.exists_unitary_mul_eq_of_isometry V W hV hW
  exact ⟨U, hU, by rw [hL, mixKraus_comp, ← hK]⟩

/-- **Unitary equivalence after zero-padding Kraus families.** For finite decidable index types
`n,m,r,s`, suppose `K : r → Matrix m n ℂ` and `L : s → Matrix m n ℂ` define the same completely
positive map. Place `K` on the `r` summand of `r ⊕ s` and zero on `s`, and place `L` on `s` and zero
on `r`. A unitary complex matrix on `r ⊕ s` transforms the first padded family into the second by
`L'ⱼ = ∑ i, U(j,i) K'ᵢ`, without conjugation on coefficients. Empty family and matrix index types
are allowed.

Source: John Watrous, *The Theory of Quantum Information*, Theorem 2.12 and Corollary 2.23. -/
theorem exists_unitaryGroup_of_kraus_eq_padded {r s : Type*} [Fintype r] [Fintype s]
    [DecidableEq r] [DecidableEq s] {K : r → Matrix m n ℂ} {L : s → Matrix m n ℂ}
    (hEq : kraus K = kraus L) :
    ∃ U : Matrix (r ⊕ s) (r ⊕ s) ℂ, U ∈ Matrix.unitaryGroup (r ⊕ s) ℂ ∧
      (Sum.elim (fun _ : r => (0 : Matrix m n ℂ)) L) =
        mixKraus U (Sum.elim K (fun _ : s => (0 : Matrix m n ℂ))) := by
  refine exists_unitaryGroup_of_kraus_eq (DFunLike.ext _ _ fun X => ?_)
  simpa [kraus_apply, Fintype.sum_sum_type] using DFunLike.congr_fun hEq X

end CompletelyPositiveMap
