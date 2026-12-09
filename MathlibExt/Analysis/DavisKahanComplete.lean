/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.Matrix.Hermitian
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.LinearAlgebra.UnitaryGroup
public import MathlibExt.Analysis.InnerProductSpace.HoffmanWielandt
public import MathlibExt.Analysis.InnerProductSpace.WeylPerturbation
public import MathlibExt.Analysis.Matrix.NormalSpectralTheorem
public import MathlibExt.LinearAlgebra.Matrix.RealSVD
import Mathlib.Data.List.Sort
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic

namespace WantedExt.Analysis.DavisKahanWanted

open Matrix
open scoped Matrix.Norms.Frobenius

section Helpers

private theorem ofLp_toEuclideanLin {𝕜 : Type*} [RCLike 𝕜] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) 𝕜) (x : EuclideanSpace 𝕜 (Fin n)) (i : Fin m) :
    (Matrix.toEuclideanLin A x).ofLp i = (A *ᵥ x.ofLp) i := rfl

/-! ### Frobenius norm and orthogonal invariance -/

private theorem frobNorm_sq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    ‖A‖ ^ 2 = ∑ i : Fin m, ∑ j : Fin n, (A i j) ^ 2 := by
  rw [Matrix.frobenius_norm_def]
  have hnonneg : 0 ≤ ∑ i : Fin m, ∑ j : Fin n, ‖A i j‖ ^ (2 : ℝ) :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      Real.rpow_nonneg (norm_nonneg _) _
  rw [← Real.sqrt_eq_rpow, Real.sq_sqrt hnonneg]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]

private theorem frobNorm_eq_sqrt {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    ‖A‖ = √(∑ i : Fin m, ∑ j : Fin n, (A i j) ^ 2) := by
  rw [← frobNorm_sq, Real.sqrt_sq (norm_nonneg A)]

private theorem frobNorm_sq_eq_trace {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    ‖A‖ ^ 2 = Matrix.trace (Aᵀ * A) := by
  rw [frobNorm_sq, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => sq _

private theorem frobNorm_transpose {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    ‖Aᵀ‖ = ‖A‖ := by
  rw [frobNorm_eq_sqrt, frobNorm_eq_sqrt]
  congr 1
  rw [Finset.sum_comm]
  rfl

private theorem frobNorm_mul_left_orth {p m n : ℕ}
    (U : Matrix (Fin p) (Fin m) ℝ) (hU : Uᵀ * U = 1) (A : Matrix (Fin m) (Fin n) ℝ) :
    ‖U * A‖ = ‖A‖ := by
  have hsq : ‖U * A‖ ^ 2 = ‖A‖ ^ 2 := by
    rw [frobNorm_sq_eq_trace, frobNorm_sq_eq_trace, Matrix.transpose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc Uᵀ U A, hU, Matrix.one_mul]
  nlinarith [norm_nonneg (U * A), norm_nonneg A]

private theorem frobNorm_mul_right_orth {m n p : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (W : Matrix (Fin n) (Fin p) ℝ) (hW : W * Wᵀ = 1) :
    ‖A * W‖ = ‖A‖ := by
  rw [← frobNorm_transpose (A * W), Matrix.transpose_mul,
    frobNorm_mul_left_orth Wᵀ (by simpa [Matrix.transpose_transpose] using hW) Aᵀ,
    frobNorm_transpose]

private theorem frobNorm_diagonal {d : ℕ} (v : Fin d → ℝ) :
    ‖Matrix.diagonal v‖ ^ 2 = ∑ j : Fin d, (v j) ^ 2 := by
  rw [frobNorm_sq]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [Matrix.diagonal_apply_ne v (Ne.symm hji)]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private theorem vec_norm_sq_eq_sum {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    ‖x‖ ^ 2 = ∑ i : Fin n, (x.ofLp i) ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Real.norm_eq_abs, sq_abs]

private theorem col_norm_eq_one_of_orth {p d : ℕ} (V : Matrix (Fin p) (Fin d) ℝ)
    (hV : Vᵀ * V = 1) (j : Fin d) :
    ‖(WithLp.toLp 2 (fun i => V i j) : EuclideanSpace ℝ (Fin p))‖ = 1 := by
  have hsq : ‖(WithLp.toLp 2 (fun i => V i j) : EuclideanSpace ℝ (Fin p))‖ ^ 2 = 1 := by
    rw [vec_norm_sq_eq_sum]
    have hjj := congrFun (congrFun hV j) j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] at hjj
    simpa only [sq] using hjj
  nlinarith [norm_nonneg (WithLp.toLp 2 (fun i => V i j) : EuclideanSpace ℝ (Fin p))]

private theorem frobNorm_mul_orth_le_sqrt_mul_opNorm {p d : ℕ}
    (E : Matrix (Fin p) (Fin p) ℝ) (V : Matrix (Fin p) (Fin d) ℝ) (hV : Vᵀ * V = 1) :
    ‖E * V‖ ≤ √(d : ℝ) * ‖(Matrix.toEuclideanLin E).toContinuousLinearMap‖ := by
  set L := (Matrix.toEuclideanLin E).toContinuousLinearMap
  have hsq : ‖E * V‖ ^ 2 ≤ (d : ℝ) * ‖L‖ ^ 2 := by
    rw [frobNorm_sq, Finset.sum_comm]
    have hcol : ∀ j : Fin d, ∑ i : Fin p, ((E * V) i j) ^ 2 ≤ ‖L‖ ^ 2 := by
      intro j
      let vj : EuclideanSpace ℝ (Fin p) := WithLp.toLp 2 (fun i => V i j)
      have hvj : ‖vj‖ = 1 := col_norm_eq_one_of_orth V hV j
      have hLvj : ∑ i : Fin p, ((E * V) i j) ^ 2 = ‖L vj‖ ^ 2 := by
        rw [vec_norm_sq_eq_sum]
        refine Finset.sum_congr rfl fun i _ => congrArg (· ^ 2) rfl
      rw [hLvj]
      have hle : ‖L vj‖ ≤ ‖L‖ * ‖vj‖ := L.le_opNorm vj
      rw [hvj, mul_one] at hle
      nlinarith [norm_nonneg (L vj), norm_nonneg L]
    calc
      ∑ j : Fin d, ∑ i : Fin p, ((E * V) i j) ^ 2
          ≤ ∑ _j : Fin d, ‖L‖ ^ 2 := Finset.sum_le_sum fun j _ => hcol j
      _ = (d : ℝ) * ‖L‖ ^ 2 := by simp
  have hrhs_nonneg : 0 ≤ √(d : ℝ) * ‖L‖ := mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  have hsq' : ‖E * V‖ ^ 2 ≤ (√(d : ℝ) * ‖L‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
    exact hsq
  nlinarith [norm_nonneg (E * V), hrhs_nonneg]

private theorem bessel_orth_le {p d : ℕ} (V : Matrix (Fin p) (Fin d) ℝ)
    (hV : Vᵀ * V = 1) (x : Fin p → ℝ) :
    ∑ j : Fin d, ((Vᵀ *ᵥ x) j) ^ 2 ≤ ∑ i : Fin p, (x i) ^ 2 := by
  let proj : Fin p → ℝ := V *ᵥ (Vᵀ *ᵥ x)
  have hdiff : ∑ i : Fin p, (x i - proj i) ^ 2 =
      (∑ i : Fin p, (x i) ^ 2) - ∑ j : Fin d, ((Vᵀ *ᵥ x) j) ^ 2 := by
    have hxp : x ⬝ᵥ proj = (Vᵀ *ᵥ x) ⬝ᵥ (Vᵀ *ᵥ x) := by
      simp only [proj]
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    have hpp : proj ⬝ᵥ proj = (Vᵀ *ᵥ x) ⬝ᵥ (Vᵀ *ᵥ x) := by
      simp only [proj]
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
        hV, Matrix.one_mulVec]
    have hexp : ∑ i : Fin p, (x i - proj i) ^ 2 =
        x ⬝ᵥ x - 2 * (x ⬝ᵥ proj) + proj ⬝ᵥ proj := by
      simp only [dotProduct]
      have : ∀ i : Fin p, (x i - proj i) ^ 2 = x i * x i - 2 * (x i * proj i) + proj i * proj i :=
        fun i => by ring
      simp_rw [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hexp, hxp, hpp]
    simp only [dotProduct, sq]
    ring
  have hnn : 0 ≤ ∑ i : Fin p, (x i - proj i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  linarith

private theorem frobNorm_mul_orth_le_frobNorm {p d : ℕ}
    (E : Matrix (Fin p) (Fin p) ℝ) (V : Matrix (Fin p) (Fin d) ℝ) (hV : Vᵀ * V = 1) :
    ‖E * V‖ ≤ ‖E‖ := by
  have hsq : ‖E * V‖ ^ 2 ≤ ‖E‖ ^ 2 := by
    rw [frobNorm_sq, frobNorm_sq]
    refine Finset.sum_le_sum fun i _ => ?_
    have hrow : ∀ j : Fin d, (E * V) i j = (Vᵀ *ᵥ (E i)) j := fun j => by
      simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
      refine Finset.sum_congr rfl fun k _ => mul_comm _ _
    simp_rw [hrow]
    exact bessel_orth_le V hV (E i)
  nlinarith [norm_nonneg (E * V), norm_nonneg E]

/-! ### Uniqueness of sorted eigenvalues from orthogonal/unitary diagonalization -/

private theorem antitone_eq_of_multiset_eq {n : ℕ} {f g : Fin n → ℝ}
    (hf : Antitone f) (hg : Antitone g)
    (hperm : (Finset.univ.val.map f) = (Finset.univ.val.map g)) : f = g := by
  have hlist_perm : (List.ofFn f).Perm (List.ofFn g) := by
    rw [← Multiset.coe_eq_coe]
    have hof : ∀ h : Fin n → ℝ, ((List.ofFn h : List ℝ) : Multiset ℝ) = Finset.univ.val.map h := by
      intro h
      rw [List.ofFn_eq_map, ← Multiset.map_coe]
      rfl
    rw [hof f, hof g]
    exact hperm
  have hsorted_f : (List.ofFn f).Pairwise (· ≥ ·) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [List.getElem_ofFn]
    exact hf (le_of_lt hij)
  have hsorted_g : (List.ofFn g).Pairwise (· ≥ ·) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [List.getElem_ofFn]
    exact hg (le_of_lt hij)
  have hlist_eq : List.ofFn f = List.ofFn g :=
    hlist_perm.eq_of_pairwise (fun a b _ _ hab hba => le_antisymm hba hab) hsorted_f hsorted_g
  exact List.ofFn_injective hlist_eq

private theorem charpoly_eq_prod_of_eigenvectorBasis {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) 𝕜) (hA : A.IsHermitian) :
    A.charpoly =
      ∏ j : Fin n, (Polynomial.X -
        Polynomial.C ((Matrix.isSymmetric_toEuclideanLin_iff.mpr hA).eigenvalues
          finrank_euclideanSpace_fin j : 𝕜)) := by
  let hA_sym := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
  let b := hA_sym.eigenvectorBasis finrank_euclideanSpace_fin
  let ev := hA_sym.eigenvalues finrank_euclideanSpace_fin
  let Q : Matrix (Fin n) (Fin n) 𝕜 := Matrix.of fun i j => (b j).ofLp i
  have hQ_unit : Qᴴ * Q = 1 := by
    ext j₁ j₂
    have h := b.orthonormal
    rw [orthonormal_iff_ite] at h
    have h12 := h j₁ j₂
    rw [EuclideanSpace.inner_eq_star_dotProduct] at h12
    simp only [Q, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply]
    simp only [dotProduct] at h12
    rw [← h12]
    refine Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hAQ : A * Q = Q * Matrix.diagonal (fun j => (ev j : 𝕜)) := by
    ext i j
    have heig := hA_sym.apply_eigenvectorBasis finrank_euclideanSpace_fin j
    have hi := congrArg (fun v : EuclideanSpace 𝕜 (Fin n) => v.ofLp i) heig
    rw [ofLp_toEuclideanLin] at hi
    simp only [Matrix.mulVec, dotProduct, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul] at hi
    rw [Matrix.mul_diagonal]
    simp only [Matrix.mul_apply, Q, Matrix.of_apply]
    rw [mul_comm, ← hi]
  have hQ_inv : Q * Qᴴ = 1 := mul_eq_one_comm.mp hQ_unit
  have hsim : Qᴴ * A * Q = Matrix.diagonal (fun j => (ev j : 𝕜)) := by
    rw [Matrix.mul_assoc, hAQ, ← Matrix.mul_assoc, hQ_unit, Matrix.one_mul]
  have hchar : A.charpoly = (Matrix.diagonal (fun j => (ev j : 𝕜))).charpoly := by
    rw [← hsim, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hQ_inv, Matrix.one_mul]
  rw [hchar, Matrix.charpoly_diagonal]

private theorem eigenvalues_eq_of_unitary_diag {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) 𝕜) (hA : A.IsHermitian)
    (Q : Matrix (Fin n) (Fin n) 𝕜) (hQ : Qᴴ * Q = 1)
    (d : Fin n → ℝ) (hd : Antitone d)
    (hAQ : A * Q = Q * Matrix.diagonal (fun j => (d j : 𝕜))) :
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA).eigenvalues finrank_euclideanSpace_fin = d := by
  let hA_sym := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
  let ev := hA_sym.eigenvalues finrank_euclideanSpace_fin
  have hQ_inv : Q * Qᴴ = 1 := mul_eq_one_comm.mp hQ
  have hsim : Qᴴ * A * Q = Matrix.diagonal (fun j => (d j : 𝕜)) := by
    rw [Matrix.mul_assoc, hAQ, ← Matrix.mul_assoc, hQ, Matrix.one_mul]
  have hchar_d : A.charpoly = ∏ j : Fin n, (Polynomial.X - Polynomial.C (d j : 𝕜)) := by
    have h1 : A.charpoly = (Matrix.diagonal (fun j => (d j : 𝕜))).charpoly := by
      rw [← hsim, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hQ_inv, Matrix.one_mul]
    rw [h1, Matrix.charpoly_diagonal]
  have hchar_ev := charpoly_eq_prod_of_eigenvectorBasis A hA
  have hprod_eq :
      (∏ j : Fin n, (Polynomial.X - Polynomial.C (ev j : 𝕜))) =
        ∏ j : Fin n, (Polynomial.X - Polynomial.C (d j : 𝕜)) :=
    hchar_ev.symm.trans hchar_d
  have hroots :
      Finset.univ.val.map (fun j : Fin n => (ev j : 𝕜)) =
        Finset.univ.val.map (fun j : Fin n => (d j : 𝕜)) := by
    have h1 := congrArg Polynomial.roots hprod_eq
    rw [Polynomial.roots_prod _ _
        (Finset.prod_ne_zero_iff.mpr fun j _ => Polynomial.X_sub_C_ne_zero _),
      Polynomial.roots_prod _ _
        (Finset.prod_ne_zero_iff.mpr fun j _ => Polynomial.X_sub_C_ne_zero _)] at h1
    simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton] at h1
    exact h1
  have hmult : Finset.univ.val.map ev = Finset.univ.val.map d := by
    have hre := congrArg (Multiset.map (RCLike.re (K := 𝕜))) hroots
    simpa only [Multiset.map_map, Function.comp_def, RCLike.ofReal_re] using hre
  exact antitone_eq_of_multiset_eq (hA_sym.eigenvalues_antitone _) hd hmult

/-! ### Real Weyl and Real Hoffman–Wielandt via complexification -/

private theorem isHermitian_map_ofReal {p : ℕ} {S : Matrix (Fin p) (Fin p) ℝ}
    (hS : S.IsHermitian) : (S.map Complex.ofReal).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, Matrix.map_apply, Complex.star_def, Complex.conj_ofReal]
  exact congrArg Complex.ofReal (congrFun (congrFun hS i) j)

private theorem eigenvalues_map_ofReal {p : ℕ} (S : Matrix (Fin p) (Fin p) ℝ)
    (hS : S.IsHermitian) :
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr (isHermitian_map_ofReal hS)).eigenvalues
      finrank_euclideanSpace_fin =
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr hS).eigenvalues finrank_euclideanSpace_fin := by
  let hS_sym := Matrix.isSymmetric_toEuclideanLin_iff.mpr hS
  let b := hS_sym.eigenvectorBasis finrank_euclideanSpace_fin
  let ev := hS_sym.eigenvalues finrank_euclideanSpace_fin
  let Q : Matrix (Fin p) (Fin p) ℝ := Matrix.of fun i j => (b j).ofLp i
  have hQ_orth : Qᵀ * Q = 1 := by
    ext j₁ j₂
    have h := b.orthonormal
    rw [orthonormal_iff_ite] at h
    have h12 := h j₁ j₂
    rw [EuclideanSpace.inner_eq_star_dotProduct] at h12
    simpa only [Q, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, dotProduct,
      star_trivial, Matrix.one_apply, mul_comm] using h12
  have hSQ : S * Q = Q * Matrix.diagonal ev := by
    ext i j
    have heig := hS_sym.apply_eigenvectorBasis finrank_euclideanSpace_fin j
    have hi := congrArg (fun v : EuclideanSpace ℝ (Fin p) => v.ofLp i) heig
    rw [ofLp_toEuclideanLin] at hi
    simp only [Matrix.mulVec, dotProduct, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
      RCLike.ofReal_real_eq_id, id_eq] at hi
    rw [Matrix.mul_diagonal]
    simp only [Matrix.mul_apply, Q, Matrix.of_apply]
    rw [mul_comm, ← hi]
  let Qℂ : Matrix (Fin p) (Fin p) ℂ := Q.map Complex.ofReal
  have hQℂ : Qℂᴴ * Qℂ = 1 := by
    ext i j
    have h := congrFun (congrFun hQ_orth i) j
    simp only [Qℂ, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.map_apply,
      Complex.star_def, Complex.conj_ofReal, Matrix.one_apply]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at h
    have := congrArg Complex.ofReal h
    simpa only [Complex.ofReal_sum, Complex.ofReal_mul, apply_ite Complex.ofReal,
      Complex.ofReal_one, Complex.ofReal_zero] using this
  have hSQℂ : S.map Complex.ofReal * Qℂ = Qℂ * Matrix.diagonal (fun j => (ev j : ℂ)) := by
    ext i j
    have h := congrFun (congrFun hSQ i) j
    rw [Matrix.mul_diagonal] at h ⊢
    simp only [Qℂ, Matrix.mul_apply, Matrix.map_apply]
    simp only [Matrix.mul_apply] at h
    have := congrArg Complex.ofReal h
    simpa only [Complex.ofReal_sum, Complex.ofReal_mul] using this
  exact eigenvalues_eq_of_unitary_diag (S.map Complex.ofReal) (isHermitian_map_ofReal hS)
    Qℂ hQℂ ev (hS_sym.eigenvalues_antitone _) hSQℂ

private theorem opNorm_map_ofReal_le {p : ℕ} (E : Matrix (Fin p) (Fin p) ℝ) :
    ‖(Matrix.toEuclideanLin (E.map Complex.ofReal)).toContinuousLinearMap‖ ≤
      ‖(Matrix.toEuclideanLin E).toContinuousLinearMap‖ := by
  set Lℝ := (Matrix.toEuclideanLin E).toContinuousLinearMap
  set Lℂ := (Matrix.toEuclideanLin (E.map Complex.ofReal)).toContinuousLinearMap
  refine ContinuousLinearMap.opNorm_le_bound Lℂ (norm_nonneg Lℝ) fun z => ?_
  let x : EuclideanSpace ℝ (Fin p) := WithLp.toLp 2 (fun i => (z.ofLp i).re)
  let y : EuclideanSpace ℝ (Fin p) := WithLp.toLp 2 (fun i => (z.ofLp i).im)
  have hz_sq : ‖z‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _),
      vec_norm_sq_eq_sum, vec_norm_sq_eq_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [x, y, sq]
  have hLz_sq : ‖Lℂ z‖ ^ 2 = ‖Lℝ x‖ ^ 2 + ‖Lℝ y‖ ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _),
      vec_norm_sq_eq_sum, vec_norm_sq_eq_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.sq_norm, Complex.normSq_apply]
    have hre : ((Lℂ z).ofLp i).re = (Lℝ x).ofLp i := by
      simp only [Lℂ, Lℝ, LinearMap.coe_toContinuousLinearMap', ofLp_toEuclideanLin,
        Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.re_sum, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, x]
    have him : ((Lℂ z).ofLp i).im = (Lℝ y).ofLp i := by
      simp only [Lℂ, Lℝ, LinearMap.coe_toContinuousLinearMap', ofLp_toEuclideanLin,
        Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.im_sum, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, y]
    rw [hre, him, sq, sq]
  have hx : ‖Lℝ x‖ ≤ ‖Lℝ‖ * ‖x‖ := Lℝ.le_opNorm x
  have hy : ‖Lℝ y‖ ≤ ‖Lℝ‖ * ‖y‖ := Lℝ.le_opNorm y
  have hsq : ‖Lℂ z‖ ^ 2 ≤ (‖Lℝ‖ * ‖z‖) ^ 2 := by
    rw [hLz_sq, mul_pow, hz_sq, mul_add]
    have hx2 : ‖Lℝ x‖ ^ 2 ≤ ‖Lℝ‖ ^ 2 * ‖x‖ ^ 2 := by
      nlinarith [norm_nonneg (Lℝ x), norm_nonneg Lℝ, norm_nonneg x]
    have hy2 : ‖Lℝ y‖ ^ 2 ≤ ‖Lℝ‖ ^ 2 * ‖y‖ ^ 2 := by
      nlinarith [norm_nonneg (Lℝ y), norm_nonneg Lℝ, norm_nonneg y]
    linarith
  nlinarith [norm_nonneg (Lℂ z), mul_nonneg (norm_nonneg Lℝ) (norm_nonneg z)]

private theorem real_weyl_le {p : ℕ} (S Shat : Matrix (Fin p) (Fin p) ℝ)
    (hS : S.IsHermitian) (hShat : Shat.IsHermitian) (i : Fin p) :
    |(Matrix.isSymmetric_toEuclideanLin_iff.mpr hShat).eigenvalues finrank_euclideanSpace_fin i -
      (Matrix.isSymmetric_toEuclideanLin_iff.mpr hS).eigenvalues finrank_euclideanSpace_fin i| ≤
      ‖(Matrix.toEuclideanLin (Shat - S)).toContinuousLinearMap‖ := by
  have h1 :=
    MathlibExt.Analysis.InnerProductSpace.WeylPerturbationWanted.weyl_eigenvalue_perturbation_le
      (Shat.map Complex.ofReal) (S.map Complex.ofReal)
      (isHermitian_map_ofReal hShat) (isHermitian_map_ofReal hS) i
  dsimp only at h1
  rw [eigenvalues_map_ofReal Shat hShat, eigenvalues_map_ofReal S hS] at h1
  have hsub : Shat.map Complex.ofReal - S.map Complex.ofReal = (Shat - S).map Complex.ofReal := by
    ext a b; simp
  rw [hsub] at h1
  exact h1.trans (opNorm_map_ofReal_le (Shat - S))

private theorem real_hoffman_wielandt_le {p : ℕ} (S Shat : Matrix (Fin p) (Fin p) ℝ)
    (hS : S.IsHermitian) (hShat : Shat.IsHermitian) :
    ∑ i : Fin p,
      ((Matrix.isSymmetric_toEuclideanLin_iff.mpr hShat).eigenvalues
          finrank_euclideanSpace_fin i -
        (Matrix.isSymmetric_toEuclideanLin_iff.mpr hS).eigenvalues
          finrank_euclideanSpace_fin i) ^ 2 ≤
      ‖Shat - S‖ ^ 2 := by
  have h1 :=
    MathlibExt.Analysis.InnerProductSpace.HoffmanWielandtWanted.hoffman_wielandt_hermitian
      (Shat.map Complex.ofReal) (S.map Complex.ofReal)
      (isHermitian_map_ofReal hShat) (isHermitian_map_ofReal hS)
  dsimp only at h1
  rw [eigenvalues_map_ofReal Shat hShat, eigenvalues_map_ofReal S hS] at h1
  rw [frobNorm_sq]
  refine h1.trans_eq ?_
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [Matrix.map_apply, Matrix.sub_apply, ← Complex.ofReal_sub, Complex.normSq_ofReal, sq]

/-! ### Singular values of `Vhatᵀ * V` and `sin Θ` identities -/

private theorem svd_square_exact {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) :
    ∃ (U W : Matrix (Fin d) (Fin d) ℝ),
      U ∈ Matrix.orthogonalGroup (Fin d) ℝ ∧ W ∈ Matrix.orthogonalGroup (Fin d) ℝ ∧
      M = U * Matrix.diagonal (fun j : Fin d => (Matrix.toEuclideanLin M).singularValues j.val) *
        Wᵀ := by
  obtain ⟨U, W, σ, hσ_nn, hσ_anti, _, hMW⟩ :=
    Matrix.exists_orthogonalGroup_rectangularDiagonal_antitone d d M
  have hdiag_eq : Matrix.of (fun (i j : Fin d) => if i.val = j.val then σ j else 0) =
      Matrix.diagonal σ := by
    ext i j
    simp only [Matrix.of_apply, Matrix.diagonal]
    by_cases h : i = j
    · subst h; simp
    · have hv : i.val ≠ j.val := fun hv => h (Fin.ext hv)
      simp [h, hv]
  rw [hdiag_eq] at hMW
  have hU_orth : (U : Matrix (Fin d) (Fin d) ℝ)ᵀ * (U : Matrix (Fin d) (Fin d) ℝ) = 1 :=
    (Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ).mp U.2
  have hW_orth : (W : Matrix (Fin d) (Fin d) ℝ)ᵀ * (W : Matrix (Fin d) (Fin d) ℝ) = 1 :=
    (Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ).mp W.2
  have hMtM : Mᵀ * M = (W : Matrix (Fin d) (Fin d) ℝ) * Matrix.diagonal (fun j => (σ j) ^ 2) *
      (W : Matrix (Fin d) (Fin d) ℝ)ᵀ := by
    rw [hMW]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose]
    calc
      (W : Matrix (Fin d) (Fin d) ℝ) * (Matrix.diagonal σ * (U : Matrix (Fin d) (Fin d) ℝ)ᵀ) *
          ((U : Matrix (Fin d) (Fin d) ℝ) * Matrix.diagonal σ * (W : Matrix (Fin d) (Fin d) ℝ)ᵀ)
          = (W : Matrix (Fin d) (Fin d) ℝ) * Matrix.diagonal σ *
              ((U : Matrix (Fin d) (Fin d) ℝ)ᵀ * (U : Matrix (Fin d) (Fin d) ℝ)) *
              Matrix.diagonal σ * (W : Matrix (Fin d) (Fin d) ℝ)ᵀ := by
            simp only [Matrix.mul_assoc]
      _ = (W : Matrix (Fin d) (Fin d) ℝ) * (Matrix.diagonal σ * Matrix.diagonal σ) *
              (W : Matrix (Fin d) (Fin d) ℝ)ᵀ := by
            rw [hU_orth, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = (W : Matrix (Fin d) (Fin d) ℝ) * Matrix.diagonal (fun j => (σ j) ^ 2) *
              (W : Matrix (Fin d) (Fin d) ℝ)ᵀ := by
            rw [Matrix.diagonal_mul_diagonal]
            have hsq : (fun i => σ i * σ i) = fun i => (σ i) ^ 2 := funext fun i => (sq (σ i)).symm
            rw [hsq]
  have hMtM_W : (Mᵀ * M) * (W : Matrix (Fin d) (Fin d) ℝ) =
      (W : Matrix (Fin d) (Fin d) ℝ) * Matrix.diagonal (fun j => (σ j) ^ 2) := by
    rw [hMtM, Matrix.mul_assoc, hW_orth, Matrix.mul_one]
  have hMtM_herm : (Mᵀ * M).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
      Matrix.transpose_transpose]
  have hσ2_anti : Antitone (fun j => (σ j) ^ 2) := fun i j hij =>
    sq_le_sq' (by linarith [hσ_nn i, hσ_nn j, hσ_anti hij]) (hσ_anti hij)
  have hev_eq := eigenvalues_eq_of_unitary_diag (Mᵀ * M) hMtM_herm
    (W : Matrix (Fin d) (Fin d) ℝ)
    (by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hW_orth)
    (fun j => (σ j) ^ 2) hσ2_anti hMtM_W
  have hσ_eq : σ = fun j : Fin d => (Matrix.toEuclideanLin M).singularValues j.val := by
    ext j
    have h1 := (Matrix.toEuclideanLin M).sq_singularValues_fin finrank_euclideanSpace_fin j
    have hadj : (Matrix.toEuclideanLin M).adjoint.comp (Matrix.toEuclideanLin M) =
        Matrix.toEuclideanLin (Mᵀ * M) := by
      rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
        Matrix.conjTranspose_eq_transpose_of_trivial]
      ext x i
      change (Mᵀ *ᵥ (M *ᵥ x.ofLp)) i = ((Mᵀ * M) *ᵥ x.ofLp) i
      rw [Matrix.mulVec_mulVec]
    have hev_match :
        (Matrix.toEuclideanLin M).isSymmetric_adjoint_comp_self.eigenvalues
          finrank_euclideanSpace_fin j =
        (Matrix.isSymmetric_toEuclideanLin_iff.mpr hMtM_herm).eigenvalues
          finrank_euclideanSpace_fin j := by
      congr 1
    rw [hev_match, hev_eq] at h1
    have hnn1 := (Matrix.toEuclideanLin M).singularValues_nonneg j.val
    have hnn2 := hσ_nn j
    nlinarith
  rw [← hσ_eq]
  exact ⟨U, W, U.2, W.2, hMW⟩

private theorem singularValues_VhatT_V_le_one {p d : ℕ}
    (V Vhat : Matrix (Fin p) (Fin d) ℝ) (hV : Vᵀ * V = 1) (hVhat : Vhatᵀ * Vhat = 1)
    (j : Fin d) :
    (Matrix.toEuclideanLin (Vhatᵀ * V)).singularValues j.val ≤ 1 := by
  obtain ⟨U, W, hU, hW, hM⟩ := svd_square_exact (Vhatᵀ * V)
  let σ : Fin d → ℝ := fun k => (Matrix.toEuclideanLin (Vhatᵀ * V)).singularValues k.val
  have hU_orth : Uᵀ * U = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ).mp hU
  have hW_orth : Wᵀ * W = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ).mp hW
  let wj : Fin d → ℝ := fun k => W k j
  have hMw : (Vhatᵀ * V) *ᵥ wj = σ j • (fun k => U k j) := by
    have h1 : (Vhatᵀ * V) * W = U * Matrix.diagonal σ := by
      rw [hM, Matrix.mul_assoc, hW_orth, Matrix.mul_one]
    ext k
    have hkj := congrFun (congrFun h1 k) j
    rw [Matrix.mul_diagonal] at hkj
    simpa only [Matrix.mul_apply, Matrix.mulVec, dotProduct, wj,
      Pi.smul_apply, smul_eq_mul, mul_comm] using hkj
  have hVw_sq : ∑ i : Fin p, ((V *ᵥ wj) i) ^ 2 = 1 := by
    have h1 : (V *ᵥ wj) ⬝ᵥ (V *ᵥ wj) = wj ⬝ᵥ ((Vᵀ * V) *ᵥ wj) := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, ← Matrix.mulVec_mulVec,
        dotProduct_comm]
    rw [hV, Matrix.one_mulVec] at h1
    have hw_sq : wj ⬝ᵥ wj = 1 := by
      have hjj := congrFun (congrFun hW_orth j) j
      simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq, dotProduct, wj]
        using hjj
    rw [hw_sq] at h1
    simpa only [dotProduct, sq] using h1
  have hVhat_le : ∀ x : Fin p → ℝ, ∑ k : Fin d, ((Vhatᵀ *ᵥ x) k) ^ 2 ≤ ∑ i : Fin p, (x i) ^ 2 := by
    intro x
    let proj : Fin p → ℝ := Vhat *ᵥ (Vhatᵀ *ᵥ x)
    have hdiff : ∑ i : Fin p, (x i - proj i) ^ 2 =
        (∑ i : Fin p, (x i) ^ 2) - ∑ k : Fin d, ((Vhatᵀ *ᵥ x) k) ^ 2 := by
      have hxp : x ⬝ᵥ proj = (Vhatᵀ *ᵥ x) ⬝ᵥ (Vhatᵀ *ᵥ x) := by
        simp only [proj]
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
      have hpp : proj ⬝ᵥ proj = (Vhatᵀ *ᵥ x) ⬝ᵥ (Vhatᵀ *ᵥ x) := by
        simp only [proj]
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
          hVhat, Matrix.one_mulVec]
      have hexp : ∑ i : Fin p, (x i - proj i) ^ 2 =
          x ⬝ᵥ x - 2 * (x ⬝ᵥ proj) + proj ⬝ᵥ proj := by
        simp only [dotProduct]
        have : ∀ i : Fin p, (x i - proj i) ^ 2 = x i * x i - 2 * (x i * proj i) + proj i * proj i :=
          fun i => by ring
        simp_rw [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [hexp, hxp, hpp]
      simp only [dotProduct, sq]
      ring
    have hnn : 0 ≤ ∑ i : Fin p, (x i - proj i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    linarith
  have hσ2_le : (σ j) ^ 2 ≤ 1 := by
    have hU_sq : ∑ k : Fin d, (U k j) ^ 2 = 1 := by
      have hjj := congrFun (congrFun hU_orth j) j
      simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq, sq] using hjj
    have hnorm : ∑ k : Fin d, (((Vhatᵀ * V) *ᵥ wj) k) ^ 2 = (σ j) ^ 2 := by
      rw [hMw]
      simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum, hU_sq, mul_one]
    have hle := hVhat_le (V *ᵥ wj)
    rw [Matrix.mulVec_mulVec] at hle
    linarith
  nlinarith [(Matrix.toEuclideanLin (Vhatᵀ * V)).singularValues_nonneg j.val]

private theorem sinTheta_frobNorm_sq {p d : ℕ}
    (V Vhat : Matrix (Fin p) (Fin d) ℝ) (hV : Vᵀ * V = 1) (hVhat : Vhatᵀ * Vhat = 1) :
    ‖Matrix.diagonal (fun j : Fin d => Real.sin (Real.arccos
      ((Matrix.toEuclideanLin (Vhatᵀ * V)).singularValues j.val)))‖ ^ 2 =
      (d : ℝ) - ‖Vhatᵀ * V‖ ^ 2 := by
  let σ : Fin d → ℝ := fun j => (Matrix.toEuclideanLin (Vhatᵀ * V)).singularValues j.val
  obtain ⟨U, W, hU, hW, hM⟩ := svd_square_exact (Vhatᵀ * V)
  have hU_orth : Uᵀ * U = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ).mp hU
  have hW_orth : Wᵀ * W = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ).mp hW
  have hM_norm : ‖Vhatᵀ * V‖ ^ 2 = ∑ j : Fin d, (σ j) ^ 2 := by
    have h1 : ‖Vhatᵀ * V‖ = ‖Matrix.diagonal σ‖ := by
      rw [hM, frobNorm_mul_right_orth _ Wᵀ (by simpa [Matrix.transpose_transpose] using hW_orth),
        frobNorm_mul_left_orth U hU_orth]
    rw [h1, frobNorm_diagonal]
  rw [frobNorm_diagonal, hM_norm]
  have hterm : ∀ j : Fin d, (Real.sin (Real.arccos (σ j))) ^ 2 = 1 - (σ j) ^ 2 := by
    intro j
    rw [Real.sin_arccos, Real.sq_sqrt]
    have h0 : 0 ≤ σ j := (Matrix.toEuclideanLin (Vhatᵀ * V)).singularValues_nonneg j.val
    have h1 : σ j ≤ 1 := singularValues_VhatT_V_le_one V Vhat hV hVhat j
    nlinarith
  change ∑ j : Fin d, (Real.sin (Real.arccos (σ j))) ^ 2 = (d : ℝ) - ∑ j : Fin d, (σ j) ^ 2
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one]

/-! ### Procrustes alignment from SVD -/

private theorem exists_procrustes_alignment {p d : ℕ}
    (V Vhat : Matrix (Fin p) (Fin d) ℝ) (hV : Vᵀ * V = 1) (hVhat : Vhatᵀ * Vhat = 1) :
    ∃ O : Matrix (Fin d) (Fin d) ℝ, O ∈ Matrix.orthogonalGroup (Fin d) ℝ ∧
      ‖Vhat * O - V‖ ≤ √2 * ‖Matrix.diagonal (fun j : Fin d => Real.sin (Real.arccos
        ((Matrix.toEuclideanLin (Vhatᵀ * V)).singularValues j.val)))‖ := by
  let σ : Fin d → ℝ := fun j => (Matrix.toEuclideanLin (Vhatᵀ * V)).singularValues j.val
  obtain ⟨U, W, hU, hW, hM⟩ := svd_square_exact (Vhatᵀ * V)
  let O : Matrix (Fin d) (Fin d) ℝ := U * Wᵀ
  have hU_orth : Uᵀ * U = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ).mp hU
  have hU_orth' : U * Uᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin d) ℝ).mp hU
  have hW_orth : Wᵀ * W = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ).mp hW
  have hW_orth' : W * Wᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin d) ℝ).mp hW
  have hO_mem : O ∈ Matrix.orthogonalGroup (Fin d) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff]
    simp only [O, Matrix.transpose_mul, Matrix.transpose_transpose]
    calc
      U * Wᵀ * (W * Uᵀ) = U * (Wᵀ * W) * Uᵀ := by simp only [Matrix.mul_assoc]
      _ = U * Uᵀ := by rw [hW_orth, Matrix.mul_one]
      _ = 1 := hU_orth'
  have hO_orth : Oᵀ * O = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ).mp hO_mem
  have htr_OV : Matrix.trace (Oᵀ * (Vhatᵀ * V)) = ∑ j : Fin d, σ j := by
    have hprod : Oᵀ * (Vhatᵀ * V) = W * Matrix.diagonal σ * Wᵀ := by
      rw [hM]
      simp only [O, Matrix.transpose_mul, Matrix.transpose_transpose]
      calc
        W * Uᵀ * (U * Matrix.diagonal σ * Wᵀ) = W * (Uᵀ * U) * Matrix.diagonal σ * Wᵀ := by
          simp only [Matrix.mul_assoc]
        _ = W * Matrix.diagonal σ * Wᵀ := by rw [hU_orth, Matrix.mul_one]
    rw [hprod, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hW_orth, Matrix.one_mul,
      Matrix.trace_diagonal]
  have hnorm_sq : ‖Vhat * O - V‖ ^ 2 = 2 * ∑ j : Fin d, (1 - σ j) := by
    rw [frobNorm_sq_eq_trace, Matrix.transpose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
      Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub]
    have h1 : Matrix.trace ((Vhat * O)ᵀ * (Vhat * O)) = (d : ℝ) := by
      rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Vhatᵀ Vhat O, hVhat,
        Matrix.one_mul, hO_orth, Matrix.trace_one, Fintype.card_fin]
    have h2 : Matrix.trace (Vᵀ * V) = (d : ℝ) := by
      rw [hV, Matrix.trace_one, Fintype.card_fin]
    have h3 : Matrix.trace ((Vhat * O)ᵀ * V) = ∑ j : Fin d, σ j := by
      rw [Matrix.transpose_mul, Matrix.mul_assoc, htr_OV]
    have h4 : Matrix.trace (Vᵀ * (Vhat * O)) = ∑ j : Fin d, σ j := by
      rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_transpose, h3]
    rw [h1, h2, h3, h4, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
    ring
  have hsin_sq : ‖Matrix.diagonal (fun j : Fin d => Real.sin (Real.arccos (σ j)))‖ ^ 2 =
      ∑ j : Fin d, (1 - (σ j) ^ 2) := by
    rw [frobNorm_diagonal]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Real.sin_arccos, Real.sq_sqrt]
    have h0 : 0 ≤ σ j := (Matrix.toEuclideanLin (Vhatᵀ * V)).singularValues_nonneg j.val
    have h1 : σ j ≤ 1 := singularValues_VhatT_V_le_one V Vhat hV hVhat j
    nlinarith
  have hle_sq : ‖Vhat * O - V‖ ^ 2 ≤
      (√2 * ‖Matrix.diagonal (fun j : Fin d => Real.sin (Real.arccos (σ j)))‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), hnorm_sq, hsin_sq]
    have hsum : ∑ j : Fin d, (1 - σ j) ≤ ∑ j : Fin d, (1 - (σ j) ^ 2) := by
      refine Finset.sum_le_sum fun j _ => ?_
      have h0 : 0 ≤ σ j := (Matrix.toEuclideanLin (Vhatᵀ * V)).singularValues_nonneg j.val
      have h1 : σ j ≤ 1 := singularValues_VhatT_V_le_one V Vhat hV hVhat j
      nlinarith
    linarith
  refine ⟨O, hO_mem, ?_⟩
  nlinarith [norm_nonneg (Vhat * O - V),
    mul_nonneg (Real.sqrt_nonneg 2)
      (norm_nonneg (Matrix.diagonal (fun j : Fin d => Real.sin (Real.arccos (σ j)))))]

/-! ### Sharpness example (2 × 2 diagonal matrices) -/

private theorem sharpness_example (ε : ℝ) (hε : 0 < ε) :
    ∃ (S' Shat' : Matrix (Fin 2) (Fin 2) ℝ)
      (hS' : S'.IsHermitian) (hShat' : Shat'.IsHermitian)
      (ev' evhat' : Fin 2 → ℝ)
      (_hev' : ev' = (Matrix.isSymmetric_toEuclideanLin_iff.mpr hS').eigenvalues
        finrank_euclideanSpace_fin)
      (_hevhat' : evhat' = (Matrix.isSymmetric_toEuclideanLin_iff.mpr hShat').eigenvalues
        finrank_euclideanSpace_fin)
      (_hgap_right' : ∀ (hlt : 1 < 2), (1 : ℝ) ≤ ev' ⟨0, by omega⟩ - ev' ⟨1, hlt⟩)
      (V' Vhat' : Matrix (Fin 2) (Fin 1) ℝ)
      (_hV' : V'ᵀ * V' = 1) (_hVhat' : Vhat'ᵀ * Vhat' = 1)
      (_heigV' : ∀ j : Fin 1, S' *ᵥ (fun i => V' i j) =
        ev' ⟨0 + j.val, by have h1 := j.isLt; omega⟩ • (fun i => V' i j))
      (_heigVhat' : ∀ j : Fin 1, Shat' *ᵥ (fun i => Vhat' i j) =
        evhat' ⟨0 + j.val, by have h1 := j.isLt; omega⟩ • (fun i => Vhat' i j)),
      min (√(1 : ℝ) * ‖(Matrix.toEuclideanLin (Shat' - S')).toContinuousLinearMap‖)
        ‖Shat' - S'‖ ≤ 1 / 2 + ε ∧
      ‖Matrix.diagonal (fun j : Fin 1 => Real.sin (Real.arccos
        ((Matrix.toEuclideanLin (Vhat'ᵀ * V')).singularValues j.val)))‖ = 1 ∧
      ∀ O : Matrix (Fin 1) (Fin 1) ℝ, O ∈ Matrix.orthogonalGroup (Fin 1) ℝ →
        ‖Vhat' * O - V'‖ = √2 := by
  let S' : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 0]
  let Shat' : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1 / 2, 1 / 2 + ε]
  have hS' : S'.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.diagonal_transpose]
  have hShat' : Shat'.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.diagonal_transpose]
  let ev' := (Matrix.isSymmetric_toEuclideanLin_iff.mpr hS').eigenvalues finrank_euclideanSpace_fin
  let evhat' := (Matrix.isSymmetric_toEuclideanLin_iff.mpr hShat').eigenvalues
    finrank_euclideanSpace_fin
  have hev'_val : ev' = ![(1 : ℝ), 0] := by
    refine eigenvalues_eq_of_unitary_diag S' hS' 1 (by simp) ![1, 0] ?_ (by simp [S'])
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  let P : Matrix (Fin 2) (Fin 2) ℝ := ![![0, 1], ![1, 0]]
  have hP_orth : Pᴴ * P = 1 := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial]
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [P] <;> rfl
  have hShatP : Shat' * P = P * Matrix.diagonal ![1 / 2 + ε, 1 / 2] := by
    ext i j
    rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [Shat', P]
  have hevhat'_val : evhat' = ![1 / 2 + ε, 1 / 2] := by
    refine eigenvalues_eq_of_unitary_diag Shat' hShat' P hP_orth ![1 / 2 + ε, 1 / 2] ?_ hShatP
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact le_rfl
    · simp; linarith
    · exact absurd hij (by decide)
    · exact le_rfl
  let V' : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ => if i = 0 then 1 else 0
  let Vhat' : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ => if i = 1 then 1 else 0
  have hV' : V'ᵀ * V' = 1 := by
    ext i j
    fin_cases i; fin_cases j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    simp [V']
  have hVhat' : Vhat'ᵀ * Vhat' = 1 := by
    ext i j
    fin_cases i; fin_cases j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    simp [Vhat']
  have heigV' : ∀ j : Fin 1, S' *ᵥ (fun i => V' i j) =
      ev' ⟨0 + j.val, by have h1 := j.isLt; omega⟩ • (fun i => V' i j) := by
    intro j
    fin_cases j
    ext i
    fin_cases i <;> simp [S', V', hev'_val, Matrix.mulVec, dotProduct]
  have heigVhat' : ∀ j : Fin 1, Shat' *ᵥ (fun i => Vhat' i j) =
      evhat' ⟨0 + j.val, by have h1 := j.isLt; omega⟩ • (fun i => Vhat' i j) := by
    intro j
    fin_cases j
    ext i
    fin_cases i <;> simp [Shat', Vhat', hevhat'_val, Matrix.mulVec, dotProduct]
  have hgap_right' : ∀ (hlt : 1 < 2), (1 : ℝ) ≤ ev' ⟨0, by omega⟩ - ev' ⟨1, hlt⟩ := by
    intro _; simp [hev'_val]
  have hop_le : ‖(Matrix.toEuclideanLin (Shat' - S')).toContinuousLinearMap‖ ≤ 1 / 2 + ε := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by linarith) fun x => ?_
    have hsq : ‖(Matrix.toEuclideanLin (Shat' - S')).toContinuousLinearMap x‖ ^ 2 ≤
        ((1 / 2 + ε) * ‖x‖) ^ 2 := by
      rw [vec_norm_sq_eq_sum, mul_pow, vec_norm_sq_eq_sum, Fin.sum_univ_two, Fin.sum_univ_two]
      have h0 : ((Matrix.toEuclideanLin (Shat' - S')).toContinuousLinearMap x).ofLp 0 =
          (-1 / 2 : ℝ) * x.ofLp 0 := by
        simp only [LinearMap.coe_toContinuousLinearMap', ofLp_toEuclideanLin, Matrix.mulVec,
          dotProduct, Fin.sum_univ_two, Matrix.sub_apply, Shat', S', Matrix.diagonal_apply]
        norm_num
      have h1 : ((Matrix.toEuclideanLin (Shat' - S')).toContinuousLinearMap x).ofLp 1 =
          (1 / 2 + ε) * x.ofLp 1 := by
        simp only [LinearMap.coe_toContinuousLinearMap', ofLp_toEuclideanLin, Matrix.mulVec,
          dotProduct, Fin.sum_univ_two, Matrix.sub_apply, Shat', S', Matrix.diagonal_apply]
        norm_num
      rw [h0, h1]
      have hcoef : (-1 / 2 : ℝ) ^ 2 ≤ (1 / 2 + ε) ^ 2 := by nlinarith
      nlinarith [sq_nonneg (x.ofLp 0), sq_nonneg (x.ofLp 1)]
    nlinarith [norm_nonneg ((Matrix.toEuclideanLin (Shat' - S')).toContinuousLinearMap x),
      mul_nonneg (by linarith : (0 : ℝ) ≤ 1 / 2 + ε) (norm_nonneg x)]
  have hmin_le : min (√(1 : ℝ) * ‖(Matrix.toEuclideanLin (Shat' - S')).toContinuousLinearMap‖)
      ‖Shat' - S'‖ ≤ 1 / 2 + ε := by
    calc
      min (√(1 : ℝ) * ‖(Matrix.toEuclideanLin (Shat' - S')).toContinuousLinearMap‖) ‖Shat' - S'‖
          ≤ √(1 : ℝ) * ‖(Matrix.toEuclideanLin (Shat' - S')).toContinuousLinearMap‖ :=
        min_le_left _ _
      _ = ‖(Matrix.toEuclideanLin (Shat' - S')).toContinuousLinearMap‖ := by simp
      _ ≤ 1 / 2 + ε := hop_le
  have hVhatTV : Vhat'ᵀ * V' = 0 := by
    ext i j
    fin_cases i; fin_cases j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    simp [V', Vhat']
  have hsin_eq : ‖Matrix.diagonal (fun j : Fin 1 => Real.sin (Real.arccos
      ((Matrix.toEuclideanLin (Vhat'ᵀ * V')).singularValues j.val)))‖ = 1 := by
    set s : ℝ := ‖Matrix.diagonal (fun j : Fin 1 => Real.sin (Real.arccos
      ((Matrix.toEuclideanLin (Vhat'ᵀ * V')).singularValues j.val)))‖
    have hs_nn : 0 ≤ s := norm_nonneg _
    have hsq : s ^ 2 = 1 := by
      have h := sinTheta_frobNorm_sq V' Vhat' hV' hVhat'
      have hM0 : ‖Vhat'ᵀ * V'‖ = 0 := by rw [hVhatTV, norm_zero]
      rw [hM0, zero_pow two_ne_zero, sub_zero, Nat.cast_one] at h
      exact h
    nlinarith
  have halign_eq : ∀ O : Matrix (Fin 1) (Fin 1) ℝ, O ∈ Matrix.orthogonalGroup (Fin 1) ℝ →
      ‖Vhat' * O - V'‖ = √2 := by
    intro O hO
    have hOsq : (O 0 0) ^ 2 = 1 := by
      have h1 := (Matrix.mem_orthogonalGroup_iff' (Fin 1) ℝ).mp hO
      have h00 := congrFun (congrFun h1 0) 0
      simpa [Matrix.mul_apply, sq] using h00
    have hsq : ‖Vhat' * O - V'‖ ^ 2 = 2 := by
      rw [frobNorm_sq, Fin.sum_univ_two]
      simp only [Fin.sum_univ_one, Matrix.sub_apply, Matrix.mul_apply, Vhat', V', Matrix.of_apply,
        Fin.isValue, zero_ne_one, ↓reduceIte, zero_mul, zero_sub, neg_sq, one_pow,
        one_mul, one_ne_zero, sub_zero, hOsq]
      norm_num
    have h2 : ‖Vhat' * O - V'‖ ^ 2 = (√2) ^ 2 := by
      rw [hsq, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    nlinarith [norm_nonneg (Vhat' * O - V'), Real.sqrt_nonneg 2]
  exact ⟨S', Shat', hS', hShat', ev', evhat', rfl, rfl, hgap_right', V', Vhat', hV', hVhat',
    heigV', heigVhat', hmin_le, hsin_eq, halign_eq⟩

/-! ### Weyl + Hoffman–Wielandt bound for the eigenvalue-perturbation matrix `C` -/

private theorem c_mat_frobNorm_le
    {p d k : ℕ} (S Shat : Matrix (Fin p) (Fin p) ℝ)
    (hS : S.IsHermitian) (hShat : Shat.IsHermitian)
    (ev evhat : Fin p → ℝ)
    (hev : ev = (Matrix.isSymmetric_toEuclideanLin_iff.mpr hS).eigenvalues
      finrank_euclideanSpace_fin)
    (hevhat : evhat = (Matrix.isSymmetric_toEuclideanLin_iff.mpr hShat).eigenvalues
      finrank_euclideanSpace_fin)
    (r s : ℕ) (hr : 1 ≤ r) (hrs : r ≤ s) (hsp : s ≤ p) (hd : d = s - r + 1)
    (M : Matrix (Fin k) (Fin d) ℝ)
    (hcol_le : ∀ j : Fin d, ∑ i : Fin k, (M i j) ^ 2 ≤ 1) :
    ‖Matrix.of (fun (i : Fin k) (j : Fin d) =>
      (evhat ⟨r - 1 + j.val, by have := j.isLt; omega⟩ -
        ev ⟨r - 1 + j.val, by have := j.isLt; omega⟩) * M i j)‖ ≤
      min (√(d : ℝ) * ‖(Matrix.toEuclideanLin (Shat - S)).toContinuousLinearMap‖) ‖Shat - S‖ := by
  let C_mat : Matrix (Fin k) (Fin d) ℝ := Matrix.of fun i j =>
    (evhat ⟨r - 1 + j.val, by have := j.isLt; omega⟩ -
      ev ⟨r - 1 + j.val, by have := j.isLt; omega⟩) * M i j
  have hC_sq : ‖C_mat‖ ^ 2 ≤ ∑ j : Fin d,
      (evhat ⟨r - 1 + j.val, by have := j.isLt; omega⟩ -
        ev ⟨r - 1 + j.val, by have := j.isLt; omega⟩) ^ 2 := by
    rw [frobNorm_sq, Finset.sum_comm]
    refine Finset.sum_le_sum fun j _ => ?_
    simp only [C_mat, Matrix.of_apply, mul_pow, ← Finset.mul_sum]
    exact mul_le_of_le_one_right (sq_nonneg _) (hcol_le j)
  refine le_min ?_ ?_
  · have hweyl_sq : ‖C_mat‖ ^ 2 ≤
        (√(d : ℝ) * ‖(Matrix.toEuclideanLin (Shat - S)).toContinuousLinearMap‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
      refine hC_sq.trans ?_
      have hterm : ∀ j : Fin d,
          (evhat ⟨r - 1 + j.val, by have := j.isLt; omega⟩ -
            ev ⟨r - 1 + j.val, by have := j.isLt; omega⟩) ^ 2 ≤
          ‖(Matrix.toEuclideanLin (Shat - S)).toContinuousLinearMap‖ ^ 2 := fun j => by
        have hw := real_weyl_le S Shat hS hShat ⟨r - 1 + j.val, by have := j.isLt; omega⟩
        rw [← hev, ← hevhat] at hw
        rw [← sq_abs]
        nlinarith [abs_nonneg (evhat ⟨r - 1 + j.val, by have := j.isLt; omega⟩ -
          ev ⟨r - 1 + j.val, by have := j.isLt; omega⟩),
          norm_nonneg (Matrix.toEuclideanLin (Shat - S)).toContinuousLinearMap]
      calc
        ∑ j : Fin d, (evhat ⟨r - 1 + j.val, by have := j.isLt; omega⟩ -
            ev ⟨r - 1 + j.val, by have := j.isLt; omega⟩) ^ 2
            ≤ ∑ _j : Fin d, ‖(Matrix.toEuclideanLin (Shat - S)).toContinuousLinearMap‖ ^ 2 :=
              Finset.sum_le_sum fun j _ => hterm j
        _ = (d : ℝ) * ‖(Matrix.toEuclideanLin (Shat - S)).toContinuousLinearMap‖ ^ 2 := by simp
    nlinarith [norm_nonneg C_mat,
      mul_nonneg (Real.sqrt_nonneg (d : ℝ))
        (norm_nonneg (Matrix.toEuclideanLin (Shat - S)).toContinuousLinearMap)]
  · have hhw_sq : ‖C_mat‖ ^ 2 ≤ ‖Shat - S‖ ^ 2 := by
      refine hC_sq.trans ?_
      let emb : Fin d ↪ Fin p :=
        ⟨fun j => ⟨r - 1 + j.val, by have := j.isLt; omega⟩, fun a b h => by
          have := congrArg Fin.val h; dsimp only at this; exact Fin.ext (by omega)⟩
      have hsub : ∑ j : Fin d, (evhat (emb j) - ev (emb j)) ^ 2 ≤
          ∑ i : Fin p, (evhat i - ev i) ^ 2 := by
        rw [← Finset.sum_map Finset.univ emb (fun i => (evhat i - ev i) ^ 2)]
        exact Finset.sum_le_univ_sum_of_nonneg fun i => sq_nonneg _
      have hhw := real_hoffman_wielandt_le S Shat hS hShat
      rw [← hev, ← hevhat] at hhw
      exact hsub.trans hhw
    nlinarith [norm_nonneg C_mat, norm_nonneg (Shat - S)]

/-! ### Core Davis–Kahan `sin Θ` bound and full-spectrum zero bound -/

private theorem davis_kahan_sin_theta_core
    {p : ℕ} (S Shat : Matrix (Fin p) (Fin p) ℝ)
    (hS : S.IsHermitian) (hShat : Shat.IsHermitian)
    (ev evhat : Fin p → ℝ)
    (hev : ev = (Matrix.isSymmetric_toEuclideanLin_iff.mpr hS).eigenvalues
      finrank_euclideanSpace_fin)
    (hevhat : evhat = (Matrix.isSymmetric_toEuclideanLin_iff.mpr hShat).eigenvalues
      finrank_euclideanSpace_fin)
    (r s d : ℕ) (hr : 1 ≤ r) (hrs : r ≤ s) (hsp : s ≤ p) (hd : d = s - r + 1)
    (δ : ℝ) (hδ : 0 < δ)
    (hgap_left : ∀ _ : 1 < r, δ ≤ ev ⟨r - 2, by omega⟩ - ev ⟨r - 1, by omega⟩)
    (hgap_right : ∀ (hlt : s < p), δ ≤ ev ⟨s - 1, by omega⟩ - ev ⟨s, hlt⟩)
    (V Vhat : Matrix (Fin p) (Fin d) ℝ)
    (hV : Vᵀ * V = 1) (hVhat : Vhatᵀ * Vhat = 1)
    (heigV : ∀ j : Fin d, S *ᵥ (fun i => V i j) =
      ev ⟨r - 1 + j.val, by have h1 := j.isLt; omega⟩ • (fun i => V i j))
    (heigVhat : ∀ j : Fin d, Shat *ᵥ (fun i => Vhat i j) =
      evhat ⟨r - 1 + j.val, by have h1 := j.isLt; omega⟩ • (fun i => Vhat i j)) :
    (‖Matrix.diagonal (fun j : Fin d => Real.sin (Real.arccos
      ((Matrix.toEuclideanLin (Vhatᵀ * V)).singularValues j.val)))‖ ≤
      2 * min (√(d : ℝ) * ‖(Matrix.toEuclideanLin (Shat - S)).toContinuousLinearMap‖)
        ‖Shat - S‖ / δ) ∧
    ((r = 1 ∧ s = p) →
      ‖Matrix.diagonal (fun j : Fin d => Real.sin (Real.arccos
        ((Matrix.toEuclideanLin (Vhatᵀ * V)).singularValues j.val)))‖ = 0) := by
  -- Step 1: Build Vp from the outside eigenvectors of S
  let hS_sym := Matrix.isSymmetric_toEuclideanLin_iff.mpr hS
  let u := hS_sym.eigenvectorBasis finrank_euclideanSpace_fin
  have hev_anti : Antitone ev := by rw [hev]; exact hS_sym.eigenvalues_antitone _
  let outIdx := {k : Fin p // k.val < r - 1 ∨ s ≤ k.val}
  have hout_card : Fintype.card outIdx = p - d := by
    have hsplit : Fintype.card outIdx + Fintype.card {k : Fin p // ¬(k.val < r - 1 ∨ s ≤ k.val)} =
        p := by
      rw [← Fintype.card_sum]
      have := Fintype.card_congr (Equiv.sumCompl (fun k : Fin p => k.val < r - 1 ∨ s ≤ k.val))
      simpa using this
    have hin_card : Fintype.card {k : Fin p // ¬(k.val < r - 1 ∨ s ≤ k.val)} = d := by
      let eIn : Fin d ≃ {k : Fin p // ¬(k.val < r - 1 ∨ s ≤ k.val)} :=
        { toFun := fun j => ⟨⟨r - 1 + j.val, by have := j.isLt; omega⟩,
            by dsimp only; have := j.isLt; omega⟩
          invFun := fun k => ⟨k.1.val - (r - 1), by have := k.2; omega⟩
          left_inv := fun j => Fin.ext (by dsimp; omega)
          right_inv := fun k => Subtype.ext (Fin.ext (by have := k.2; dsimp; omega)) }
      exact (Fintype.card_congr eIn).symm.trans (Fintype.card_fin d)
    omega
  let eOut : Fin (p - d) ≃ outIdx := (Fintype.equivFinOfCardEq hout_card).symm
  let Vp : Matrix (Fin p) (Fin (p - d)) ℝ := Matrix.of fun i k => (u (eOut k).1).ofLp i
  have hVp_orth : Vpᵀ * Vp = 1 := by
    ext k₁ k₂
    have h := u.orthonormal
    rw [orthonormal_iff_ite] at h
    have h12 := h (eOut k₁).1 (eOut k₂).1
    rw [EuclideanSpace.inner_eq_star_dotProduct] at h12
    have hinj : ((eOut k₁).1 = (eOut k₂).1) ↔ (k₁ = k₂) := by
      constructor
      · intro heq; exact eOut.injective (Subtype.ext heq)
      · intro heq; rw [heq]
    simpa only [Vp, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, dotProduct,
      star_trivial, Matrix.one_apply, hinj, mul_comm] using h12
  have hVp_eig : ∀ k : Fin (p - d), S *ᵥ (fun i => Vp i k) =
      ev (eOut k).1 • (fun i => Vp i k) := by
    intro k
    have heig := hS_sym.apply_eigenvectorBasis finrank_euclideanSpace_fin (eOut k).1
    ext i
    have hi := congrArg (fun v : EuclideanSpace ℝ (Fin p) => v.ofLp i) heig
    rw [ofLp_toEuclideanLin] at hi
    simpa only [Matrix.mulVec, dotProduct, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
      RCLike.ofReal_real_eq_id, id_eq, Vp, Matrix.of_apply, hev] using hi
  -- Step 2: Gap between every outside index k and every inside index r - 1 + j
  have hgap : ∀ (k : Fin (p - d)) (j : Fin d),
      δ ≤ |ev (eOut k).1 - ev ⟨r - 1 + j.val, by have := j.isLt; omega⟩| := by
    intro k j
    rcases (eOut k).2 with hlt | hge
    · have h1r : 1 < r := by omega
      have hk_le : (eOut k).1 ≤ ⟨r - 2, by omega⟩ := by
        change (eOut k).1.val ≤ r - 2; omega
      have hj_ge : (⟨r - 1, by omega⟩ : Fin p) ≤ ⟨r - 1 + j.val, by have := j.isLt; omega⟩ := by
        change r - 1 ≤ r - 1 + j.val; omega
      have h1 : ev ⟨r - 2, by omega⟩ ≤ ev (eOut k).1 := hev_anti hk_le
      have h2 : ev ⟨r - 1 + j.val, by have := j.isLt; omega⟩ ≤ ev ⟨r - 1, by omega⟩ :=
        hev_anti hj_ge
      have h3 := hgap_left h1r
      rw [abs_of_nonneg (by linarith)]
      linarith
    · have hsp' : s < p := by have := (eOut k).1.isLt; omega
      have hk_ge : (⟨s, hsp'⟩ : Fin p) ≤ (eOut k).1 := by
        change s ≤ (eOut k).1.val; omega
      have hj_le : (⟨r - 1 + j.val, by have := j.isLt; omega⟩ : Fin p) ≤ ⟨s - 1, by omega⟩ := by
        change r - 1 + j.val ≤ s - 1; have := j.isLt; omega
      have h1 : ev (eOut k).1 ≤ ev ⟨s, hsp'⟩ := hev_anti hk_ge
      have h2 : ev ⟨s - 1, by omega⟩ ≤ ev ⟨r - 1 + j.val, by have := j.isLt; omega⟩ :=
        hev_anti hj_le
      have h3 := hgap_right hsp'
      rw [abs_of_nonpos (by linarith)]
      linarith
  -- Step 3: Vpᵀ * V = 0 (outside and inside eigenvectors of symmetric S are orthogonal)
  have hS_sym_mat : Sᵀ = S := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hS.eq
  have hVpV : Vpᵀ * V = 0 := by
    ext k j
    have h1 : (fun i => Vp i k) ⬝ᵥ (S *ᵥ (fun i => V i j)) =
        (S *ᵥ (fun i => Vp i k)) ⬝ᵥ (fun i => V i j) := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hS_sym_mat]
    rw [heigV j, hVp_eig k, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul] at h1
    have hne : ev (eOut k).1 ≠ ev ⟨r - 1 + j.val, by have := j.isLt; omega⟩ := by
      intro heq
      have hg := hgap k j
      rw [heq, sub_self, abs_zero] at hg
      linarith
    have hdot0 : (fun i => Vp i k) ⬝ᵥ (fun i => V i j) = 0 := by
      have : (ev (eOut k).1 - ev ⟨r - 1 + j.val, by have := j.isLt; omega⟩) *
          ((fun i => Vp i k) ⬝ᵥ (fun i => V i j)) = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hne)
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply, dotProduct] using hdot0
  -- Step 4: Q = [V | Vp] is a p × p orthogonal matrix, so V * Vᵀ + Vp * Vpᵀ = 1
  have hdp : d + (p - d) = p := by omega
  let eSum : Fin p ≃ Fin d ⊕ Fin (p - d) := (finSumFinEquiv.trans (finCongr hdp)).symm
  let Q : Matrix (Fin p) (Fin p) ℝ := Matrix.of fun i c =>
    match eSum c with
    | Sum.inl j => V i j
    | Sum.inr k => Vp i k
  have hQ_orth : Qᵀ * Q = 1 := by
    ext c₁ c₂
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Q, Matrix.of_apply, Matrix.one_apply]
    rcases h1 : eSum c₁ with j₁ | k₁ <;> rcases h2 : eSum c₂ with j₂ | k₂
    · have h := congrFun (congrFun hV j₁) j₂
      have heq : c₁ = c₂ ↔ j₁ = j₂ := by
        constructor
        · intro hc; subst hc; rw [h1] at h2; exact Sum.inl.inj h2
        · intro hj; subst hj; exact eSum.injective (h1.trans h2.symm)
      simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, heq] using h
    · have hne : c₁ ≠ c₂ := fun hc => by subst hc; rw [h1] at h2; cases h2
      have h := congrFun (congrFun hVpV k₂) j₁
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply] at h
      simp only [hne, ↓reduceIte]
      simpa only [mul_comm] using h
    · have hne : c₁ ≠ c₂ := fun hc => by subst hc; rw [h1] at h2; cases h2
      have h := congrFun (congrFun hVpV k₁) j₂
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply] at h
      simp only [hne, ↓reduceIte]
      exact h
    · have h := congrFun (congrFun hVp_orth k₁) k₂
      have heq : c₁ = c₂ ↔ k₁ = k₂ := by
        constructor
        · intro hc; subst hc; rw [h1] at h2; exact Sum.inr.inj h2
        · intro hk; subst hk; exact eSum.injective (h1.trans h2.symm)
      simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, heq] using h
  have hQ_norm_split : ∀ (m : ℕ) (X : Matrix (Fin p) (Fin m) ℝ),
      ‖Vᵀ * X‖ ^ 2 + ‖Vpᵀ * X‖ ^ 2 = ‖X‖ ^ 2 := by
    intro m X
    have hQX : ‖Qᵀ * X‖ ^ 2 = ‖X‖ ^ 2 := by
      have h := frobNorm_mul_left_orth Qᵀ
        (by simpa [Matrix.transpose_transpose] using mul_eq_one_comm.mp hQ_orth) X
      rw [h]
    rw [← hQX, frobNorm_sq, frobNorm_sq, frobNorm_sq]
    rw [← Equiv.sum_comp eSum.symm, Fintype.sum_sum_type]
    congr 1
    · refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
      congr 1
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Q, Matrix.of_apply,
        Equiv.apply_symm_apply]
    · refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
      congr 1
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Q, Matrix.of_apply,
        Equiv.apply_symm_apply]
  -- Step 5: ‖sinΘ‖ = ‖Vpᵀ * Vhat‖
  have hsin_eq_Vp : ‖Matrix.diagonal (fun j : Fin d => Real.sin (Real.arccos
      ((Matrix.toEuclideanLin (Vhatᵀ * V)).singularValues j.val)))‖ = ‖Vpᵀ * Vhat‖ := by
    have h1 := sinTheta_frobNorm_sq V Vhat hV hVhat
    have h2 := hQ_norm_split d Vhat
    have hVhat_norm : ‖Vhat‖ ^ 2 = (d : ℝ) := by
      rw [frobNorm_sq_eq_trace, hVhat, Matrix.trace_one, Fintype.card_fin]
    have htr_norm : ‖Vᵀ * Vhat‖ = ‖Vhatᵀ * V‖ := by
      rw [← frobNorm_transpose (Vᵀ * Vhat), Matrix.transpose_mul, Matrix.transpose_transpose]
    rw [hVhat_norm, htr_norm] at h2
    have hsq : ‖Matrix.diagonal (fun j : Fin d => Real.sin (Real.arccos
        ((Matrix.toEuclideanLin (Vhatᵀ * V)).singularValues j.val)))‖ ^ 2 = ‖Vpᵀ * Vhat‖ ^ 2 := by
      linarith
    nlinarith [norm_nonneg (Matrix.diagonal (fun j : Fin d => Real.sin (Real.arccos
      ((Matrix.toEuclideanLin (Vhatᵀ * V)).singularValues j.val)))), norm_nonneg (Vpᵀ * Vhat)]
  -- Step 6: Yu–Wang–Samworth A = B + C proof
  let M_rhs : ℝ := min (√(d : ℝ) * ‖(Matrix.toEuclideanLin (Shat - S)).toContinuousLinearMap‖)
    ‖Shat - S‖
  have hbound_sin : ‖Matrix.diagonal (fun j : Fin d => Real.sin (Real.arccos
      ((Matrix.toEuclideanLin (Vhatᵀ * V)).singularValues j.val)))‖ ≤ 2 * M_rhs / δ := by
    rw [hsin_eq_Vp, le_div_iff₀ hδ]
    let A_mat : Matrix (Fin (p - d)) (Fin d) ℝ := Matrix.of fun k j =>
      (ev (eOut k).1 - ev ⟨r - 1 + j.val, by have := j.isLt; omega⟩) * (Vpᵀ * Vhat) k j
    let B_mat : Matrix (Fin (p - d)) (Fin d) ℝ := Vpᵀ * (S - Shat) * Vhat
    let C_mat : Matrix (Fin (p - d)) (Fin d) ℝ := Matrix.of fun k j =>
      (evhat ⟨r - 1 + j.val, by have := j.isLt; omega⟩ -
        ev ⟨r - 1 + j.val, by have := j.isLt; omega⟩) * (Vpᵀ * Vhat) k j
    have hABC : A_mat = B_mat + C_mat := by
      ext k j
      have hB_entry : B_mat k j =
          (ev (eOut k).1 - evhat ⟨r - 1 + j.val, by have := j.isLt; omega⟩) * (Vpᵀ * Vhat) k j := by
        have h1 : (Vpᵀ * S * Vhat) k j = ev (eOut k).1 * (Vpᵀ * Vhat) k j := by
          have hrow : ∀ i, (Vpᵀ * S) k i = ev (eOut k).1 * Vp i k := fun i => by
            have := congrFun (hVp_eig k) i
            simp only [Matrix.mul_apply, Matrix.transpose_apply]
            simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at this
            rw [← this]
            refine Finset.sum_congr rfl fun l _ => ?_
            have hSil : S l i = S i l := by
              have := congrFun (congrFun hS_sym_mat i) l
              simpa [Matrix.transpose_apply] using this
            rw [hSil, mul_comm]
          simp only [Matrix.mul_apply, hrow, Matrix.transpose_apply]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => by ring
        have h2 : (Vpᵀ * Shat * Vhat) k j =
            evhat ⟨r - 1 + j.val, by have := j.isLt; omega⟩ * (Vpᵀ * Vhat) k j := by
          rw [Matrix.mul_assoc]
          have hcol : ∀ i, (Shat * Vhat) i j =
              evhat ⟨r - 1 + j.val, by have := j.isLt; omega⟩ * Vhat i j := fun i => by
            have := congrFun (heigVhat j) i
            simpa only [Matrix.mul_apply, Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
              using this
          simp only [Matrix.mul_apply, hcol, Matrix.transpose_apply]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => by ring
        have hsub : B_mat = Vpᵀ * S * Vhat - Vpᵀ * Shat * Vhat := by
          simp only [B_mat, Matrix.mul_sub, Matrix.sub_mul]
        rw [hsub, Matrix.sub_apply, h1, h2]
        ring
      simp only [Matrix.add_apply, A_mat, C_mat, Matrix.of_apply, hB_entry]
      ring
    have hδ_le_A : δ * ‖Vpᵀ * Vhat‖ ≤ ‖A_mat‖ := by
      have hsq : (δ * ‖Vpᵀ * Vhat‖) ^ 2 ≤ ‖A_mat‖ ^ 2 := by
        rw [mul_pow, frobNorm_sq, frobNorm_sq, Finset.mul_sum]
        refine Finset.sum_le_sum fun k _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ => ?_
        simp only [A_mat, Matrix.of_apply, mul_pow]
        have hg := hgap k j
        have hg2 : δ ^ 2 ≤ (ev (eOut k).1 - ev ⟨r - 1 + j.val, by have := j.isLt; omega⟩) ^ 2 := by
          rw [← sq_abs (ev (eOut k).1 - ev ⟨r - 1 + j.val, by have := j.isLt; omega⟩)]
          nlinarith
        exact mul_le_mul_of_nonneg_right hg2 (sq_nonneg _)
      nlinarith [mul_nonneg (le_of_lt hδ) (norm_nonneg (Vpᵀ * Vhat)), norm_nonneg A_mat]
    have hB_le : ‖B_mat‖ ≤ M_rhs := by
      have hVp_le : ‖B_mat‖ ≤ ‖(Shat - S) * Vhat‖ := by
        have hsplit := hQ_norm_split d ((S - Shat) * Vhat)
        have h1 : ‖Vpᵀ * ((S - Shat) * Vhat)‖ ^ 2 ≤ ‖(S - Shat) * Vhat‖ ^ 2 := by
          nlinarith [sq_nonneg ‖Vᵀ * ((S - Shat) * Vhat)‖]
        have hneg : (S - Shat) * Vhat = -((Shat - S) * Vhat) := by
          rw [← Matrix.neg_mul, neg_sub]
        have hB_eq : B_mat = Vpᵀ * ((S - Shat) * Vhat) := by simp [B_mat, Matrix.mul_assoc]
        rw [hB_eq]
        have hnorm_eq : ‖(S - Shat) * Vhat‖ = ‖(Shat - S) * Vhat‖ := by
          rw [hneg, norm_neg]
        rw [hnorm_eq] at h1
        nlinarith [norm_nonneg (Vpᵀ * ((S - Shat) * Vhat)), norm_nonneg ((Shat - S) * Vhat)]
      exact le_min
        (hVp_le.trans (frobNorm_mul_orth_le_sqrt_mul_opNorm (Shat - S) Vhat hVhat))
        (hVp_le.trans (frobNorm_mul_orth_le_frobNorm (Shat - S) Vhat hVhat))
    have hC_le : ‖C_mat‖ ≤ M_rhs := by
      refine c_mat_frobNorm_le S Shat hS hShat ev evhat hev hevhat r s hr hrs hsp hd
        (Vpᵀ * Vhat) fun j => ?_
      let colJ : Matrix (Fin p) (Fin 1) ℝ := Matrix.of fun i _ => Vhat i j
      have h1 := hQ_norm_split 1 colJ
      have hcol_norm : ‖colJ‖ ^ 2 = 1 := by
        rw [frobNorm_sq]
        have hjj := congrFun (congrFun hVhat j) j
        simpa only [Fin.sum_univ_one, colJ, Matrix.of_apply, Matrix.mul_apply,
          Matrix.transpose_apply, Matrix.one_apply_eq, sq] using hjj
      have hVp_col : ‖Vpᵀ * colJ‖ ^ 2 = ∑ k : Fin (p - d), ((Vpᵀ * Vhat) k j) ^ 2 := by
        rw [frobNorm_sq]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [Fin.sum_univ_one, Matrix.mul_apply, colJ, Matrix.of_apply]
      rw [hcol_norm, hVp_col] at h1
      nlinarith [sq_nonneg ‖Vᵀ * colJ‖]
    have htri : ‖A_mat‖ ≤ ‖B_mat‖ + ‖C_mat‖ := by
      rw [hABC]; exact norm_add_le B_mat C_mat
    linarith
  refine ⟨hbound_sin, ?_⟩
  rintro ⟨hr1, hsp_eq⟩
  have hVp0 : ‖Vpᵀ * Vhat‖ = 0 := by
    rw [frobNorm_eq_sqrt]
    have : ∑ k : Fin (p - d), ∑ j : Fin d, ((Vpᵀ * Vhat) k j) ^ 2 = 0 :=
      Finset.sum_eq_zero fun k _ => absurd k.isLt (by omega)
    rw [this, Real.sqrt_zero]
  rw [hsin_eq_Vp, hVp0]

end Helpers

set_option linter.unusedVariables false in
/--
**Davis–Kahan sin θ theorem with a population eigengap.** Let `S` and `Shat` be real
symmetric `p × p` matrices with eigenvalues `ev 0 ≥ ⋯ ≥ ev (p - 1)` and
`evhat 0 ≥ ⋯ ≥ evhat (p - 1)` in decreasing order. Fix `1 ≤ r ≤ s ≤ p` and put
`d = s - r + 1`. Let `δ > 0` lie below the one-sided eigengaps of `S`, that is,
below `ev (r - 2) - ev (r - 1)` when `1 < r` and below `ev (s - 1) - ev s` when
`s < p` (the missing side contributes `+∞` when `r = 1` or `s = p`). In particular,
take `δ = min (ev (r - 2) - ev (r - 1)) (ev (s - 1) - ev s)` when `1 < r` and `s < p`,
`δ = ev (s - 1) - ev s` when `r = 1` and `s < p` (left hypothesis vacuous), and
`δ = ev (r - 2) - ev (r - 1)` when `1 < r` and `s = p` (right hypothesis vacuous);
when `r = 1` and `s = p` both hypotheses are vacuous, the page's gap is `+∞`, and the
explicit zero bounds below give the page's right-hand-side-zero conclusions. Let `V`
and `Vhat` be real `p × d` matrices with orthonormal columns such that the `j`-th
column of `V` (resp. `Vhat`) is an eigenvector of `S` (resp. `Shat`) for the eigenvalue
`ev (r - 1 + j)` (resp. `evhat (r - 1 + j)`). Write `σ₀ ≥ ⋯ ≥ σ_{d-1}` for the singular
values of `Vhatᵀ * V`, `θᵢ = arccos σᵢ` for the principal angles, and `sinΘ(Vhat, V)`
for the diagonal matrix with entries `sin θᵢ`. Then, with `‖·‖` the Frobenius norm on
matrices and the operator norm on continuous linear maps,

`‖sinΘ(Vhat, V)‖ ≤ 2 * min (√d * ‖Shat - S‖) ‖Shat - S‖ / δ`, and

there is an orthogonal `d × d` matrix `O` with
`‖Vhat * O - V‖ ≤ 2 ^ (3/2) * min (√d * ‖Shat - S‖) ‖Shat - S‖ / δ`.

When `r = 1` and `s = p` (so `d = p`), `‖sinΘ(Vhat, V)‖ = 0` and there is orthogonal
`O` with `‖Vhat * O - V‖ = 0`, the page's infinite-gap zero bounds (equal to `≤ 0`
since norms are nonnegative). For a single eigenvector, `r = s = j` and `d = 1`, the
column index is `r - 1 + 0 = j - 1`, `sinΘ` is the `1 × 1` diagonal with entry
`sin (arccos σ₀)` whose Frobenius norm is `|sin …| = sin …` (as
`sin (arccos σ) = √(1 - σ ^ 2) ≥ 0`), and `min (√1 * ‖Shat - S‖) ‖Shat - S‖ = ‖Shat - S‖`
since `√1 = 1` and the operator norm is at most the Frobenius norm; hence the first
bound is Corollary 3,
`sin θ ≤ 2 * ‖Shat - S‖ / min (ev (j - 2) - ev (j - 1)) (ev (j - 1) - ev j)`.
Both constants `2` and `2 ^ (3/2)` are sharp: every `C < 2` (resp. `C < 2 ^ (3/2)`)
admits admissible data as above violating the corresponding bound with `C` in place of
the constant, with the alignment bound failing for every orthogonal `O`.

Only the eigenvalues of `S` enter the gap condition. The singular values of
`Vhatᵀ * V` lie in `[0, 1]` by the orthonormality hypotheses. Over `ℝ`,
`Matrix.IsHermitian` is symmetry of the matrix.

Source: Y. Yu, T. Wang and R. J. Samworth, A useful variant of the Davis–Kahan
theorem for statisticians, _Biometrika_ 102 (2015), 315–323,
DOI 10.1093/biomet/asv008; preprint arXiv:1405.0680v1 (2014), Theorem 2, Corollary 3,
and the sharpness example in Section 2.
-/
public theorem davis_kahan_sin_theta_population_gap
    {p : ℕ} (S Shat : Matrix (Fin p) (Fin p) ℝ)
    (hS : S.IsHermitian) (hShat : Shat.IsHermitian)
    (ev evhat : Fin p → ℝ)
    (hev : ev = (Matrix.isSymmetric_toEuclideanLin_iff.mpr hS).eigenvalues
      finrank_euclideanSpace_fin)
    (hevhat : evhat = (Matrix.isSymmetric_toEuclideanLin_iff.mpr hShat).eigenvalues
      finrank_euclideanSpace_fin)
    (r s d : ℕ) (hr : 1 ≤ r) (hrs : r ≤ s) (hsp : s ≤ p) (hd : d = s - r + 1)
    (δ : ℝ) (hδ : 0 < δ)
    (hgap_left : ∀ _ : 1 < r, δ ≤ ev ⟨r - 2, by omega⟩ - ev ⟨r - 1, by omega⟩)
    (hgap_right : ∀ (hlt : s < p), δ ≤ ev ⟨s - 1, by omega⟩ - ev ⟨s, hlt⟩)
    (V Vhat : Matrix (Fin p) (Fin d) ℝ)
    (hV : Vᵀ * V = 1) (hVhat : Vhatᵀ * Vhat = 1)
    (heigV : ∀ j : Fin d, S *ᵥ (fun i => V i j) =
      ev ⟨r - 1 + j.val, by have h1 := j.isLt; omega⟩ • (fun i => V i j))
    (heigVhat : ∀ j : Fin d, Shat *ᵥ (fun i => Vhat i j) =
      evhat ⟨r - 1 + j.val, by have h1 := j.isLt; omega⟩ • (fun i => Vhat i j)) :
    (‖Matrix.diagonal (fun j : Fin d => Real.sin (Real.arccos
      ((Matrix.toEuclideanLin (Vhatᵀ * V)).singularValues j.val)))‖ ≤
      2 * min (√(d : ℝ) * ‖(Matrix.toEuclideanLin (Shat - S)).toContinuousLinearMap‖)
        ‖Shat - S‖ / δ) ∧
    (∃ O : Matrix (Fin d) (Fin d) ℝ, O ∈ Matrix.orthogonalGroup (Fin d) ℝ ∧
      ‖Vhat * O - V‖ ≤
        (2 : ℝ) ^ (3 / 2 : ℝ) * min (√(d : ℝ) *
          ‖(Matrix.toEuclideanLin (Shat - S)).toContinuousLinearMap‖) ‖Shat - S‖ / δ) ∧
    ((r = 1 ∧ s = p) →
      ‖Matrix.diagonal (fun j : Fin d => Real.sin (Real.arccos
        ((Matrix.toEuclideanLin (Vhatᵀ * V)).singularValues j.val)))‖ = 0 ∧
      ∃ O : Matrix (Fin d) (Fin d) ℝ, O ∈ Matrix.orthogonalGroup (Fin d) ℝ ∧
        ‖Vhat * O - V‖ = 0) ∧
    (∀ C : ℝ, C < 2 →
      ∃ (p' : ℕ) (S' Shat' : Matrix (Fin p') (Fin p') ℝ)
        (hS' : S'.IsHermitian) (hShat' : Shat'.IsHermitian)
        (ev' evhat' : Fin p' → ℝ)
        (hev' : ev' = (Matrix.isSymmetric_toEuclideanLin_iff.mpr hS').eigenvalues
          finrank_euclideanSpace_fin)
        (hevhat' : evhat' = (Matrix.isSymmetric_toEuclideanLin_iff.mpr hShat').eigenvalues
          finrank_euclideanSpace_fin)
        (r' s' d' : ℕ) (hr' : 1 ≤ r') (hrs' : r' ≤ s') (hsp' : s' ≤ p')
        (hd' : d' = s' - r' + 1)
        (δ' : ℝ) (hδ' : 0 < δ')
        (hgap_left' : ∀ _ : 1 < r', δ' ≤ ev' ⟨r' - 2, by omega⟩ - ev' ⟨r' - 1, by omega⟩)
        (hgap_right' : ∀ (hlt : s' < p'), δ' ≤ ev' ⟨s' - 1, by omega⟩ - ev' ⟨s', hlt⟩)
        (V' Vhat' : Matrix (Fin p') (Fin d') ℝ)
        (hV' : V'ᵀ * V' = 1) (hVhat' : Vhat'ᵀ * Vhat' = 1)
        (heigV' : ∀ j : Fin d', S' *ᵥ (fun i => V' i j) =
          ev' ⟨r' - 1 + j.val, by have h1 := j.isLt; omega⟩ • (fun i => V' i j))
        (heigVhat' : ∀ j : Fin d', Shat' *ᵥ (fun i => Vhat' i j) =
          evhat' ⟨r' - 1 + j.val, by have h1 := j.isLt; omega⟩ • (fun i => Vhat' i j)),
        C * min (√(d' : ℝ) *
          ‖(Matrix.toEuclideanLin (Shat' - S')).toContinuousLinearMap‖) ‖Shat' - S'‖ / δ' <
          ‖Matrix.diagonal (fun j : Fin d' => Real.sin (Real.arccos
            ((Matrix.toEuclideanLin (Vhat'ᵀ * V')).singularValues j.val)))‖) ∧
    ∀ C : ℝ, C < (2 : ℝ) ^ (3 / 2 : ℝ) →
      ∃ (p' : ℕ) (S' Shat' : Matrix (Fin p') (Fin p') ℝ)
        (hS' : S'.IsHermitian) (hShat' : Shat'.IsHermitian)
        (ev' evhat' : Fin p' → ℝ)
        (hev' : ev' = (Matrix.isSymmetric_toEuclideanLin_iff.mpr hS').eigenvalues
          finrank_euclideanSpace_fin)
        (hevhat' : evhat' = (Matrix.isSymmetric_toEuclideanLin_iff.mpr hShat').eigenvalues
          finrank_euclideanSpace_fin)
        (r' s' d' : ℕ) (hr' : 1 ≤ r') (hrs' : r' ≤ s') (hsp' : s' ≤ p')
        (hd' : d' = s' - r' + 1)
        (δ' : ℝ) (hδ' : 0 < δ')
        (hgap_left' : ∀ _ : 1 < r', δ' ≤ ev' ⟨r' - 2, by omega⟩ - ev' ⟨r' - 1, by omega⟩)
        (hgap_right' : ∀ (hlt : s' < p'), δ' ≤ ev' ⟨s' - 1, by omega⟩ - ev' ⟨s', hlt⟩)
        (V' Vhat' : Matrix (Fin p') (Fin d') ℝ)
        (hV' : V'ᵀ * V' = 1) (hVhat' : Vhat'ᵀ * Vhat' = 1)
        (heigV' : ∀ j : Fin d', S' *ᵥ (fun i => V' i j) =
          ev' ⟨r' - 1 + j.val, by have h1 := j.isLt; omega⟩ • (fun i => V' i j))
        (heigVhat' : ∀ j : Fin d', Shat' *ᵥ (fun i => Vhat' i j) =
          evhat' ⟨r' - 1 + j.val, by have h1 := j.isLt; omega⟩ • (fun i => Vhat' i j)),
        ∀ O : Matrix (Fin d') (Fin d') ℝ, O ∈ Matrix.orthogonalGroup (Fin d') ℝ →
          C * min (√(d' : ℝ) *
            ‖(Matrix.toEuclideanLin (Shat' - S')).toContinuousLinearMap‖) ‖Shat' - S'‖ / δ' <
            ‖Vhat' * O - V'‖ := by
  obtain ⟨hbound_sin, hfull_sin0⟩ := davis_kahan_sin_theta_core S Shat hS hShat ev evhat hev hevhat
    r s d hr hrs hsp hd δ hδ hgap_left hgap_right V Vhat hV hVhat heigV heigVhat
  let M_rhs : ℝ := min (√(d : ℝ) * ‖(Matrix.toEuclideanLin (Shat - S)).toContinuousLinearMap‖)
    ‖Shat - S‖
  refine ⟨hbound_sin, ?_, ?_, ?_, ?_⟩
  · -- Conjunct 2: Procrustes alignment
    obtain ⟨O, hO_mem, hO_le⟩ := exists_procrustes_alignment V Vhat hV hVhat
    refine ⟨O, hO_mem, ?_⟩
    have h2pow : √2 * 2 = (2 : ℝ) ^ (3 / 2 : ℝ) := by
      calc
        √2 * 2 = (2 : ℝ) ^ (1 / 2 : ℝ) * (2 : ℝ) ^ (1 : ℝ) := by
          rw [Real.sqrt_eq_rpow, Real.rpow_one]
        _ = (2 : ℝ) ^ (1 / 2 + 1 : ℝ) := (Real.rpow_add (by norm_num : (0 : ℝ) < 2) _ _).symm
        _ = (2 : ℝ) ^ (3 / 2 : ℝ) := by norm_num
    calc
      ‖Vhat * O - V‖ ≤ √2 * ‖Matrix.diagonal (fun j : Fin d => Real.sin (Real.arccos
          ((Matrix.toEuclideanLin (Vhatᵀ * V)).singularValues j.val)))‖ := hO_le
      _ ≤ √2 * (2 * M_rhs / δ) := mul_le_mul_of_nonneg_left hbound_sin (Real.sqrt_nonneg 2)
      _ = (√2 * 2) * M_rhs / δ := by ring
      _ = (2 : ℝ) ^ (3 / 2 : ℝ) * M_rhs / δ := by rw [h2pow]
  · -- Conjunct 3: Full-spectrum zero bound (r = 1 ∧ s = p)
    intro hfull
    have hsin0 := hfull_sin0 hfull
    refine ⟨hsin0, ?_⟩
    obtain ⟨O, hO_mem, hO_le⟩ := exists_procrustes_alignment V Vhat hV hVhat
    rw [hsin0, mul_zero] at hO_le
    exact ⟨O, hO_mem, le_antisymm hO_le (norm_nonneg _)⟩
  · -- Conjunct 4: Sharpness of 2
    intro C hC
    by_cases hC0 : C ≤ 0
    · obtain ⟨S', Shat', hS', hShat', ev', evhat', hev', hevhat', hgap_right',
        V', Vhat', hV', hVhat', heigV', heigVhat', _, hsin_eq, _⟩ := sharpness_example 1 one_pos
      refine ⟨2, S', Shat', hS', hShat', ev', evhat', hev', hevhat', 1, 1, 1, le_rfl, le_rfl,
        by omega, rfl, 1, one_pos, fun h => absurd h (by omega), hgap_right',
        V', Vhat', hV', hVhat', heigV', heigVhat', ?_⟩
      rw [hsin_eq, div_one, Nat.cast_one]
      have hmin_nn : 0 ≤ min (√(1 : ℝ) *
          ‖(Matrix.toEuclideanLin (Shat' - S')).toContinuousLinearMap‖) ‖Shat' - S'‖ :=
        le_min (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) (norm_nonneg _)
      nlinarith
    · push Not at hC0
      let ε : ℝ := (2 - C) / (4 * C)
      have hε : 0 < ε := div_pos (by linarith) (by linarith)
      obtain ⟨S', Shat', hS', hShat', ev', evhat', hev', hevhat', hgap_right',
        V', Vhat', hV', hVhat', heigV', heigVhat', hmin_le, hsin_eq, _⟩ := sharpness_example ε hε
      refine ⟨2, S', Shat', hS', hShat', ev', evhat', hev', hevhat', 1, 1, 1, le_rfl, le_rfl,
        by omega, rfl, 1, one_pos, fun h => absurd h (by omega), hgap_right',
        V', Vhat', hV', hVhat', heigV', heigVhat', ?_⟩
      rw [hsin_eq, div_one, Nat.cast_one]
      have h1 : C * min (√(1 : ℝ) *
          ‖(Matrix.toEuclideanLin (Shat' - S')).toContinuousLinearMap‖) ‖Shat' - S'‖ ≤
          C * (1 / 2 + ε) := mul_le_mul_of_nonneg_left hmin_le (le_of_lt hC0)
      have h2 : C * (1 / 2 + ε) < 1 := by
        have hCne : C ≠ 0 := ne_of_gt hC0
        have heq : C * (1 / 2 + ε) = (C + 2) / 4 := by
          dsimp only [ε]; field_simp [hCne]; ring
        rw [heq]; linarith
      exact lt_of_le_of_lt h1 h2
  · -- Conjunct 5: Sharpness of 2 ^ (3 / 2)
    intro C hC
    have h2pow : (2 : ℝ) ^ (3 / 2 : ℝ) = 2 * √2 := by
      calc
        (2 : ℝ) ^ (3 / 2 : ℝ) = (2 : ℝ) ^ (1 + 1 / 2 : ℝ) := by norm_num
        _ = (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (1 / 2 : ℝ) :=
          Real.rpow_add (by norm_num : (0 : ℝ) < 2) _ _
        _ = 2 * √2 := by rw [Real.rpow_one, ← Real.sqrt_eq_rpow]
    rw [h2pow] at hC
    by_cases hC0 : C ≤ 0
    · obtain ⟨S', Shat', hS', hShat', ev', evhat', hev', hevhat', hgap_right',
        V', Vhat', hV', hVhat', heigV', heigVhat', _, _, halign_eq⟩ := sharpness_example 1 one_pos
      refine ⟨2, S', Shat', hS', hShat', ev', evhat', hev', hevhat', 1, 1, 1, le_rfl, le_rfl,
        by omega, rfl, 1, one_pos, fun h => absurd h (by omega), hgap_right',
        V', Vhat', hV', hVhat', heigV', heigVhat', fun O hO => ?_⟩
      rw [halign_eq O hO, div_one, Nat.cast_one]
      have hmin_nn : 0 ≤ min (√(1 : ℝ) *
          ‖(Matrix.toEuclideanLin (Shat' - S')).toContinuousLinearMap‖) ‖Shat' - S'‖ :=
        le_min (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) (norm_nonneg _)
      have hsqrt2 : (0 : ℝ) < √2 := Real.sqrt_pos.mpr (by norm_num)
      nlinarith
    · push Not at hC0
      let ε : ℝ := (2 * √2 - C) / (4 * C)
      have hε : 0 < ε := div_pos (by linarith) (by linarith)
      obtain ⟨S', Shat', hS', hShat', ev', evhat', hev', hevhat', hgap_right',
        V', Vhat', hV', hVhat', heigV', heigVhat', hmin_le, _, halign_eq⟩ :=
        sharpness_example ε hε
      refine ⟨2, S', Shat', hS', hShat', ev', evhat', hev', hevhat', 1, 1, 1, le_rfl, le_rfl,
        by omega, rfl, 1, one_pos, fun h => absurd h (by omega), hgap_right',
        V', Vhat', hV', hVhat', heigV', heigVhat', fun O hO => ?_⟩
      rw [halign_eq O hO, div_one, Nat.cast_one]
      have h1 : C * min (√(1 : ℝ) *
          ‖(Matrix.toEuclideanLin (Shat' - S')).toContinuousLinearMap‖) ‖Shat' - S'‖ ≤
          C * (1 / 2 + ε) := mul_le_mul_of_nonneg_left hmin_le (le_of_lt hC0)
      have h2 : C * (1 / 2 + ε) < √2 := by
        have hCne : C ≠ 0 := ne_of_gt hC0
        have heq : C * (1 / 2 + ε) = (C + 2 * √2) / 4 := by
          dsimp only [ε]; field_simp [hCne]; ring
        rw [heq]; linarith
      exact lt_of_le_of_lt h1 h2

end WantedExt.Analysis.DavisKahanWanted
