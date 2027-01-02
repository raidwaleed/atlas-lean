/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import QuantumInfo.ForMathlib.HermitianMat.Inner
public import MathlibExt.Analysis.InnerProductSpace.Gleason.ProjectionPackage
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import MathlibExt.LinearAlgebra.FiniteDimensional.DirectSumDimension
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Mutually unbiased bases and their Hermitian complement

The traceless diagonal spaces of unbiased bases are orthogonal for the trace inner product.

## i. Overview

The diagonal spaces all contain the identity. Removing this common line gives a dimension
bound, and keeping track of its contribution determines a projection on complex matrices.

## ii. Key results

For exactly `d` mutually unbiased bases, summing conjugations by a real orthonormal basis
of the remaining Hermitian space projects onto its complex span.

## iii. Table of contents

* A. Trace sums and matrix units
* B. Diagonal subspaces
* C. Dimension and orthogonality
* D. The complementary projection

## iv. References

The results are derived here with the trace inner product on `HermitianMat`.
-/

@[expose] public noncomputable section

open Matrix Module Submodule MathlibExt.Analysis.Gleason
open scoped InnerProductSpace Matrix

namespace PhyslibExt.QuantumInfo.UnbiasedComplement

variable {d k : ℕ}

/-- Complex matrices on the `d`-dimensional system. -/
abbrev Mat (d : ℕ) := Matrix (Fin d) (Fin d) ℂ

/-- The real inner product space of Hermitian matrices with inner product `tr (XY)`. -/
abbrev Herm (d : ℕ) := HermitianMat (Fin d) ℂ

/-- An orthonormal basis of `ℂᵈ` indexed by `Fin d`. -/
abbrev ONB (d : ℕ) := OrthonormalBasis (Fin d) ℂ (EuclideanSpace ℂ (Fin d))

/-! ## A. Trace sums and matrix units -/

/-- The complex-linear trace sum associated with a finite list of Hermitian matrices. -/
private def block {ι : Type*} [Fintype ι] (u : ι → Herm d) : Mat d →ₗ[ℂ] Mat d where
  toFun Y := ∑ j, ((u j).mat * Y).trace • (u j).mat
  map_add' X Y := by simp [Matrix.mul_add, add_smul, Finset.sum_add_distrib]
  map_smul' z X := by simp [Matrix.trace_smul, smul_smul, Finset.smul_sum]

-- On a matrix unit, exchanging two indices changes a sandwich into a trace sum.
private lemma swap_entries {ι : Type*} [Fintype ι] (u : ι → Herm d)
    (i j k l : Fin d) (z : ℂ) :
    (∑ p, (u p).mat * single k l z * (u p).mat) i j =
      block u (single j l z) i k := by
  simp only [block, LinearMap.coe_mk, AddHom.coe_mk, Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro p _
  rw [Matrix.trace_mul_comm, Matrix.trace_single_mul]
  simp [Matrix.mul_apply, Matrix.single, ite_and, Matrix.smul_apply]
  ring

private lemma sandwich_of_frame (u : Fin d → Herm d) (v : Fin d → Fin d → Herm d)
    (hf : ∀ Y : Mat d, block u Y + ∑ i, block (v i) Y = Y + Y.trace • (1 : Mat d))
    (hv : ∀ i (Y : Mat d), ∑ j, (v i j).mat * Y * (v i j).mat = block (v i) Y)
    (Y : Mat d) : ∑ j, (u j).mat * Y * (u j).mat = block u Y := by
  induction Y using Matrix.induction_on' with
  | h_zero => simp
  | h_add X Y hx hy => simp only [Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib,
      hx, hy, map_add]
  | h_std_basis k l z =>
    ext i j
    rw [swap_entries]
    have hswap (p : Fin d) : block (v p) (single j l z) i k = block (v p) (single k l z) i j := by
      rw [← swap_entries, hv]
    have h₁ := congrFun₂ (hf (single j l z)) i k
    have h₂ := congrFun₂ (hf (single k l z)) i j
    simp only [Matrix.add_apply, Matrix.sum_apply, hswap] at h₁ h₂
    apply add_right_cancel (b := ∑ p, block (v p) (single k l z) i j)
    rw [h₁, h₂]
    simp only [Matrix.single_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
    by_cases h : j = l <;> by_cases h' : k = l <;>
      simp [h, h', Matrix.trace_single_eq_of_ne, Matrix.trace_single_eq_same] <;> grind

/-! ## B. Diagonal subspaces -/

/-- `MathlibExt.Analysis.Gleason.rankOne` as a Hermitian matrix. For a unit vector
`u` this is the projection onto its line. -/
def outer (u : EuclideanSpace ℂ (Fin d)) : Herm d :=
  ⟨rankOne u, rankOne_isHermitian u⟩

/-- The real span of the rank-one projections of the orthonormal basis `B`. -/
def diagonalSpace (B : ONB d) : Submodule ℝ (Herm d) :=
  span ℝ (Set.range fun i => outer (B i))

/-- The traceless part of the diagonal space, cut out by orthogonality to the identity. -/
def traceless (B : ONB d) : Submodule ℝ (Herm d) :=
  (ℝ ∙ (1 : Herm d))ᗮ ⊓ diagonalSpace B

/-- Two orthonormal bases are mutually unbiased when all squared overlaps are `1 / d`. -/
def Unbiased (B C : ONB d) : Prop :=
  ∀ i j, ‖⟪B i, C j⟫_ℂ‖ ^ 2 = (1 / (d : ℝ))

/-- The real Hermitian subspace orthogonal to all the traceless diagonal spaces. -/
def remaining (B : Fin k → ONB d) : Submodule ℝ (Herm d) :=
  (⨆ i, traceless (B i))ᗮ

/-- The trace pairing of two Hermitian outer products is the squared modulus of the
inner product of the vectors, without any normalization hypothesis. -/
lemma inner_outer (u v : EuclideanSpace ℂ (Fin d)) :
    ⟪outer u, outer v⟫_ℝ = ‖⟪u, v⟫_ℂ‖ ^ 2 := by
  apply Complex.ofReal_injective
  refine (HermitianMat.inner_eq_trace_rc (outer u) (outer v)).trans ?_
  change (rankOne u * rankOne v).trace = _
  rw [rankOne_mul_rankOne, trace_smul, trace_vecMulVec, smul_eq_mul]
  change ⟪u, v⟫_ℂ * ⟪v, u⟫_ℂ = _
  rw [← inner_conj_symm v u, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- In dimension `d ≥ 2`, the outer products of the vectors of an orthonormal basis are
orthonormal in the real Hermitian space and sum to the identity. The sum formula is
`MathlibExt.Analysis.Gleason.sum_rankOne_orthonormalBasis`. Both assertions also hold
without the dimension restriction. -/
lemma projectors (_hd : 2 ≤ d) (B : ONB d) :
    Orthonormal ℝ (fun i => outer (B i)) ∧ (∑ i, outer (B i)) = 1 := by
  constructor
  · rw [orthonormal_iff_ite]
    intro i j
    rw [inner_outer, B.inner_eq_ite]
    split <;> simp
  · apply Subtype.ext
    change (∑ i, outer (B i)).mat = (1 : Mat d)
    rw [HermitianMat.mat_finset_sum]
    exact sum_rankOne_orthonormalBasis B

/-- For an orthonormal basis of `ℂᵈ`, `d ≥ 2`, the real diagonal space has dimension `d`
by `finrank_span_eq_card` applied to `projectors`. -/
lemma finrank_diagonalSpace (hd : 2 ≤ d) (B : ONB d) : finrank ℝ (diagonalSpace B) = d :=
  (finrank_span_eq_card (projectors hd B).1.linearIndependent).trans (Fintype.card_fin d)

/-- For every orthonormal basis of `ℂᵈ`, `d ≥ 2`, its diagonal space contains the identity
by the sum formula in `projectors`. -/
lemma one_mem_diagonalSpace (hd : 2 ≤ d) (B : ONB d) : (1 : Herm d) ∈ diagonalSpace B := by
  rw [← (projectors hd B).2]
  exact (diagonalSpace B).sum_mem fun i _ => subset_span ⟨i, rfl⟩

/-- A Hermitian matrix is in the traceless diagonal space of `B` exactly when it is diagonal
in `B` and its complex trace vanishes. This is `HermitianMat.one_inner` together with
`Submodule.mem_orthogonal_singleton_iff_inner_right` and `HermitianMat.trace_eq_zero_iff`. -/
lemma mem_traceless (B : ONB d) (X : Herm d) :
    X ∈ traceless B ↔ X ∈ diagonalSpace B ∧ X.mat.trace = 0 := by
  rw [traceless, Submodule.mem_inf, mem_orthogonal_singleton_iff_inner_right,
    HermitianMat.one_inner, HermitianMat.trace_eq_zero_iff, and_comm]

/-- For every orthonormal basis of `ℂᵈ`, `d ≥ 2`, the real diagonal space is the orthogonal
sum of the scalar line and its traceless part. This is the splitting given by
`Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection`. -/
lemma diagonal_splitting (hd : 2 ≤ d) (B : ONB d) :
    diagonalSpace B = (ℝ ∙ (1 : Herm d)) ⊔ traceless B ∧ (ℝ ∙ (1 : Herm d)) ⟂ traceless B := by
  have hle := (span_singleton_le_iff_mem _ _).mpr (one_mem_diagonalSpace hd B)
  exact ⟨(sup_orthogonal_inf_of_hasOrthogonalProjection hle).symm,
    (isOrtho_orthogonal_right _).mono_right inf_le_left⟩

/-- The traceless diagonal space of every orthonormal basis of `ℂᵈ`, `d ≥ 2`, has real
dimension `d - 1` by `Submodule.finrank_add_inf_finrank_orthogonal`. -/
lemma finrank_traceless (hd : 2 ≤ d) (B : ONB d) : finrank ℝ (traceless B) = d - 1 := by
  have : NeZero d := ⟨by omega⟩
  have hn : (1 : Herm d) ≠ 0 := fun e => one_ne_zero (congrArg HermitianMat.mat e)
  have hle := (span_singleton_le_iff_mem _ _).mpr (one_mem_diagonalSpace hd B)
  have h := Submodule.finrank_add_inf_finrank_orthogonal hle
  rw [finrank_diagonalSpace hd B, finrank_span_singleton hn] at h
  unfold traceless
  omega

/-- **Unbiased diagonal spaces.** For two mutually unbiased orthonormal bases in dimension
`d ≥ 2`, their real traceless diagonal spaces are orthogonal in the trace inner product. -/
lemma traceless_orthogonal (hd : 2 ≤ d) (B C : ONB d) (h : Unbiased B C) :
    traceless B ⟂ traceless C := by
  have ht (i : Fin d) : ⟪(1 : Herm d), outer (B i)⟫_ℝ = 1 := by
    rw [← (projectors hd B).2]
    simpa using (projectors hd B).1.inner_left_fintype (fun _ => 1) i
  have hcross (j : Fin d) (Z : Herm d) (hz : Z ∈ diagonalSpace B) :
      ⟪Z, outer (C j)⟫_ℝ = (1 / (d : ℝ)) * ⟪(1 : Herm d), Z⟫_ℝ := by
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨i, rfl⟩ := hz
      rw [inner_outer, h i j, ht, mul_one]
    | zero => simp
    | add x y _ _ hx hy => rw [inner_add_left, inner_add_right, hx, hy, mul_add]
    | smul r x _ hx =>
      rw [real_inner_smul_left, real_inner_smul_right, hx, mul_left_comm]
  apply IsOrtho.mono_right (show traceless C ≤ diagonalSpace C from inf_le_right)
  apply IsOrtho.symm
  rw [isOrtho_iff_le, diagonalSpace, span_le]
  rintro _ ⟨j, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_orthogonal]
  intro X hX
  rw [hcross j X hX.2, mem_orthogonal_singleton_iff_inner_right.mp hX.1, mul_zero]

/-! ## C. Dimension and orthogonality -/

/-- The real dimension of the Hermitian `d` by `d` matrices is `d²`. -/
lemma finrank_herm (d : ℕ) : finrank ℝ (Herm d) = d ^ 2 := by
  have h := (imaginaryPart (A := Mat d)).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr imaginaryPart_surjective, finrank_top, ker_imaginaryPart,
    finrank_real_of_complex, Module.finrank_matrix, finrank_self, mul_one, Fintype.card_fin] at h
  change finrank ℝ (Herm d) + finrank ℝ (Herm d) = 2 * (d * d) at h
  rw [sq]
  omega

/-- For `k` pairwise mutually unbiased bases in dimension `d ≥ 2`, the traceless diagonal
spaces form an orthogonal direct sum of dimension `k(d - 1)`. Its complement contains the
identity and has codimension `k(d - 1)` in the real Hermitian space. -/
lemma dimension_formula (hd : 2 ≤ d) (B : Fin k → ONB d)
    (h : Pairwise fun i j => Unbiased (B i) (B j)) :
    iSupIndep (fun i => traceless (B i)) ∧
    finrank ℝ ↥(⨆ i, traceless (B i)) = k * (d - 1) ∧
    k * (d - 1) + finrank ℝ (remaining B) = d ^ 2 ∧ (1 : Herm d) ∈ remaining B := by
  let U := fun i => traceless (B i)
  have ho : OrthogonalFamily ℝ (fun i => U i) (fun i => (U i).subtypeₗᵢ) :=
    orthogonalFamily_iff_pairwise.mpr fun i j hij => traceless_orthogonal hd _ _ (h hij)
  have hdim : finrank ℝ ↥(iSup U) = k * (d - 1) := by
    rw [(Submodule.iSupIndep_iff_finrank_iSup_eq_sum U).mp ho.independent]
    have hi (i) : finrank ℝ (U i) = d - 1 := finrank_traceless hd (B i)
    simp [hi]
  refine ⟨ho.independent, hdim, ?_, ?_⟩
  · rw [← hdim, ← finrank_herm]
    exact (iSup U).finrank_add_finrank_orthogonal
  · change (1 : Herm d) ∈ (iSup U)ᗮ
    rw [← Submodule.iInf_orthogonal, Submodule.mem_iInf]
    intro i
    exact (diagonal_splitting hd (B i)).2.le (mem_span_singleton_self _)

/-- At most `d + 1` orthonormal bases of `ℂᵈ` can be pairwise mutually unbiased when `d ≥ 2`. -/
lemma cardinality_bound (hd : 2 ≤ d) (B : Fin k → ONB d)
    (h : Pairwise fun i j => Unbiased (B i) (B j)) : k ≤ d + 1 := by
  obtain ⟨-, -, he, hI⟩ := dimension_formula hd B h
  have : NeZero d := ⟨by omega⟩
  have hn : (1 : Herm d) ≠ 0 := fun e => one_ne_zero (congrArg HermitianMat.mat e)
  have hp := Submodule.finrank_mono ((span_singleton_le_iff_mem _ _).mpr hI)
  rw [finrank_span_singleton hn] at hp
  apply le_of_mul_le_mul_right _ (show 0 < d - 1 by omega)
  have hsub : (d + 1) * (d - 1) + 1 = d ^ 2 := by
    rw [Nat.mul_sub, mul_one, Nat.add_mul, one_mul, sq]
    have : 1 ≤ d * d := by nlinarith
    omega
  omega

/-- For exactly `d` pairwise mutually unbiased bases of `ℂᵈ`, `d ≥ 2`, the real orthogonal
complement of the traceless diagonal spaces has dimension `d` and contains the identity. -/
lemma remaining_dimension (hd : 2 ≤ d) (B : Fin d → ONB d)
    (h : Pairwise fun i j => Unbiased (B i) (B j)) :
    finrank ℝ (remaining B) = d ∧ (1 : Herm d) ∈ remaining B := by
  obtain ⟨-, -, he, hI⟩ := dimension_formula hd B h
  refine ⟨?_, hI⟩
  rw [Nat.mul_sub, mul_one, sq] at he
  have : d ≤ d * d := by nlinarith
  omega

/-! ## D. The complementary projection -/

private lemma block_hermitian {ι : Type*} [Fintype ι] (u : ι → Herm d) (X : Herm d) :
    block u X.mat = (∑ j, ⟪u j, X⟫_ℝ • u j).mat := by
  rw [HermitianMat.mat_finset_sum]
  change (∑ j, ((u j).mat * X.mat).trace • (u j).mat) = _
  apply Finset.sum_congr rfl
  intro i _
  have he : (⟪u i, X⟫_ℝ : ℂ) = ((u i).mat * X.mat).trace :=
    HermitianMat.inner_eq_trace_rc _ _
  rw [← he, Complex.coe_smul, HermitianMat.mat_smul]

private lemma block_basis {ι : Type*} [Fintype ι] {V : Submodule ℝ (Herm d)}
    (a : OrthonormalBasis ι ℝ V) (X : Herm d) :
    block (fun i => (a i : Herm d)) X.mat = (V.starProjection X).mat := by
  rw [block_hermitian, Submodule.starProjection_apply, a.orthogonalProjectionOnto_apply_eq_sum,
    Submodule.coe_sum]
  rfl

-- Subtract the scalar component of a diagonal projection to project onto its trace-zero part.
private lemma diagonal_projection (hd : 2 ≤ d) (B : ONB d) (X : Herm d) :
    block (fun i => outer (B i)) X.mat =
      ((traceless B).starProjection X + (X.trace / d) • (1 : Herm d)).mat := by
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  let P := fun i => outer (B i)
  let S := ∑ i, ⟪P i, X⟫_ℝ • P i
  have hS : S ∈ diagonalSpace B := (diagonalSpace B).sum_mem fun i _ =>
    (diagonalSpace B).smul_mem _ (subset_span ⟨i, rfl⟩)
  have hR : X - S ∈ (diagonalSpace B)ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro Z hZ
    induction hZ using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨j, rfl⟩ := hz
      change ⟪P j, X - S⟫_ℝ = 0
      have hon : Orthonormal ℝ P := (projectors hd B).1
      rw [inner_sub_right, hon.inner_right_fintype (fun i => ⟪P i, X⟫_ℝ) j, sub_self]
    | zero => simp
    | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
    | smul r x _ hx => rw [real_inner_smul_left, hx, mul_zero]
  have hI := one_mem_diagonalSpace hd B
  let c := X.trace / (d : ℝ)
  have hz : S - c • (1 : Herm d) ∈ traceless B := by
    refine ⟨mem_orthogonal_singleton_iff_inner_right.mpr ?_,
      (diagonalSpace B).sub_mem hS ((diagonalSpace B).smul_mem _ hI)⟩
    have he := (Submodule.mem_orthogonal _ _).mp hR _ hI
    rw [inner_sub_right, HermitianMat.one_inner] at he
    rw [inner_sub_right, real_inner_smul_right, HermitianMat.one_inner (1 : Herm d),
      HermitianMat.trace_one, Fintype.card_fin, ← sub_eq_zero.mp he, div_mul_cancel₀ _ hd',
      sub_self]
  have hp : (traceless B).starProjection X = S - c • (1 : Herm d) := by
    apply Submodule.eq_starProjection_of_mem_orthogonal hz
    rw [← sub_add]
    apply (traceless B)ᗮ.add_mem (Submodule.orthogonal_le (show traceless B ≤ diagonalSpace B
      from inf_le_right) hR)
    exact (diagonal_splitting hd B).2.le (Submodule.mem_span_singleton.mpr ⟨c, rfl⟩)
  rw [block_hermitian, hp, sub_add_cancel]

-- The d scalar corrections from the diagonal spaces add up to a single trace term.
private lemma full_frame (hd : 2 ≤ d) (B : Fin d → ONB d)
    (h : Pairwise fun i j => Unbiased (B i) (B j))
    (a : OrthonormalBasis (Fin d) ℝ (remaining B)) (Y : Mat d) :
    block (fun j => (a j : Herm d)) Y + (∑ i, block (fun j => outer (B i j)) Y) =
      Y + Y.trace • (1 : Mat d) := by
  let U := fun i => traceless (B i)
  let K := iSup U
  have ho : OrthogonalFamily ℝ (fun i => U i) (fun i => (U i).subtypeₗᵢ) :=
    orthogonalFamily_iff_pairwise.mpr fun i j hij => traceless_orthogonal hd _ _ (h hij)
  have hreal (X : Herm d) :
      block (fun j => (a j : Herm d)) X.mat + (∑ i, block (fun j => outer (B i j)) X.mat) =
        X.mat + X.mat.trace • (1 : Mat d) := by
    have hsum : ∑ i, (U i).starProjection X = K.starProjection X := by
      refine Eq.trans ?_ (ho.sum_projection_of_mem_iSup _ (K.starProjection_apply_mem X))
      apply Finset.sum_congr rfl
      intro i _
      have hi : U i ≤ K := le_iSup U i
      exact (DFunLike.congr_fun (Submodule.starProjection_comp_starProjection_of_le hi) X).symm
    have hcompl : (remaining B).starProjection X + K.starProjection X = X :=
      (add_comm _ _).trans (Submodule.starProjection_add_starProjection_orthogonal (K := K) X)
    have hc : ∑ _ : Fin d, (X.trace / d) • (1 : Herm d) = X.trace • (1 : Herm d) := by
      have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
        smul_smul, mul_div_cancel₀ _ hd']
    rw [block_basis]
    simp_rw [diagonal_projection hd]
    rw [← HermitianMat.mat_finset_sum, ← HermitianMat.mat_add, Finset.sum_add_distrib,
      hsum, hc, ← add_assoc, hcompl, HermitianMat.mat_add, HermitianMat.mat_smul,
      HermitianMat.mat_one]
    have htr : (X.trace : ℂ) = X.mat.trace := HermitianMat.trace_eq_trace_rc X
    rw [← htr, Complex.coe_smul]
  let X : Herm d := realPart Y
  let Z : Herm d := imaginaryPart Y
  have hY : Y = X.mat + Complex.I • Z.mat := (realPart_add_I_smul_imaginaryPart Y).symm
  rw [hY]
  simp only [map_add, map_smul, Finset.sum_add_distrib, ← Finset.smul_sum,
    Matrix.trace_add, Matrix.trace_smul, add_smul, smul_eq_mul, mul_smul]
  rw [add_add_add_comm, hreal, ← smul_add, hreal, smul_add, add_add_add_comm]

/-- **Conjugation identity.** For `d ≥ 2`, let `B` consist of exactly `d` pairwise mutually
unbiased orthonormal bases of `ℂᵈ`. For any real orthonormal basis `a` of the remaining
Hermitian space, the sum of the sandwiches `aⱼ Y aⱼ` equals the trace sum
`∑ j, tr(aⱼ Y) aⱼ` for every complex matrix `Y`. -/
lemma conjugation_sum (hd : 2 ≤ d) (B : Fin d → ONB d)
    (h : Pairwise fun i j => Unbiased (B i) (B j))
    (a : OrthonormalBasis (Fin d) ℝ (remaining B)) (Y : Mat d) :
    (∑ j, (a j : Herm d).mat * Y * (a j : Herm d).mat) =
      ∑ j, ((a j : Herm d).mat * Y).trace • (a j : Herm d).mat := by
  apply sandwich_of_frame _ _ (full_frame hd B h a) _ Y
  intro i X
  change (∑ j, (outer (B i j)).mat * X * (outer (B i j)).mat) =
    ∑ j, ((outer (B i j)).mat * X).trace • (outer (B i j)).mat
  apply Finset.sum_congr rfl
  intro j _
  let u := (B i j).ofLp
  change vecMulVec u (star u) * X * vecMulVec u (star u) =
    (vecMulVec u (star u) * X).trace • vecMulVec u (star u)
  rw [vecMulVec_mul, vecMulVec_mul_vecMulVec, vecMulVec_smul, trace_vecMulVec,
    dotProduct_comm]

/-- The complex span in matrix space of a real subspace of Hermitian matrices. -/
def complexSpan (V : Submodule ℝ (Herm d)) : Submodule ℂ (Mat d) :=
  span ℂ (HermitianMat.mat '' (V : Set (Herm d)))

/-- **Orthogonal projection.** With exactly `d` pairwise mutually unbiased bases in
dimension `d ≥ 2` and any real orthonormal basis of the remaining space, the conjugation
sum on a complex matrix lies in the complex span of that space. Its residual is orthogonal
to that entire span for the Hilbert–Schmidt pairing `tr (Zᴴ Y)`. -/
lemma conjugation_projection (hd : 2 ≤ d) (B : Fin d → ONB d)
    (h : Pairwise fun i j => Unbiased (B i) (B j))
    (a : OrthonormalBasis (Fin d) ℝ (remaining B)) (Y : Mat d) :
    let P := ∑ j, (a j : Herm d).mat * Y * (a j : Herm d).mat
    P ∈ complexSpan (remaining B) ∧
      ∀ Z ∈ complexSpan (remaining B), (Zᴴ * (Y - P)).trace = 0 := by
  rw [conjugation_sum hd B h a Y]
  intro P
  constructor
  · exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _
      (subset_span ⟨(a j : Herm d), (a j).property, rfl⟩)
  · let L := block (fun j => (a j : Herm d))
    have hreal (Z X : Herm d) (hZ : Z ∈ remaining B) :
        (Z.mat * (X.mat - L X.mat)).trace = 0 := by
      have hz := (Submodule.mem_orthogonal _ _).mp
        (Submodule.sub_starProjection_mem_orthogonal (K := remaining B) X) Z hZ
      unfold L
      rw [block_basis, ← HermitianMat.mat_sub, ← HermitianMat.inner_eq_trace_rc, hz]
      exact map_zero _
    intro Z hZ
    change (Zᴴ * (Y - L Y)).trace = 0
    induction hZ using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨A, hA, rfl⟩ := hz
      let X : Herm d := realPart Y
      let T : Herm d := imaginaryPart Y
      have he : Y = X.mat + Complex.I • T.mat := (realPart_add_I_smul_imaginaryPart Y).symm
      rw [HermitianMat.conjTranspose_mat, he, map_add, map_smul, add_sub_add_comm, ← smul_sub,
        Matrix.mul_add, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul, hreal A X hA,
        hreal A T hA, smul_zero, add_zero]
    | zero => simp
    | add x y _ _ hx hy => rw [conjTranspose_add, Matrix.add_mul, trace_add, hx, hy, add_zero]
    | smul r x _ hx => rw [conjTranspose_smul, Matrix.smul_mul, trace_smul, hx, smul_zero]

/-- **Fixed matrices.** For `d` pairwise mutually unbiased bases of `ℂᵈ`, `d ≥ 2`, the
conjugation sum for any real orthonormal basis of the remaining space fixes every
Hermitian matrix in that space. -/
lemma conjugation_fixed (hd : 2 ≤ d) (B : Fin d → ONB d)
    (h : Pairwise fun i j => Unbiased (B i) (B j))
    (a : OrthonormalBasis (Fin d) ℝ (remaining B)) (Y : Herm d) (hY : Y ∈ remaining B) :
    (∑ j, (a j : Herm d).mat * Y.mat * (a j : Herm d).mat) = Y.mat := by
  rw [conjugation_sum hd B h a]
  exact (block_basis a Y).trans (congrArg HermitianMat.mat (starProjection_eq_self_iff.mpr hY))

/-- **Sum of squares.** For `d` pairwise mutually unbiased bases of `ℂᵈ`, `d ≥ 2`, the
squares of any real orthonormal basis of the remaining space sum to the identity. -/
lemma sum_sq (hd : 2 ≤ d) (B : Fin d → ONB d)
    (h : Pairwise fun i j => Unbiased (B i) (B j))
    (a : OrthonormalBasis (Fin d) ℝ (remaining B)) :
    (∑ j, (a j : Herm d).mat ^ 2) = (1 : Mat d) := by
  simpa [sq] using conjugation_fixed hd B h a 1 (remaining_dimension hd B h).2

/-- **Fewer bases.** For `k < d` pairwise mutually unbiased bases in dimension `d ≥ 2`,
the conjugation and trace sums differ at the identity for every real orthonormal basis
of the remaining space. -/
lemma conjugation_ne_of_fewer (hd : 2 ≤ d) (hk : k < d) (B : Fin k → ONB d)
    (h : Pairwise fun i j => Unbiased (B i) (B j)) {ι : Type*} [Fintype ι]
    (a : OrthonormalBasis ι ℝ (remaining B)) :
    (∑ j, (a j : Herm d).mat * 1 * (a j : Herm d).mat) ≠
      ∑ j, ((a j : Herm d).mat * 1).trace • (a j : Herm d).mat := by
  classical
  obtain ⟨-, -, he, hI⟩ := dimension_formula hd B h
  have hcard : d < Fintype.card ι := by
    rw [finrank_eq_card_basis a.toBasis] at he
    have hlt := Nat.mul_lt_mul_of_pos_right hk (show 0 < d - 1 by omega)
    rw [Nat.mul_sub d, mul_one] at hlt
    rw [sq] at he
    omega
  have ht (j : ι) : ((a j : Herm d).mat * (a j : Herm d).mat).trace = 1 := by
    rw [← HermitianMat.inner_eq_trace_rc]
    change ((⟪a j, a j⟫_ℝ : ℝ) : ℂ) = 1
    simp
  intro eq
  have hfix := block_basis a 1
  rw [starProjection_eq_self_iff.mpr hI, HermitianMat.mat_one] at hfix
  have htr := congrArg Matrix.trace (eq.trans hfix)
  apply hcard.ne'
  simpa [Matrix.trace_sum, ht] using htr

end PhyslibExt.QuantumInfo.UnbiasedComplement
