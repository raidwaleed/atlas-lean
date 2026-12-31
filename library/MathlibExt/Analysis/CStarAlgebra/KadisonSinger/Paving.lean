/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.Matrix.Hermitian

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Finite-dimensional paving reductions

This module packages the finite-support Marcus--Spielman--Srivastava bound and develops its
linear-algebraic consequences for paving Hermitian matrices.
-/

@[expose] public section

open scoped BigOperators

namespace MathlibExt.Analysis.CStarAlgebra.KadisonSinger

universe u v

open scoped Matrix.Norms.L2Operator in
/-- **Finite-support Marcus–Spielman–Srivastava bound.** The proposition that the following holds
for every natural number $m$ and every finite index set $D$. Let $s_1, \dots, s_m$ be positive
integers, let $p_{i,a} \ge 0$ be reals and $v_{i,a} \in \mathbb{C}^D$ be vectors for
$1 \le i \le m$ and $1 \le a \le s_i$, and let $\eta \ge 0$ be real. Suppose that
$\sum_a p_{i,a} = 1$ for each $i$, that $\sum_i \sum_a p_{i,a} v_{i,a} v_{i,a}^* = \mathrm{Id}_D$,
and that $\sum_a p_{i,a} \|v_{i,a}\|^2 \le \eta$ for each $i$, where $\|v_{i,a}\|$ is the
Euclidean norm. Then there are choices $a_i \in \{1, \dots, s_i\}$ for $i = 1, \dots, m$ such
that $\left\|\sum_i v_{i,a_i} v_{i,a_i}^*\right\| \le (1 + \sqrt{\eta})^2$, where the norm of a
matrix is the operator norm.

In probabilistic terms, $p_{i,a}$ is the probability that an independent random vector $v_i$
takes the value $v_{i,a}$, and the conclusion is that some choice of values meets the bound. -/
public def FiniteMSSBound : Prop :=
  ∀ (m : ℕ) (d : Type u) [Fintype d] [DecidableEq d] (s : Fin m → ℕ),
    (∀ i, 0 < s i) →
    ∀ (p : (i : Fin m) → Fin (s i) → ℝ)
      (v : (i : Fin m) → Fin (s i) → d → ℂ) (η : ℝ),
      0 ≤ η →
      (∀ i a, 0 ≤ p i a) →
      (∀ i, ∑ a, p i a = 1) →
      (∑ i, ∑ a, (p i a : ℂ) • Matrix.vecMulVec (v i a) (star (v i a)) = 1) →
      (∀ i, ∑ a, p i a * ∑ k, ‖v i a k‖ ^ 2 ≤ η) →
      ∃ ω : (i : Fin m) → Fin (s i),
        ‖∑ i, Matrix.vecMulVec (v i (ω i)) (star (v i (ω i)))‖ ≤
          (1 + Real.sqrt η) ^ 2

open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

/-- The vector in `r` copies of `ℂ ^ d` equal to `√r u` in the copy `a` and to `0` in the others. -/
private noncomputable def ksLift {r d : ℕ} (a : Fin r) (u : Fin d → ℂ) : Fin d × Fin r → ℂ :=
  fun x ↦ if x.2 = a then (Real.sqrt r : ℂ) * u x.1 else 0

private lemma ksLift_vecMulVec_apply {r d : ℕ} (a : Fin r) (u : Fin d → ℂ)
    (x y : Fin d × Fin r) :
    Matrix.vecMulVec (ksLift a u) (star (ksLift a u)) x y =
      if x.2 = a ∧ y.2 = a then (r : ℂ) * (u x.1 * star (u y.1)) else 0 := by
  have hr : (Real.sqrt r : ℂ) * Real.sqrt r = r := by
    exact_mod_cast Real.mul_self_sqrt (Nat.cast_nonneg r)
  by_cases hx : x.2 = a <;> by_cases hy : y.2 = a <;>
    simp only [Matrix.vecMulVec_apply, ksLift, Pi.star_apply, hx, hy, ite_true, ite_false,
      star_zero, mul_zero, zero_mul, and_true, and_false]
  rw [star_mul', ← hr, RCLike.star_def, Complex.conj_ofReal]
  ring

private theorem ksExists_fin_frame_partition
    (hMSS : FiniteMSSBound.{0}) {m d r : ℕ} (hr : 0 < r)
    (u : Fin m → Fin d → ℂ) (δ : ℝ) (hδ : 0 ≤ δ)
    (hframe : ∑ i, Matrix.vecMulVec (u i) (star (u i)) = 1)
    (hu : ∀ i, ∑ k, ‖u i k‖ ^ 2 ≤ δ) :
    ∃ c : Fin m → Fin r, ∀ j,
      ‖((∑ i ∈ Finset.univ.filter (fun i ↦ c i = j),
        Matrix.vecMulVec (u i) (star (u i))) : Matrix (Fin d) (Fin d) ℂ)‖ ≤
          (1 / Real.sqrt r + Real.sqrt δ) ^ 2 := by
  have hr' : (0 : ℝ) < r := Nat.cast_pos.2 hr
  have hr0 : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hr.ne'
  have hsum : ∑ i, ∑ a : Fin r, (((r : ℝ)⁻¹ : ℝ) : ℂ) •
      Matrix.vecMulVec (ksLift a (u i)) (star (ksLift a (u i))) = 1 := by
    ext x y
    have hf := congrFun₂ hframe x.1 y.1
    have hs (i) : ∑ a : Fin r, (((r : ℝ)⁻¹ : ℝ) : ℂ) *
        Matrix.vecMulVec (ksLift a (u i)) (star (ksLift a (u i))) x y =
          if x.2 = y.2 then u i x.1 * star (u i y.1) else 0 := by
      rw [Finset.sum_eq_single_of_mem x.2 (Finset.mem_univ _) fun a _ ha ↦ by
        simp [ksLift_vecMulVec_apply, ha.symm]]
      simp [ksLift_vecMulVec_apply, hr0, eq_comm]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, hs]
    by_cases h : x.2 = y.2
    · simpa [h, Matrix.sum_apply, Matrix.vecMulVec_apply, Matrix.one_apply, Prod.ext_iff] using hf
    · simp [h, Prod.ext_iff]
  have hnorm (i) : ∑ a : Fin r, (r : ℝ)⁻¹ * ∑ x, ‖ksLift a (u i) x‖ ^ 2 ≤ r * δ := by
    have h (a : Fin r) : ∑ x, ‖ksLift a (u i) x‖ ^ 2 = r * ∑ k, ‖u i k‖ ^ 2 := by
      simp [Fintype.sum_prod_type, ksLift, apply_ite, ite_pow, mul_pow, Finset.mul_sum]
    simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [mul_inv_cancel_left₀ hr'.ne']
    exact mul_le_mul_of_nonneg_left (hu i) hr'.le
  obtain ⟨c, hc⟩ := hMSS m (Fin d × Fin r) (fun _ ↦ r) (fun _ ↦ hr) (fun _ _ ↦ (r : ℝ)⁻¹)
    (fun i a ↦ ksLift a (u i)) (r * δ) (by positivity) (fun _ _ ↦ by positivity)
    (fun _ ↦ by simp [hr.ne']) hsum hnorm
  refine ⟨c, fun j ↦ ?_⟩
  set M := ∑ i, Matrix.vecMulVec (ksLift (c i) (u i)) (star (ksLift (c i) (u i)))
  have hM : 0 ≤ M := Finset.sum_nonneg fun i _ ↦
    (Matrix.posSemidef_vecMulVec_self_star _).nonneg
  -- Restrict the Loewner bound on `M` to the block of color `j`.
  have hle := (Matrix.le_iff.1 ((CStarAlgebra.norm_le_iff_le_algebraMap M (by positivity) hM).1
    hc)).submatrix (fun k ↦ (k, j))
  have hblock : (1 + Real.sqrt (r * δ)) ^ 2 = r * (1 / Real.sqrt r + Real.sqrt δ) ^ 2 := by
    nth_rw 2 [← Real.sq_sqrt hr'.le]
    rw [Real.sqrt_mul hr'.le, ← mul_pow, mul_add, mul_one_div_cancel (Real.sqrt_pos.2 hr').ne']
  rw [CStarAlgebra.norm_le_iff_le_algebraMap _ (by positivity) (Finset.sum_nonneg fun i _ ↦
    (Matrix.posSemidef_vecMulVec_self_star _).nonneg), Matrix.le_iff]
  convert hle.smul (show (0 : ℝ) ≤ (r : ℝ)⁻¹ by positivity) using 1
  ext k l
  simp only [M, hblock, Matrix.sub_apply, Matrix.smul_apply, Matrix.submatrix_apply,
    Matrix.sum_apply, ksLift_vecMulVec_apply, Matrix.algebraMap_matrix_apply, Prod.mk.injEq,
    and_true, and_self, eq_comm (a := j)]
  simp only [Matrix.vecMulVec_apply, Pi.star_apply, Finset.sum_filter]
  simp only [← Finset.mul_sum, ← mul_ite_zero, Complex.real_smul]
  push_cast
  split_ifs <;> field_simp
  ring

/-- **Partitioning a Parseval frame with the finite MSS bound.** Assume the finite-support
Marcus–Spielman–Srivastava bound holds. Let $I$ be a finite index set, let $d$ and $r$ be natural
numbers with $r > 0$, let $\delta \ge 0$ be real, and let $u_i \in \mathbb{C}^d$ for $i \in I$
be vectors with $\sum_{i \in I} u_i u_i^* = \mathrm{Id}_d$ and $\|u_i\|^2 \le \delta$ for every
$i$. Then there is a map $c : I \to \{1, \dots, r\}$ such that for every $j$,
$\left\|\sum_{i \in I,\ c(i) = j} u_i u_i^*\right\| \le (1/\sqrt{r} + \sqrt{\delta})^2$, where
$\|u_i\|$ is the Euclidean norm of $u_i$ and the norm of a matrix is the operator norm. -/
public theorem exists_frame_partition_of_finiteMSS
    (hMSS : FiniteMSSBound.{0}) {I : Type v} [Fintype I] {d r : ℕ}
    (hr : 0 < r) (u : I → Fin d → ℂ) (δ : ℝ) (hδ : 0 ≤ δ)
    (hframe : ∑ i, Matrix.vecMulVec (u i) (star (u i)) = 1)
    (hu : ∀ i, ∑ k, ‖u i k‖ ^ 2 ≤ δ) :
    ∃ c : I → Fin r, ∀ j,
      ‖((∑ i ∈ Finset.univ.filter (fun i ↦ c i = j),
        Matrix.vecMulVec (u i) (star (u i))) : Matrix (Fin d) (Fin d) ℂ)‖ ≤
          (1 / Real.sqrt r + Real.sqrt δ) ^ 2 := by
  classical
  let e := Fintype.equivFin I
  obtain ⟨c, hc⟩ := ksExists_fin_frame_partition hMSS hr (fun i ↦ u (e.symm i)) δ hδ
    ((e.symm.sum_comp fun i ↦ Matrix.vecMulVec (u i) (star (u i))).trans hframe)
    fun i ↦ hu (e.symm i)
  refine ⟨fun i ↦ c (e i), fun j ↦ (congrArg norm ?_).trans_le (hc j)⟩
  rw [Finset.sum_filter, Finset.sum_filter]
  simpa using e.sum_comp fun i ↦
    if c i = j then Matrix.vecMulVec (u (e.symm i)) (star (u (e.symm i))) else 0

/-- The diagonal projection onto the indices of color `j`. -/
private noncomputable def ksPavingProj {n r : ℕ} (c : Fin n → Fin r) (j : Fin r) :
    Matrix (Fin n) (Fin n) ℂ :=
  Matrix.diagonal (fun i ↦ if c i = j then 1 else 0)

private lemma ksPavingProj_isSelfAdjoint {n r : ℕ} (c : Fin n → Fin r) (j : Fin r) :
    IsSelfAdjoint (ksPavingProj c j) :=
  Matrix.isHermitian_diagonal_of_self_adjoint _ (by ext i; simp [apply_ite]) |>.isSelfAdjoint

/-- If `c i = j` implies `d i = k` for every `i`, then left multiplication by the projection onto
the indices with `d i = k` fixes the projection onto the indices with `c i = j`. -/
private lemma ksPavingProj_mul {n r s : ℕ} (c : Fin n → Fin r) (j : Fin r) (d : Fin n → Fin s)
    (k : Fin s) (h : ∀ i, c i = j → d i = k) :
    ksPavingProj d k * ksPavingProj c j = ksPavingProj c j := by
  simp only [ksPavingProj, Matrix.diagonal_mul_diagonal]
  congr 1
  ext i
  by_cases hc : c i = j <;> simp [hc, h i]

/-- For a self-adjoint complex matrix `S` with columns `sᵢ` and a decidable predicate `p`, the sum
of `sᵢ sᵢ*` over the `i` with `p i` is `S D S`, where `D` is the diagonal matrix with entry `1` at
the indices satisfying `p` and `0` elsewhere. -/
private lemma ksColumns {n : ℕ} {S : Matrix (Fin n) (Fin n) ℂ} (hS : IsSelfAdjoint S)
    (p : Fin n → Prop) [DecidablePred p] :
    ∑ i with p i, Matrix.vecMulVec (S · i) (star (S · i)) =
      S * Matrix.diagonal (fun i ↦ if p i then 1 else 0) * S := by
  ext a b
  simp only [Matrix.sum_apply, Finset.sum_filter, Matrix.mul_apply (M := S * _),
    Matrix.mul_diagonal, Matrix.vecMulVec_apply, Pi.star_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← hS.isHermitian.apply i b]
  split_ifs <;> simp

/-- **Paving one side of a Hermitian matrix.** Assume the finite-support
Marcus–Spielman–Srivastava bound holds, let $r > 0$, and let $A$ be a Hermitian complex
$n \times n$ matrix with zero diagonal and operator norm $\|A\| \le 1$. Then there is a coloring
$c$ with $r$ colors such that $Q A Q \le (2(1/\sqrt{r} + \sqrt{1/2})^2 - 1) Q^2$ for every
color $j$ and every self-adjoint complex $n \times n$ matrix $Q$ with $P_j Q = Q$, where $P_j$ is
the diagonal projection onto the indices of color $j$. It is obtained by paving the positive
matrix $\frac12(1 + A)$. -/
private theorem ksHermitian_half_paving
    (hMSS : FiniteMSSBound.{0}) {n r : ℕ} (hr : 0 < r)
    (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian)
    (hdiagA : ∀ i, A i i = 0) (hnormA : ‖A‖ ≤ 1) :
    ∃ c : Fin n → Fin r, ∀ j, ∀ Q, IsSelfAdjoint Q → ksPavingProj c j * Q = Q →
      Q * A * Q ≤ (2 * (1 / Real.sqrt r + Real.sqrt (1 / 2 : ℝ)) ^ 2 - 1) • (Q * Q) := by
  have hmap := algebraMap_mono (Matrix (Fin n) (Fin n) ℂ) hnormA
  rw [map_one] at hmap
  have hAle : A ≤ 1 := (IsSelfAdjoint.le_algebraMap_norm_self A hA.isSelfAdjoint).trans hmap
  have hAge : -1 ≤ A :=
    (neg_le_neg hmap).trans (IsSelfAdjoint.neg_algebraMap_norm_le_self A hA.isSelfAdjoint)
  set B : Matrix (Fin n) (Fin n) ℂ := (1 / 2 : ℝ) • (1 + A) with hB
  have hB0 : 0 ≤ B := smul_nonneg (by norm_num) (neg_le_iff_add_nonneg'.1 hAge)
  have hB1 : 0 ≤ 1 - B := by
    rw [show 1 - B = (1 / 2 : ℝ) • (1 - A) by rw [hB]; module]
    exact smul_nonneg (by norm_num) (sub_nonneg.2 hAle)
  have hBd (i) : B i i = (1 / 2 : ℝ) := by simp [hB, hdiagA i]
  clear_value B
  set S := CFC.sqrt B
  set T := CFC.sqrt (1 - B)
  have hS : IsSelfAdjoint S := .of_nonneg (CFC.sqrt_nonneg B)
  have hT : IsSelfAdjoint T := .of_nonneg (CFC.sqrt_nonneg _)
  have hSS : S * S = B := CFC.sqrt_mul_sqrt_self B hB0
  have hTT : T * T = 1 - B := CFC.sqrt_mul_sqrt_self _ hB1
  have hcol {S B : Matrix (Fin n) (Fin n) ℂ} (hS : IsSelfAdjoint S) (hSS : S * S = B) (i)
      (hBd : B i i = (1 / 2 : ℝ)) : ∑ k, ‖S k i‖ ^ 2 ≤ (1 / 2 : ℝ) := by
    refine le_of_eq (Complex.ofReal_injective ?_)
    rw [← hBd, ← hSS, Matrix.mul_apply]
    push_cast
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← hS.isHermitian.apply i k, RCLike.star_def, RCLike.conj_mul]
    rfl
  let u : Fin n ⊕ Fin n → Fin n → ℂ := Sum.elim (fun i k ↦ S k i) fun i k ↦ T k i
  have hframe : ∑ i, Matrix.vecMulVec (u i) (star (u i)) = 1 := by
    have h1 := ksColumns hS fun _ ↦ True
    have h2 := ksColumns hT fun _ ↦ True
    simp only [Finset.filter_true, ite_true, Matrix.diagonal_one, mul_one, hSS, hTT] at h1 h2
    rw [Fintype.sum_sum_type]
    exact (congrArg₂ _ h1 h2).trans (add_sub_cancel _ _)
  have hu : ∀ i, ∑ k, ‖u i k‖ ^ 2 ≤ (1 / 2 : ℝ) := by
    rintro (i | i)
    · exact hcol hS hSS i (hBd i)
    · refine hcol hT hTT i ?_
      rw [Matrix.sub_apply, hBd, Matrix.one_apply_eq]
      norm_num
  obtain ⟨c, hc⟩ :=
    exists_frame_partition_of_finiteMSS hMSS hr u (1 / 2) (by norm_num) hframe hu
  refine ⟨fun i ↦ c (.inl i), fun j Q hQ hPQ ↦ ?_⟩
  set P := ksPavingProj (fun i ↦ c (.inl i)) j with hP
  have hPs : IsSelfAdjoint P := ksPavingProj_isSelfAdjoint _ j
  have hPP : P * P = P := ksPavingProj_mul _ j _ j fun _ ↦ id
  have hQP : Q * P = Q := by simpa [hQ.star_eq, hPs.star_eq] using congrArg star hPQ
  have hnorm : ‖P * B * P‖ ≤ (1 / Real.sqrt r + Real.sqrt (1 / 2 : ℝ)) ^ 2 := by
    have h1 : star (S * P) * (S * P) = P * B * P := by
      rw [star_mul, hS.star_eq, hPs.star_eq, ← hSS]
      noncomm_ring
    have h2 : S * P * star (S * P) = S * P * S := by
      rw [star_mul, hS.star_eq, hPs.star_eq, ← mul_assoc, mul_assoc S P P, hPP]
    rw [← h1, CStarRing.norm_star_mul_self, ← CStarRing.norm_self_mul_star, h2, hP, ksPavingProj,
      ← ksColumns hS]
    refine (CStarAlgebra.norm_le_norm_of_le_of_nonneg ?_ (Finset.sum_nonneg fun i _ ↦
      (Matrix.posSemidef_vecMulVec_self_star _).nonneg)).trans (hc j)
    rw [Finset.sum_filter, Finset.sum_filter, Fintype.sum_sum_type]
    refine le_add_of_nonneg_right (Finset.sum_nonneg fun i _ ↦ ?_)
    split_ifs
    · exact (Matrix.posSemidef_vecMulVec_self_star _).nonneg
    · exact le_rfl
  have hPB : IsSelfAdjoint (P * B * P) := by
    simpa [hPs.star_eq] using (IsSelfAdjoint.of_nonneg hB0).conjugate P
  have hle := hQ.conjugate_le_conjugate ((IsSelfAdjoint.le_algebraMap_norm_self _ hPB).trans
    (algebraMap_mono _ hnorm))
  rw [show Q * (P * B * P) * Q = Q * P * B * (P * Q) by noncomm_ring, hQP, hPQ,
    Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one, smul_mul_assoc] at hle
  calc Q * A * Q = (2 : ℝ) • (Q * B * Q) - Q * Q := by
        rw [← smul_mul_assoc, ← mul_smul_comm, hB, smul_smul]
        norm_num [mul_add, add_mul]
    _ ≤ (2 : ℝ) • ((1 / Real.sqrt r + Real.sqrt (1 / 2 : ℝ)) ^ 2 • (Q * Q)) - Q * Q :=
        sub_le_sub_right (smul_le_smul_of_nonneg_left hle zero_le_two) _
    _ = _ := by module

/-- **Anderson paving from the finite MSS bound.** Assume the finite-support
Marcus–Spielman–Srivastava bound holds. Let $n$ and $r$ be natural numbers with $r > 0$, and let
$A$ be a Hermitian complex $n \times n$ matrix with zero diagonal and operator norm
$\|A\| \le 1$. Then there is a coloring $c$ of the indices $\{1, \dots, n\}$ with $r^2$ colors
such that for every color $j$, writing $P_j$ for the diagonal matrix with entry $1$ at the
indices of color $j$ and $0$ elsewhere,
$\|P_j A P_j\| \le 2\left(1/\sqrt{r} + \sqrt{1/2}\right)^2 - 1$, where $\|\cdot\|$ is the
operator norm. -/
public theorem andersonPaving_of_finiteMSS
    (hMSS : FiniteMSSBound.{0}) {n r : ℕ} (hr : 0 < r)
    (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian)
    (hdiagA : ∀ i, A i i = 0) (hnormA : ‖A‖ ≤ 1) :
    ∃ c : Fin n → Fin (r * r), ∀ j,
      ‖Matrix.diagonal (fun i ↦ if c i = j then (1 : ℂ) else 0) * A *
        Matrix.diagonal (fun i ↦ if c i = j then (1 : ℂ) else 0)‖ ≤
          2 * (1 / Real.sqrt r + Real.sqrt (1 / 2 : ℝ)) ^ 2 - 1 := by
  obtain ⟨cp, hcp⟩ := ksHermitian_half_paving hMSS hr A hA hdiagA hnormA
  obtain ⟨cm, hcm⟩ := ksHermitian_half_paving hMSS hr (-A) hA.neg (by simp [hdiagA])
    (by rwa [norm_neg])
  set β := 2 * (1 / Real.sqrt r + Real.sqrt (1 / 2 : ℝ)) ^ 2 - 1
  have hβ : 0 ≤ β := by
    have hy : Real.sqrt (1 / 2 : ℝ) ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
    have : 0 ≤ 1 / Real.sqrt (r : ℝ) * Real.sqrt (1 / 2 : ℝ) := by positivity
    simp only [β]
    nlinarith [sq_nonneg (1 / Real.sqrt (r : ℝ))]
  let c : Fin n → Fin (r * r) := fun i ↦ finProdFinEquiv (cp i, cm i)
  refine ⟨c, fun j ↦ ?_⟩
  change ‖ksPavingProj c j * A * ksPavingProj c j‖ ≤ β
  have hpair (i) (hi : c i = j) : (cp i, cm i) = finProdFinEquiv.symm j :=
    (Equiv.eq_symm_apply _).2 hi
  have hQ := ksPavingProj_isSelfAdjoint c j
  have h1 := hcp _ _ hQ (ksPavingProj_mul c j cp _ fun i hi ↦ congrArg Prod.fst (hpair i hi))
  have h2 := hcm _ _ hQ (ksPavingProj_mul c j cm _ fun i hi ↦ congrArg Prod.snd (hpair i hi))
  rw [mul_neg, neg_mul, neg_le] at h2
  refine (IsSelfAdjoint.norm_le_max_of_le_of_le h2 h1
    (by simpa [hQ.star_eq] using hA.isSelfAdjoint.conjugate (ksPavingProj c j))).trans ?_
  rw [norm_neg, max_self, ksPavingProj_mul c j c j fun _ ↦ id, norm_smul, Real.norm_of_nonneg hβ]
  refine mul_le_of_le_one_right hβ ?_
  rw [ksPavingProj, Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  split_ifs <;> simp

end MathlibExt.Analysis.CStarAlgebra.KadisonSinger
