/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Normed
public import MathlibExt.LinearAlgebra.Matrix.Factorizations.Polar
public import MathlibExt.LinearAlgebra.Matrix.PolarPolynomialIteration
import Mathlib.Dynamics.FixedPoints.Topology
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Singular-value calculus and convergence of odd polar iterations

This file proves the remaining convergence, normalization, spectral-error, worst-case, and
outside-basin results for odd polynomial polar iterations on real rectangular matrices.

See Amsel, Persson, Musco and Gower, *The Polar Express*, arXiv:2505.16932v5, §2 for the Gram-power
formula and the reduction to singular values, §1.2 for the classical quintic, and equations
(3)–(6) and Appendix E for the worst-case spectral reduction. See Bernstein and Newhouse, *Old
Optimizer, New Norm*, arXiv:2409.20325v2, Appendix A, equations (36)–(37), for Newton–Schulz and
its convergence interval.
-/

namespace Matrix

open Filter Function Polynomial Set
open scoped Topology

variable {m n r : ℕ}

private lemma polarFactor_eq_compact_svd {m n r : ℕ}
    (U : Matrix (Fin m) (Fin r) ℝ) (V : Matrix (Fin n) (Fin r) ℝ)
    (s : Fin r → ℝ) (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1)
    (hs : ∀ i, 0 < s i) : (U * diagonal s * Vᵀ).polarFactor = U * Vᵀ := by
  let X := U * diagonal s * Vᵀ
  have hX : X = U * diagonal s * Vᵀ := rfl
  let h := MathlibExt.LinearAlgebra.Matrix.RealSVDWanted.real_singular_value_decomposition m n X
  let A := h.choose
  let B := h.choose_spec.choose
  let σ := h.choose_spec.choose_spec.choose
  let D : Matrix (Fin m) (Fin n) ℝ := of fun i j => if i.val = j.val then σ j else 0
  have hspec : (∀ j, 0 ≤ σ j) ∧ (∀ j, m ≤ j.val → σ j = 0) ∧
      A ∈ orthogonalGroup (Fin m) ℝ ∧ B ∈ orthogonalGroup (Fin n) ℝ ∧
      X = A * D * Bᵀ := h.choose_spec.choose_spec.choose_spec
  obtain ⟨hσ, hzero, hA, hB, hdecomp⟩ := hspec
  have hAtA := (mem_orthogonalGroup_iff' (Fin m) ℝ).mp hA
  have hBtB := (mem_orthogonalGroup_iff' (Fin n) ℝ).mp hB
  have hBBt := (mem_orthogonalGroup_iff (Fin n) ℝ).mp hB
  have hD : Dᵀ * D = diagonal (fun j => σ j ^ 2) := by
    ext i j
    simp only [D, Matrix.mul_apply, transpose_apply, of_apply, diagonal_apply]
    by_cases hij : i = j
    · subst j
      by_cases hi : i.val < m
      · rw [Finset.sum_eq_single (⟨i.val, hi⟩ : Fin m)]
        · simp [pow_two]
        · intro k _ hk
          have hki : k.val ≠ i.val := fun he => hk (Fin.ext he)
          simp [hki]
        · simp
      · have hki (k : Fin m) : k.val ≠ i.val := fun he => hi (he ▸ k.isLt)
        simp [hki, hzero i (Nat.le_of_not_gt hi)]
    · have hv : i.val ≠ j.val := fun he => hij (Fin.ext he)
      rw [ite_eq_right hij]
      apply Finset.sum_eq_zero
      intro k _
      by_cases hki : k.val = i.val
      · simp [hki, hv]
      · simp [hki]
  have hgram : Xᵀ * X = B * diagonal (fun j => σ j ^ 2) * Bᵀ := by
    rw [hdecomp, transpose_mul, transpose_mul, transpose_transpose]
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Aᵀ A, hAtA, Matrix.one_mul]
    rw [← Matrix.mul_assoc Dᵀ D, hD]
  have hcompact : Xᵀ * X = V * diagonal (fun i => s i ^ 2) * Vᵀ := by
    rw [hX, transpose_mul, transpose_mul, transpose_transpose, diagonal_transpose]
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ U, hU, Matrix.one_mul]
    rw [← Matrix.mul_assoc (diagonal s) (diagonal s), diagonal_mul_diagonal]
    simp only [pow_two]
  have hsquares : diagonal (fun i => s i ^ 2) * (Vᵀ * B) =
      (Vᵀ * B) * diagonal (fun j => σ j ^ 2) := by
    calc
      _ = Vᵀ * (Xᵀ * X) * B := by
        rw [hcompact]
        simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Vᵀ V, hV, Matrix.one_mul]
      _ = _ := by
        rw [hgram]
        simp only [Matrix.mul_assoc, hBtB, Matrix.mul_one]
  have hcancel : diagonal s * (Vᵀ * B) * diagonal (fun j => (σ j)⁻¹) = Vᵀ * B := by
    ext i j
    have hij := congr(($hsquares) i j)
    simp only [diagonal_mul, mul_diagonal] at hij ⊢
    by_cases hz : (Vᵀ * B) i j = 0
    · simp [hz]
    have heq : s i = σ j :=
      (sq_eq_sq₀ (hs i).le (hσ j)).mp
        (mul_right_cancel₀ hz (hij.trans (mul_comm _ _)))
    rw [← heq]
    calc
      s i * (Vᵀ * B) i j * (s i)⁻¹ = (s i * (s i)⁻¹) * (Vᵀ * B) i j := by ring
      _ = (Vᵀ * B) i j := by rw [mul_inv_cancel₀ (hs i).ne', one_mul]
  have hmask : D * diagonal (fun j => (σ j)⁻¹) =
      (of fun (i : Fin m) (j : Fin n) =>
        if i.val = j.val then (if 0 < σ j then 1 else 0) else 0) := by
    ext i j
    rw [mul_diagonal]
    by_cases hij : i.val = j.val
    · by_cases hj : 0 < σ j
      · simp [D, hij, hj, hj.ne']
      · have hz : σ j = 0 := le_antisymm (le_of_not_gt hj) (hσ j)
        simp [D, hij, hz]
    · simp [D, hij]
  change A * (of fun (i : Fin m) (j : Fin n) =>
        if i.val = j.val then (if 0 < σ j then 1 else 0) else 0) * Bᵀ = _
  calc
    _ = X * B * diagonal (fun j => (σ j)⁻¹) * Bᵀ := by
      rw [hdecomp, ← hmask]
      simp only [Matrix.mul_assoc, hBtB, Matrix.one_mul]
    _ = U * (diagonal s * (Vᵀ * B) * diagonal (fun j => (σ j)⁻¹)) * Bᵀ := by
      rw [hX]
      simp only [Matrix.mul_assoc]
    _ = U * (Vᵀ * B) * Bᵀ := by rw [hcancel]
    _ = U * Vᵀ := by simp only [Matrix.mul_assoc, hBBt, Matrix.mul_one]

open scoped Matrix.Norms.Frobenius in
private lemma frobenius_norm_sq_eq_sum_sq {m n r : ℕ}
    (U : Matrix (Fin m) (Fin r) ℝ) (V : Matrix (Fin n) (Fin r) ℝ)
    (s : Fin r → ℝ) (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) :
    ‖U * diagonal s * Vᵀ‖ ^ 2 = ∑ i, s i ^ 2 := by
  let G := U * diagonal s * Vᵀ
  have hsum_nonneg : 0 ≤ ∑ i : Fin m, ∑ j : Fin n, ‖G i j‖ ^ (2 : ℝ) :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by positivity
  have hnorm_sq : ‖G‖ ^ 2 = ∑ i : Fin m, ∑ j : Fin n, G i j ^ 2 := by
    rw [frobenius_norm_def]
    calc
      ((∑ i, ∑ j, ‖G i j‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) ^ 2 =
          ((∑ i, ∑ j, ‖G i j‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) ^ (2 : ℝ) := by
        norm_cast
      _ = ∑ i, ∑ j, ‖G i j‖ ^ (2 : ℝ) := by
        rw [← Real.rpow_mul hsum_nonneg]
        norm_num
      _ = ∑ i, ∑ j, G i j ^ 2 := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]
  have htrace : (Gᵀ * G).trace = ∑ i : Fin m, ∑ j : Fin n, G i j ^ 2 := by
    rw [Matrix.trace, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Matrix.diag, Matrix.mul_apply, transpose_apply, pow_two]
  have hgram : Gᵀ * G = V * diagonal (fun i => s i ^ 2) * Vᵀ := by
    simp only [G, transpose_mul, transpose_mul, transpose_transpose, diagonal_transpose]
    calc
      _ = V * (diagonal s * (Uᵀ * U) * diagonal s) * Vᵀ := by simp only [Matrix.mul_assoc]
      _ = _ := by simp only [hU, Matrix.mul_one, diagonal_mul_diagonal, pow_two]
  have htrace_s : (Gᵀ * G).trace = ∑ i, s i ^ 2 := by
    rw [hgram, Matrix.trace_mul_cycle, hV, Matrix.one_mul, Matrix.trace_diagonal]
  rw [hnorm_sq, ← htrace, htrace_s]

private lemma polarNewtonSchulzScalar_tendsto_of_mem_Ioc (x : ℝ) (hx : x ∈ Ioc 0 1) :
    Tendsto (fun k : ℕ => (polarNewtonSchulzScalar^[k]) x) atTop (𝓝 1) := by
  have hsqrt : (1 : ℝ) < Real.sqrt 3 :=
    (Real.lt_sqrt (by norm_num : (0 : ℝ) ≤ 1)).mpr (by norm_num)
  have hmem (k : ℕ) : (polarNewtonSchulzScalar^[k]) x ∈ Ioc 0 1 := by
    induction k with
    | zero => exact hx
    | succ k ih =>
      rw [iterate_succ_apply']
      exact polarNewtonSchulzScalar_mem_Ioc ih.1 (ih.2.trans_lt hsqrt)
  have hmono : Monotone (fun k : ℕ => (polarNewtonSchulzScalar^[k]) x) := by
    apply monotone_nat_of_le_succ
    intro k
    rw [iterate_succ_apply']
    obtain hlt | heq := lt_or_eq_of_le (hmem k).2
    · exact (lt_polarNewtonSchulzScalar (hmem k).1 hlt).le
    · simp only [heq, polarNewtonSchulzScalar_one, le_refl]
  have hbdd : BddAbove (range fun k : ℕ => (polarNewtonSchulzScalar^[k]) x) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨k, rfl⟩
    exact (hmem k).2
  let l : ℝ := ⨆ k : ℕ, (polarNewtonSchulzScalar^[k]) x
  have ht : Tendsto (fun k : ℕ => (polarNewtonSchulzScalar^[k]) x) atTop (𝓝 l) :=
    tendsto_atTop_ciSup hmono hbdd
  have hlpos : 0 < l := hx.1.trans_le (by simpa using hmono.ge_of_tendsto ht 0)
  have hlle : l ≤ 1 := le_of_tendsto ht (Eventually.of_forall fun k => (hmem k).2)
  have hc : Continuous polarNewtonSchulzScalar :=
    ((continuous_const.mul continuous_id).sub (continuous_id.pow 3)).div_const 2
  have hfixed : polarNewtonSchulzScalar l = l := isFixedPt_of_tendsto_iterate ht hc.continuousAt
  have hl : l = 1 := by
    by_contra hne
    have hlt := lt_of_le_of_ne hlle hne
    have hinc := lt_polarNewtonSchulzScalar hlpos hlt
    rw [hfixed] at hinc
    exact (lt_irrefl l) hinc
  simpa only [hl] using ht

open scoped Matrix.Norms.Frobenius in
/-- Dividing a nonzero matrix by its Frobenius norm puts every positive singular value in
$(0,1]$ and preserves its canonical polar factor. The cubic Newton–Schulz iteration started
from this normalized matrix converges to the original canonical factor. This follows from
the singular-value reduction in *The Polar Express*, arXiv:2505.16932v5, §2, together with
the Frobenius bound on each singular value. -/
public theorem polarNewtonSchulz_normalized (G : Matrix (Fin m) (Fin n) ℝ) (hG₀ : G ≠ 0)
    (U : Matrix (Fin m) (Fin r) ℝ) (V : Matrix (Fin n) (Fin r) ℝ) (s : Fin r → ℝ)
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (hG : G = U * diagonal s * Vᵀ)
    (hs : ∀ i, 0 < s i) :
    let X : Matrix (Fin m) (Fin n) ℝ := ‖G‖⁻¹ • G
    (∀ i, s i / ‖G‖ ∈ Ioc 0 1) ∧ X.polarFactor = G.polarFactor ∧
      Tendsto (fun k : ℕ => (polarNewtonSchulz^[k]) X) atTop (𝓝 G.polarFactor) := by
  intro X
  have hnorm_pos : 0 < ‖G‖ := norm_pos_iff.mpr hG₀
  have hnorm_sq : ‖G‖ ^ 2 = ∑ i, s i ^ 2 := by
    rw [hG]
    exact frobenius_norm_sq_eq_sum_sq U V s hU hV
  have hmem : ∀ i, s i / ‖G‖ ∈ Ioc 0 1 := by
    intro i
    refine ⟨div_pos (hs i) hnorm_pos, ?_⟩
    rw [div_le_one hnorm_pos]
    have hsq : s i ^ 2 ≤ ‖G‖ ^ 2 := by
      rw [hnorm_sq]
      exact Finset.single_le_sum (fun j _ => sq_nonneg (s j)) (Finset.mem_univ i)
    exact le_of_sq_le_sq hsq hnorm_pos.le
  have hX : X = U * diagonal (fun i => s i / ‖G‖) * Vᵀ := by
    simp only [X, div_eq_inv_mul]
    have hdiag : diagonal (fun i => ‖G‖⁻¹ * s i) = ‖G‖⁻¹ • diagonal s :=
      diagonal_smul ‖G‖⁻¹ s
    rw [hdiag, Matrix.mul_smul, Matrix.smul_mul, hG]
  have hpolarG : G.polarFactor = U * Vᵀ := by
    rw [hG]
    exact polarFactor_eq_compact_svd U V s hU hV hs
  have hpolar : X.polarFactor = G.polarFactor := by
    rw [hX, polarFactor_eq_compact_svd U V _ hU hV (fun i => (hmem i).1), hpolarG]
  have htend : Tendsto (fun k : ℕ => (polarNewtonSchulz^[k]) X) atTop (𝓝 G.polarFactor) := by
    rw [hX, hpolarG]
    have ht : Tendsto (fun k : ℕ => fun i => (polarNewtonSchulzScalar^[k]) (s i / ‖G‖))
        atTop (𝓝 (fun _ : Fin r => (1 : ℝ))) :=
      tendsto_pi_nhds.mpr fun i => polarNewtonSchulzScalar_tendsto_of_mem_Ioc _ (hmem i)
    have hc : Continuous (fun d : Fin r → ℝ => U * diagonal d * Vᵀ) :=
      (continuous_const.matrix_mul continuous_id.matrix_diagonal).matrix_mul continuous_const
    simpa only [Function.comp_def, diagonal_one, Matrix.mul_one,
      polarNewtonSchulz_iterate_factorization U V (fun i => s i / ‖G‖) hU hV] using
      (hc.tendsto _).comp ht
  exact ⟨hmem, hpolar, htend⟩

open scoped Matrix.Norms.L2Operator in
private lemma l2_opNorm_eq_one_of_transpose_mul_self_eq_one {p q : ℕ}
    (U : Matrix (Fin p) (Fin q) ℝ) (hU : Uᵀ * U = 1) (hq : 0 < q) : ‖U‖ = 1 := by
  have : Nonempty (Fin q) := ⟨⟨0, hq⟩⟩
  have hsq : ‖U‖ * ‖U‖ = 1 := by
    have h1 : ‖Uᴴ * U‖ = ‖U‖ * ‖U‖ := l2_opNorm_conjTranspose_mul_self U
    rw [conjTranspose_eq_transpose_of_trivial, hU] at h1
    rw [← h1, ← diagonal_one, l2_opNorm_diagonal, Pi.norm_def]
    simp only [nnNorm_one, Finset.sup_const Finset.univ_nonempty, NNReal.coe_one]
  nlinarith [norm_nonneg U]

open scoped Matrix.Norms.L2Operator in
private lemma l2_opNorm_thin_diagonal {m n r : ℕ}
    (U : Matrix (Fin m) (Fin r) ℝ) (V : Matrix (Fin n) (Fin r) ℝ)
    (d : Fin r → ℝ) (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (hr : 0 < r) :
    IsGreatest (range fun i => |d i|) ‖U * diagonal d * Vᵀ‖ := by
  have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  have hUnorm : ‖U‖ = 1 := l2_opNorm_eq_one_of_transpose_mul_self_eq_one U hU hr
  have hVnorm : ‖V‖ = 1 := l2_opNorm_eq_one_of_transpose_mul_self_eq_one V hV hr
  have hUtnorm : ‖Uᵀ‖ = 1 := by
    simpa only [conjTranspose_eq_transpose_of_trivial, hUnorm] using l2_opNorm_conjTranspose U
  have hVtnorm : ‖Vᵀ‖ = 1 := by
    simpa only [conjTranspose_eq_transpose_of_trivial, hVnorm] using l2_opNorm_conjTranspose V
  have hnorm_eq : ‖U * diagonal d * Vᵀ‖ = ‖d‖ := by
    apply le_antisymm
    · calc
        ‖U * diagonal d * Vᵀ‖ ≤ ‖U * diagonal d‖ * ‖Vᵀ‖ := l2_opNorm_mul _ _
        _ ≤ (‖U‖ * ‖diagonal d‖) * ‖Vᵀ‖ := by gcongr; exact l2_opNorm_mul _ _
        _ = ‖d‖ := by rw [hUnorm, hVtnorm, one_mul, mul_one, l2_opNorm_diagonal]
    · have hrec : Uᵀ * (U * diagonal d * Vᵀ) * V = diagonal d := by
        calc
          Uᵀ * (U * diagonal d * Vᵀ) * V = (Uᵀ * U) * diagonal d * (Vᵀ * V) := by
            simp only [Matrix.mul_assoc]
          _ = diagonal d := by rw [hU, hV, Matrix.one_mul, Matrix.mul_one]
      calc
        ‖d‖ = ‖diagonal d‖ := (l2_opNorm_diagonal d).symm
        _ = ‖Uᵀ * (U * diagonal d * Vᵀ) * V‖ := congrArg norm hrec.symm
        _ ≤ ‖Uᵀ * (U * diagonal d * Vᵀ)‖ * ‖V‖ := l2_opNorm_mul _ _
        _ ≤ (‖Uᵀ‖ * ‖U * diagonal d * Vᵀ‖) * ‖V‖ := by
          gcongr
          exact l2_opNorm_mul _ _
        _ = ‖U * diagonal d * Vᵀ‖ := by rw [hUtnorm, hVnorm, one_mul, mul_one]
  rw [hnorm_eq]
  obtain ⟨i₀, -, hi₀⟩ :=
    Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i : Fin r => ‖d i‖₊)
  refine ⟨⟨i₀, ?_⟩, ?_⟩
  · rw [Pi.norm_def, ← Finset.sup'_eq_sup Finset.univ_nonempty, hi₀, coe_nnNorm,
      Real.norm_eq_abs]
  · rintro _ ⟨i, rfl⟩
    simpa only [Real.norm_eq_abs] using norm_le_pi_norm d i

open scoped Matrix.Norms.L2Operator in
/-- On a positive-rank compact SVD, the spectral error after finitely many odd steps is the
largest of the scalar errors. The diagonal iterate itself is given by
`oddPolarPolynomialEval_iterate_factorization`, which also applies to signed diagonal data. -/
public theorem oddPolarPolynomialEval_iterate_error (q : Polynomial ℝ) (k : ℕ)
    (X : Matrix (Fin m) (Fin n) ℝ) (U : Matrix (Fin m) (Fin r) ℝ)
    (V : Matrix (Fin n) (Fin r) ℝ) (s : Fin r → ℝ) (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1)
    (hX : X = U * diagonal s * Vᵀ) (hs : ∀ i, 0 < s i) (hr : 0 < r) :
    let Y := (oddPolarPolynomialEval q)^[k] X
    let sₖ := fun i => (oddPolarScalarEval q)^[k] (s i)
    IsGreatest (range fun i => |1 - sₖ i|) ‖X.polarFactor - Y‖ := by
  intro Y sₖ
  have hpolar : X.polarFactor = U * Vᵀ := by
    rw [hX]
    exact polarFactor_eq_compact_svd U V s hU hV hs
  have hY : Y = U * diagonal sₖ * Vᵀ := by
    simp only [Y, sₖ, hX]
    exact oddPolarPolynomialEval_iterate_factorization q U V s hU hV k
  have hdiff : X.polarFactor - Y = U * diagonal (fun i => 1 - sₖ i) * Vᵀ := by
    rw [hpolar, hY, show U * Vᵀ = U * diagonal (fun _ : Fin r => (1 : ℝ)) * Vᵀ by
      simp only [diagonal_one, Matrix.mul_one], ← Matrix.sub_mul, ← Matrix.mul_sub,
      ← diagonal_sub]
  rw [hdiff]
  exact l2_opNorm_thin_diagonal U V (fun i => 1 - sₖ i) hU hV hr

open scoped Matrix.Norms.L2Operator in
/-- Let $m,n\ge 1$ be integers and $0<l\le u$. Among real $m\times n$ matrices whose full
list of $\min(m,n)$ singular values lies in $[l,u]$, the largest spectral-norm distance
between the canonical polar factor and the odd action $p(X)=Xq(X^{\mathsf T}X)$ is
$\max_{x\in[l,u]}|1-xq(x^2)|$, and both maxima are attained. See *The Polar Express*,
arXiv:2505.16932v5, equations (3)–(6) and Appendix E, for the worst-case reduction. A
rectangular diagonal matrix with every singular value equal to a scalar maximizer attains the
matrix maximum. -/
public theorem oddPolarPolynomialEval_worst_case (q : Polynomial ℝ)
    (hm : 0 < m) (hn : 0 < n) {l u : ℝ} (hl : 0 < l) (hlu : l ≤ u) :
    let admissible : Set (Matrix (Fin m) (Fin n) ℝ) := {X |
      ∃ (U : Matrix (Fin m) (Fin (min m n)) ℝ) (V : Matrix (Fin n) (Fin (min m n)) ℝ)
        (s : Fin (min m n) → ℝ), Uᵀ * U = 1 ∧ Vᵀ * V = 1 ∧
        X = U * diagonal s * Vᵀ ∧ ∀ i, s i ∈ Icc l u}
    ∃ e : ℝ,
      IsGreatest ((fun X => ‖X.polarFactor - oddPolarPolynomialEval q X‖) '' admissible) e ∧
      IsGreatest ((fun x => |1 - oddPolarScalarEval q x|) '' Icc l u) e := by
  intro admissible
  let f : ℝ → ℝ := fun x => |1 - oddPolarScalarEval q x|
  have hf_cont : Continuous f := by
    have hscalar : Continuous (oddPolarScalarEval q) :=
      continuous_id.mul ((Polynomial.continuous q).comp (continuous_id.pow 2))
    exact (continuous_const.sub hscalar).abs
  obtain ⟨x₀, hx₀_mem, hx₀_max⟩ :=
    isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hlu) hf_cont.continuousOn
  have hscalar_max : IsGreatest (f '' Icc l u) (f x₀) :=
    ⟨⟨x₀, hx₀_mem, rfl⟩, by rintro _ ⟨x, hx, rfl⟩; exact hx₀_max hx⟩
  have hmin_pos : 0 < min m n := Nat.lt_min.mpr ⟨hm, hn⟩
  let U₀ : Matrix (Fin m) (Fin (min m n)) ℝ := of fun i j => if i.val = j.val then 1 else 0
  let V₀ : Matrix (Fin n) (Fin (min m n)) ℝ := of fun i j => if i.val = j.val then 1 else 0
  have hU₀ : U₀ᵀ * U₀ = 1 := by
    ext i j
    simp only [U₀, Matrix.mul_apply, transpose_apply, of_apply]
    have hi : i.val < m := lt_of_lt_of_le i.isLt (Nat.min_le_left m n)
    rw [Finset.sum_eq_single (⟨i.val, hi⟩ : Fin m)]
    · by_cases hij : i = j
      · subst j; simp
      · have hval : i.val ≠ j.val := fun h => hij (Fin.ext h)
        simp [hij, hval]
    · intro k _ hk
      have hki : k.val ≠ i.val := fun h => hk (Fin.ext h)
      simp [hki]
    · simp
  have hV₀ : V₀ᵀ * V₀ = 1 := by
    ext i j
    simp only [V₀, Matrix.mul_apply, transpose_apply, of_apply]
    have hi : i.val < n := lt_of_lt_of_le i.isLt (Nat.min_le_right m n)
    rw [Finset.sum_eq_single (⟨i.val, hi⟩ : Fin n)]
    · by_cases hij : i = j
      · subst j; simp
      · have hval : i.val ≠ j.val := fun h => hij (Fin.ext h)
        simp [hij, hval]
    · intro k _ hk
      have hki : k.val ≠ i.val := fun h => hk (Fin.ext h)
      simp [hki]
    · simp
  let X₀ : Matrix (Fin m) (Fin n) ℝ := U₀ * diagonal (fun _ => x₀) * V₀ᵀ
  have hX₀_adm : X₀ ∈ admissible :=
    ⟨U₀, V₀, fun _ => x₀, hU₀, hV₀, rfl, fun _ => hx₀_mem⟩
  have hX₀_err : ‖X₀.polarFactor - oddPolarPolynomialEval q X₀‖ = f x₀ := by
    have hgre :=
      oddPolarPolynomialEval_iterate_error q 1 X₀ U₀ V₀ (fun _ => x₀) hU₀ hV₀ rfl
        (fun _ => lt_of_lt_of_le hl hx₀_mem.1) hmin_pos
    simp only [iterate_one] at hgre
    obtain ⟨i, hi⟩ := hgre.1
    exact hi.symm
  refine ⟨f x₀, ⟨⟨X₀, hX₀_adm, hX₀_err⟩, ?_⟩, hscalar_max⟩
  rintro _ ⟨X, ⟨U, V, s, hU, hV, hX, hs⟩, rfl⟩
  have hgre := oddPolarPolynomialEval_iterate_error q 1 X U V s hU hV hX
    (fun i => lt_of_lt_of_le hl (hs i).1) hmin_pos
  simp only [iterate_one] at hgre
  obtain ⟨i, hi⟩ := hgre.1
  dsimp only
  rw [← hi]
  exact hx₀_max (hs i)

private lemma polarClassicalQuintic_scalar (x : ℝ) :
    oddPolarScalarEval polarClassicalQuintic x = (15 * x - 10 * x ^ 3 + 3 * x ^ 5) / 8 := by
  simp only [oddPolarScalarEval, polarClassicalQuintic, eval_add, eval_C, eval_monomial, pow_one]
  ring

private lemma polarClassicalQuintic_scalar_sub (x : ℝ) :
    oddPolarScalarEval polarClassicalQuintic x - x =
      x * (1 - x ^ 2) * (7 - 3 * x ^ 2) / 8 := by
  rw [polarClassicalQuintic_scalar]
  ring

private lemma one_sub_polarClassicalQuintic_scalar (x : ℝ) :
    1 - oddPolarScalarEval polarClassicalQuintic x =
      (1 - x) ^ 3 * (8 + 9 * x + 3 * x ^ 2) / 8 := by
  rw [polarClassicalQuintic_scalar]
  ring

private lemma polarClassicalQuintic_scalar_tendsto (x : ℝ) (hx : x ∈ Ioc 0 1) :
    Tendsto (fun k : ℕ => (oddPolarScalarEval polarClassicalQuintic)^[k] x) atTop (𝓝 1) := by
  let p := oddPolarScalarEval polarClassicalQuintic
  have hstep : ∀ y ∈ Ioc (0 : ℝ) 1, p y ∈ Ioc 0 1 ∧ y ≤ p y := by
    intro y hy
    have hy0 : 0 < y := hy.1
    have hdiff : 0 ≤ p y - y := by
      rw [polarClassicalQuintic_scalar_sub]
      have h1 : 0 ≤ 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
      have h2 : 0 ≤ 7 - 3 * y ^ 2 := by nlinarith [hy.1, hy.2]
      positivity
    have hle1 : 0 ≤ 1 - p y := by
      rw [one_sub_polarClassicalQuintic_scalar]
      have h1 : 0 ≤ 1 - y := sub_nonneg.mpr hy.2
      have h2 : 0 ≤ 8 + 9 * y + 3 * y ^ 2 := by positivity
      positivity
    exact ⟨⟨lt_of_lt_of_le hy.1 (sub_nonneg.mp hdiff), sub_nonneg.mp hle1⟩,
      sub_nonneg.mp hdiff⟩
  have hmem (k : ℕ) : p^[k] x ∈ Ioc 0 1 := by
    induction k with
    | zero => exact hx
    | succ k ih =>
      rw [iterate_succ_apply']
      exact (hstep _ ih).1
  have hmono : Monotone (fun k : ℕ => p^[k] x) := by
    apply monotone_nat_of_le_succ
    intro k
    rw [iterate_succ_apply']
    exact (hstep _ (hmem k)).2
  have hbdd : BddAbove (range fun k : ℕ => p^[k] x) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨k, rfl⟩
    exact (hmem k).2
  let l : ℝ := ⨆ k : ℕ, p^[k] x
  have ht : Tendsto (fun k : ℕ => p^[k] x) atTop (𝓝 l) := tendsto_atTop_ciSup hmono hbdd
  have hlpos : 0 < l := hx.1.trans_le (by simpa using hmono.ge_of_tendsto ht 0)
  have hlle : l ≤ 1 := le_of_tendsto ht (Eventually.of_forall fun k => (hmem k).2)
  have hc : Continuous p :=
    continuous_id.mul ((Polynomial.continuous polarClassicalQuintic).comp (continuous_id.pow 2))
  have hfixed : p l = l := isFixedPt_of_tendsto_iterate ht hc.continuousAt
  have hl : l = 1 := by
    by_contra hne
    have hlt : l < 1 := lt_of_le_of_ne hlle hne
    have hpos : 0 < p l - l := by
      rw [polarClassicalQuintic_scalar_sub]
      have h1 : 0 < 1 - l ^ 2 := by nlinarith
      have h2 : 0 < 7 - 3 * l ^ 2 := by nlinarith
      positivity
    linarith [hfixed]
  simpa only [hl] using ht

/-- With $p(x)=(15x-10x^3+3x^5)/8$, iterating the classical quintic on a compact SVD with
positive singular values in $(0,1]$ converges to the canonical polar factor. See *The Polar
Express*, arXiv:2505.16932v5, §1.2, for the polynomial. Monotone convergence on $(0,1]$
follows from $p(x)-x=x(1-x^2)(7-3x^2)/8$ and $p'(x)=15(1-x^2)^2/8$. -/
public theorem tendsto_polarClassicalQuintic_iterate (X : Matrix (Fin m) (Fin n) ℝ)
    (U : Matrix (Fin m) (Fin r) ℝ) (V : Matrix (Fin n) (Fin r) ℝ) (s : Fin r → ℝ)
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (hX : X = U * diagonal s * Vᵀ)
    (hs : ∀ i, s i ∈ Ioc 0 1) :
    Tendsto (fun k : ℕ => (oddPolarPolynomialEval polarClassicalQuintic)^[k] X) atTop
      (𝓝 X.polarFactor) := by
  rw [hX, polarFactor_eq_compact_svd U V s hU hV (fun i => (hs i).1)]
  have ht : Tendsto (fun k : ℕ => fun i =>
      (oddPolarScalarEval polarClassicalQuintic)^[k] (s i))
      atTop (𝓝 (fun _ : Fin r => (1 : ℝ))) :=
    tendsto_pi_nhds.mpr fun i => polarClassicalQuintic_scalar_tendsto (s i) (hs i)
  have hc : Continuous (fun d : Fin r → ℝ => U * diagonal d * Vᵀ) :=
    (continuous_const.matrix_mul continuous_id.matrix_diagonal).matrix_mul continuous_const
  simpa only [Function.comp_def, diagonal_one, Matrix.mul_one,
    oddPolarPolynomialEval_iterate_factorization polarClassicalQuintic U V s hU hV] using
    (hc.tendsto _).comp ht

private lemma polarNewtonSchulzScalar_iterate_neg (k : ℕ) (x : ℝ) :
    (polarNewtonSchulzScalar^[k]) (-x) = -(polarNewtonSchulzScalar^[k]) x := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply', iterate_succ_apply', ih, polarNewtonSchulzScalar_neg]

/-- The interval $(0,\sqrt 3)$ is sufficient, not necessary, for the scalar cubic iteration
to converge to $1$. An initial $x>\sqrt 3$ with $x^3-3x-4=0$ maps to $-2$ and then to $1$.
In contrast, $9/5$ maps to $-27/125$ and converges to $-1$, by oddness and the positive basin.
Both examples follow from the scalar Newton–Schulz formula. -/
public theorem polarNewtonSchulzScalar_outside_basin :
    (∃ x : ℝ, Real.sqrt 3 < x ∧ x ^ 3 - 3 * x - 4 = 0 ∧
      polarNewtonSchulzScalar x = -2 ∧ (polarNewtonSchulzScalar^[2]) x = 1) ∧
    Tendsto (fun k : ℕ => (polarNewtonSchulzScalar^[k]) (9 / 5)) atTop (𝓝 (-1 : ℝ)) := by
  constructor
  · let g : ℝ → ℝ := fun x => x ^ 3 - 3 * x - 4
    have hg_cont : ContinuousOn g (Icc 2 3) :=
      (((continuous_id.pow 3).sub (continuous_const.mul continuous_id)).sub
        continuous_const).continuousOn
    have h0 : (0 : ℝ) ∈ Icc (g 2) (g 3) := by
      simp only [g, mem_Icc]
      constructor <;> norm_num
    obtain ⟨x, hx_mem, hx_root⟩ :=
      intermediate_value_Icc (by norm_num : (2 : ℝ) ≤ 3) hg_cont h0
    have hsqrt : Real.sqrt 3 < 2 :=
      (Real.sqrt_lt' (by norm_num : (0 : ℝ) < 2)).mpr (by norm_num)
    have hfx : polarNewtonSchulzScalar x = -2 := by
      rw [polarNewtonSchulzScalar]
      linarith [show x ^ 3 - 3 * x - 4 = 0 from hx_root]
    have hffx : (polarNewtonSchulzScalar^[2]) x = 1 := by
      rw [iterate_succ_apply', iterate_one, hfx, polarNewtonSchulzScalar]
      norm_num
    exact ⟨x, lt_of_lt_of_le hsqrt hx_mem.1, hx_root, hfx, hffx⟩
  · have hstep : polarNewtonSchulzScalar (9 / 5) = -(27 / 125 : ℝ) := by
      rw [polarNewtonSchulzScalar]
      norm_num
    have ht_pos :
        Tendsto (fun k : ℕ => (polarNewtonSchulzScalar^[k]) (27 / 125)) atTop (𝓝 1) :=
      polarNewtonSchulzScalar_tendsto_of_mem_Ioc (27 / 125) ⟨by norm_num, by norm_num⟩
    have ht_neg : Tendsto (fun k : ℕ => (polarNewtonSchulzScalar^[k]) (-(27 / 125 : ℝ)))
        atTop (𝓝 (-1 : ℝ)) := by
      simpa only [polarNewtonSchulzScalar_iterate_neg] using ht_pos.neg
    apply (tendsto_add_atTop_iff_nat 1).mp
    simpa only [Nat.add_comm, iterate_succ_apply, hstep] using ht_neg

end Matrix
