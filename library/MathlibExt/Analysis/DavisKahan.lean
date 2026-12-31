/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Mathlib.Analysis.Matrix.Hermitian
public import Mathlib.Analysis.Matrix.Normed
import MathlibExt.Analysis.Matrix.DavisKahan
import Mathlib.Analysis.InnerProductSpace.Trace


/-!
# Davis–Kahan bounds with a population eigengap

`MathlibExt.Analysis.DavisKahan.davis_kahan_sin_theta_population_gap` proves
Frobenius bounds for principal angles and orthogonal alignment of selected real
orthonormal eigenframes. The gap uses only the population eigenvalues. The theorem
also gives exact full-space alignment and sharpness of both constants.

## Main results

- `MathlibExt.Analysis.DavisKahan.davis_kahan_sin_theta_population_gap`

## References

Source: Y. Yu, T. Wang and R. J. Samworth, A useful variant of the Davis–Kahan
theorem for statisticians, _Biometrika_ 102 (2015), 315–323,
DOI 10.1093/biomet/asv008; preprint arXiv:1405.0680v1 (2014), Theorem 2, Corollary 3,
and the sharpness example in Section 2.
-/

public section

open Matrix
open scoped Matrix.Norms.Frobenius

namespace MathlibExt.Analysis.DavisKahan
open WithLp
private theorem extend_eigenframe {p d : ℕ} (S : Matrix (Fin p) (Fin p) ℝ)
    (hS : S.IsHermitian) (e : Fin d ↪ Fin p)
    (V : Matrix (Fin p) (Fin d) ℝ) (hV : Vᵀ * V = 1)
    (heig : ∀ j : Fin d, S *ᵥ (fun i => V i j) =
      (Matrix.isSymmetric_toEuclideanLin_iff.mpr hS).eigenvalues
        finrank_euclideanSpace_fin (e j) • (fun i => V i j)) :
    ∃ P : Matrix.orthogonalGroup (Fin p) ℝ,
      (P : Matrix (Fin p) (Fin p) ℝ).submatrix id e = V ∧
      S * (P : Matrix (Fin p) (Fin p) ℝ) =
        (P : Matrix (Fin p) (Fin p) ℝ) * Matrix.diagonal
          ((Matrix.isSymmetric_toEuclideanLin_iff.mpr hS).eigenvalues
            finrank_euclideanSpace_fin) := by
  classical
  let T := S.toEuclideanLin
  have hT : T.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hS
  let ev := hT.eigenvalues finrank_euclideanSpace_fin
  let w (j : Fin d) : EuclideanSpace ℝ (Fin p) := toLp 2 (fun i => V i j)
  have hw : Orthonormal ℝ w := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [real_inner_comm]
    exact congrFun (congrFun hV i) j
  have heigw (j : Fin d) : T (w j) = ev (e j) • w j := PiLp.ext fun i => congrFun (heig j) i
  -- In each eigenspace, extend the given columns to an orthonormal basis.
  let v (μ : ℝ) (i : {i : Fin p // ev i = μ}) : Module.End.eigenspace T μ :=
    if hi : i.val ∈ Set.range e then
      ⟨w hi.choose, by
        rw [Module.End.mem_eigenspace_iff, heigw, hi.choose_spec, i.property]⟩
    else 0
  have hvon (μ : ℝ) : Orthonormal ℝ
      (({i : {i : Fin p // ev i = μ} | i.val ∈ Set.range e}).domRestrict (v μ)) := by
    rw [← (Module.End.eigenspace T μ).subtypeₗᵢ.orthonormal_comp_iff]
    convert hw.comp (fun i : {i : {i : Fin p // ev i = μ} | i.val ∈ Set.range e} =>
      i.property.choose) fun i k hik => ?_ using 1
    · funext i
      exact congrArg Subtype.val (dite_eq_left (show i.val.val ∈ Set.range e from i.property))
    · apply Subtype.ext
      apply Subtype.ext
      rw [← i.property.choose_spec, ← k.property.choose_spec]
      exact congrArg e hik
  choose b hb using fun μ => (hvon μ).exists_orthonormalBasis_extension_of_card_eq <| by
    rw [Fintype.card_subtype]
    exact (hT.card_filter_eigenvalues_eq finrank_euclideanSpace_fin μ).symm
  let u (i : Fin p) : EuclideanSpace ℝ (Fin p) := b (ev i) ⟨i, rfl⟩
  have hu : Orthonormal ℝ u :=
    (hT.orthogonalFamily_eigenspaces.orthonormal_sigma_orthonormal fun μ => (b μ).orthonormal).comp
      (fun i => ⟨ev i, i, rfl⟩) fun _ _ hij =>
        congrArg (fun x : Σ μ, {i : Fin p // ev i = μ} => x.2.val) hij
  have hP : (Matrix.of fun i j => u j i)ᵀ * (Matrix.of fun i j => u j i) = 1 := by
    ext i j
    exact (real_inner_comm _ _).trans (orthonormal_iff_ite.mp hu i j)
  refine ⟨⟨_, (Matrix.mem_orthogonalGroup_iff' (Fin p) ℝ).mpr hP⟩, ?_, ?_⟩
  · ext i j
    have hr : e j ∈ Set.range e := ⟨j, rfl⟩
    have h : u (e j) = w j := by
      simp only [u]
      rw [hb (ev (e j)) ⟨e j, rfl⟩ hr]
      simp only [v]
      rw [dite_eq_left hr]
      exact congrArg w (e.injective hr.choose_spec)
    exact congrArg (fun x : EuclideanSpace ℝ (Fin p) => x i) h
  · ext i j
    have h := Module.End.mem_eigenspace_iff.mp (b (ev j) ⟨j, rfl⟩).property
    rw [Matrix.mul_diagonal, mul_comm]
    exact congrArg (fun x : EuclideanSpace ℝ (Fin p) => x i) h
private theorem alignment_constant : (2 : ℝ) ^ (3 / 2 : ℝ) = 2 * Real.sqrt 2 := by
  rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
    Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one, ← Real.sqrt_eq_rpow]
private theorem full_space_zero {p d : ℕ} (hdp : d = p) (V Vhat : Matrix (Fin p) (Fin d) ℝ)
    (hV : Vᵀ * V = 1) (hVhat : Vhatᵀ * Vhat = 1) :
    Matrix.sinPrincipalAnglesNorm V Vhat = 0 ∧
      ∃ O : Matrix (Fin d) (Fin d) ℝ, O ∈ Matrix.orthogonalGroup (Fin d) ℝ ∧
        ‖Vhat * O - V‖ = 0 := by
  subst hdp
  have h := Matrix.sinPrincipalAnglesNorm_sq_eq_sum_compl
    ⟨V, (Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ).mpr hV⟩ (Function.Embedding.refl _) Vhat hVhat
  refine ⟨pow_eq_zero_iff two_ne_zero |>.mp (h.trans (by simp)), Vhatᵀ * V, ?_, ?_⟩
  · rw [Matrix.mem_orthogonalGroup_iff', Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.mul_assoc, ← Matrix.mul_assoc Vhat, mul_eq_one_comm.mp hVhat, Matrix.one_mul, hV]
  · rw [← Matrix.mul_assoc, mul_eq_one_comm.mp hVhat, Matrix.one_mul, sub_self, norm_zero]
private def sharp_population : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, -1]
private def sharp_frame : Matrix (Fin 2) (Fin 1) ℝ := fun i _ => if i = 0 then 1 else 0
private def sharp_perturbed_frame : Matrix (Fin 2) (Fin 1) ℝ :=
  fun i _ => if i = 1 then 1 else 0
private theorem sharp_eigenvalues :
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr
      (Matrix.isHermitian_diagonal (![1, -1] : Fin 2 → ℝ))).eigenvalues
        finrank_euclideanSpace_fin = ![1, -1] := by
  let hS := Matrix.isSymmetric_toEuclideanLin_iff.mpr
    (Matrix.isHermitian_diagonal (![1, -1] : Fin 2 → ℝ))
  let ev := hS.eigenvalues finrank_euclideanSpace_fin
  have ht := LinearMap.IsSymmetric.trace_eq_sum_eigenvalues finrank_euclideanSpace_fin hS
  have hd := hS.det_eq_prod_eigenvalues finrank_euclideanSpace_fin
  have htrace : LinearMap.trace ℝ _ sharp_population.toEuclideanLin = 0 := by
    rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.trace_toLin_eq]
    norm_num [sharp_population, Matrix.trace, Fin.sum_univ_two]
  have hdet : sharp_population.toEuclideanLin.det = -1 := by
    rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis,
      Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.toMatrix_toLin]
    norm_num [sharp_population, Matrix.det_fin_two]
  change LinearMap.trace ℝ _ sharp_population.toEuclideanLin = ∑ i, ev i at ht
  change sharp_population.toEuclideanLin.det = ∏ i, ev i at hd
  rw [htrace, Fin.sum_univ_two] at ht
  rw [hdet, Fin.prod_univ_two] at hd
  have hord : ev 1 ≤ ev 0 := hS.eigenvalues_antitone _ (by decide)
  have hzero : ev 0 = 1 := by nlinarith
  have hone : ev 1 = -1 := by linarith
  change ev = ![1, -1]
  funext i
  fin_cases i
  · exact hzero
  · exact hone
private theorem sharp_zero_eigenvalues :
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr
      (Matrix.isHermitian_zero : (0 : Matrix (Fin 2) (Fin 2) ℝ).IsHermitian)).eigenvalues
        finrank_euclideanSpace_fin = fun _ => 0 := by
  let hS := Matrix.isSymmetric_toEuclideanLin_iff.mpr
    (Matrix.isHermitian_zero : (0 : Matrix (Fin 2) (Fin 2) ℝ).IsHermitian)
  funext i
  have h := hS.apply_eigenvectorBasis finrank_euclideanSpace_fin i
  have hn := (hS.eigenvectorBasis finrank_euclideanSpace_fin).orthonormal.norm_eq_one i
  have hnorm : ‖(hS.eigenvalues finrank_euclideanSpace_fin i : ℝ) •
      hS.eigenvectorBasis finrank_euclideanSpace_fin i‖ = 0 := by
    simpa only [map_zero, LinearMap.zero_apply, norm_zero,
      ← RCLike.real_smul_eq_coe_smul (K := ℝ)] using (congrArg norm h).symm
  rw [norm_smul, hn, mul_one] at hnorm
  exact norm_eq_zero.mp hnorm
private theorem sharp_gram : sharp_frameᵀ * sharp_frame = 1 ∧
    sharp_perturbed_frameᵀ * sharp_perturbed_frame = 1 ∧
    sharp_perturbed_frameᵀ * sharp_frame = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [sharp_frame, sharp_perturbed_frame, Matrix.mul_apply, Fin.sum_univ_two]
private theorem sharp_sine :
    Matrix.sinPrincipalAnglesNorm sharp_frame sharp_perturbed_frame = 1 := by
  unfold Matrix.sinPrincipalAnglesNorm
  rw [sharp_gram.2.2, map_zero, LinearMap.singularValues_zero]
  norm_num [Matrix.frobenius_norm_def]
private theorem sharp_operator_bound :
    ‖(Matrix.toEuclideanLin
      ((0 : Matrix (Fin 2) (Fin 2) ℝ) - sharp_population)).toContinuousLinearMap‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro x
  rw [one_mul]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  norm_num [Matrix.toLpLin_apply, sharp_population, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two, PiLp.toLp_apply, Matrix.diagonal_apply]
private theorem sharp_alignment (O : Matrix (Fin 1) (Fin 1) ℝ)
    (hO : O ∈ Matrix.orthogonalGroup (Fin 1) ℝ) :
    ‖sharp_perturbed_frame * O - sharp_frame‖ = Real.sqrt 2 := by
  have h := congrFun (congrFun ((Matrix.mem_orthogonalGroup_iff' (Fin 1) ℝ).mp hO) 0) 0
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_one, Matrix.one_apply_eq,
    ← pow_two] at h
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
  norm_num [Fin.sum_univ_two, Matrix.mul_apply, sharp_perturbed_frame, sharp_frame, h]
private theorem sharp_eigenframe (j : Fin 1) : sharp_population *ᵥ (fun i => sharp_frame i j) =
    (![1, -1] : Fin 2 → ℝ) ⟨1 - 1 + j.val, by omega⟩ • (fun i => sharp_frame i j) := by
  fin_cases j
  ext i
  fin_cases i <;> norm_num [sharp_population, sharp_frame, Matrix.mulVec,
    dotProduct, Fin.sum_univ_two, Matrix.diagonal_apply]
private theorem sharp_violation {C x : ℝ} (hx : 0 < x) (hC : C < 2 * x) :
    C * min (√((1 : ℕ) : ℝ) *
      ‖(Matrix.toEuclideanLin
        ((0 : Matrix (Fin 2) (Fin 2) ℝ) - sharp_population)).toContinuousLinearMap‖)
      ‖(0 : Matrix (Fin 2) (Fin 2) ℝ) - sharp_population‖ / 2 < x := by
  generalize hm : min (_ : ℝ) _ = m
  have h0 : 0 ≤ m := hm ▸ by positivity
  have h1 : m ≤ 1 := hm ▸ (min_le_left _ _).trans (by simpa using sharp_operator_bound)
  rw [div_lt_iff₀ two_pos]
  rcases h1.lt_or_eq with h1 | rfl
  · nlinarith [mul_pos hx (sub_pos.mpr h1), mul_nonneg (sub_pos.mpr hC).le h0]
  · linarith
-- The sharpness clauses keep the frozen statement's names for hypotheses they do not use.
set_option linter.unusedVariables false in
/--
**Davis–Kahan sin θ theorem with a population eigengap.** Let $S$ and $\hat S$ be real
symmetric $p \times p$ matrices with eigenvalues $\lambda_0 \ge \dots \ge \lambda_{p-1}$ and
$\hat\lambda_0 \ge \dots \ge \hat\lambda_{p-1}$ in decreasing order. Fix $1 \le r \le s \le p$
and put $d = s - r + 1$. Let $\delta > 0$ be at most the one-sided eigengaps of $S$, that is,
$\delta \le \lambda_{r-2} - \lambda_{r-1}$ when $1 < r$ and
$\delta \le \lambda_{s-1} - \lambda_s$ when $s < p$ (the missing side contributes $+\infty$
when $r = 1$ or $s = p$). In particular, take
$\delta = \min(\lambda_{r-2} - \lambda_{r-1}, \lambda_{s-1} - \lambda_s)$ when $1 < r$ and
$s < p$, $\delta = \lambda_{s-1} - \lambda_s$ when $r = 1$ and $s < p$ (left hypothesis
vacuous), and $\delta = \lambda_{r-2} - \lambda_{r-1}$ when $1 < r$ and $s = p$ (right
hypothesis vacuous); when $r = 1$ and $s = p$ both hypotheses are vacuous, the page's gap
is $+\infty$, and the explicit zero bounds below give the page's right-hand-side-zero
conclusions. Let $V$ and $\hat V$ be real $p \times d$ matrices with orthonormal columns
such that, for each $j = 0, \dots, d - 1$, column $j$ of $V$ (resp. $\hat V$), counting
columns from $0$, is an eigenvector of $S$ (resp. $\hat S$) for the eigenvalue
$\lambda_{r-1+j}$ (resp. $\hat\lambda_{r-1+j}$). Write $\sigma_0 \ge \dots \ge \sigma_{d-1}$
for the singular values of $\hat V^{\top} V$, $\theta_i = \arccos \sigma_i$ for the principal
angles, and $\sin\Theta(\hat V, V)$ for the diagonal matrix with entries $\sin \theta_i$.
Then, with $\lVert \cdot \rVert$ the Frobenius norm on matrices and
$\lVert \hat S - S \rVert_{\mathrm{op}}$ the operator norm of $\hat S - S$ with respect to
the Euclidean norm on $\mathbb{R}^p$,

$$
\lVert \sin\Theta(\hat V, V) \rVert \le 2
\min(\sqrt{d} \lVert \hat S - S \rVert_{\mathrm{op}}, \lVert \hat S - S \rVert) / \delta,
$$

and there is an orthogonal $d \times d$ matrix $O$ with

$$
\lVert \hat V O - V \rVert \le 2^{3/2}
\min(\sqrt{d} \lVert \hat S - S \rVert_{\mathrm{op}}, \lVert \hat S - S \rVert) / \delta.
$$

When $r = 1$ and $s = p$ (so $d = p$), $\lVert \sin\Theta(\hat V, V) \rVert = 0$ and there is
orthogonal $O$ with $\lVert \hat V O - V \rVert = 0$, the page's infinite-gap zero bounds
(equal to $\le 0$ since norms are nonnegative). For a single eigenvector, $r = s = j$ and
$d = 1$, the column index is $r - 1 + 0 = j - 1$, $\sin\Theta$ is the $1 \times 1$ diagonal
with entry $\sin(\arccos \sigma_0)$ whose Frobenius norm is
$\lvert \sin(\arccos \sigma_0) \rvert = \sin(\arccos \sigma_0)$ (as
$\sin(\arccos \sigma) = \sqrt{1 - \sigma^2} \ge 0$), and

$$
\min(\sqrt{1} \lVert \hat S - S \rVert_{\mathrm{op}}, \lVert \hat S - S \rVert)
= \lVert \hat S - S \rVert_{\mathrm{op}}
$$

since $\sqrt{1} = 1$ and the operator norm is at most the Frobenius norm. Hence the first bound
is Corollary 3: when $1 < j < p$,

$$
\sin\theta \le 2 \lVert \hat S - S \rVert_{\mathrm{op}}
/ \min(\lambda_{j-2} - \lambda_{j-1}, \lambda_{j-1} - \lambda_j);
$$

when $j = 1 < p$, only the right gap applies and
$\sin\theta \le 2 \lVert \hat S - S \rVert_{\mathrm{op}} / (\lambda_0 - \lambda_1)$; and when
$1 < j = p$, only the left gap applies and
$\sin\theta \le 2 \lVert \hat S - S \rVert_{\mathrm{op}} / (\lambda_{p-2} - \lambda_{p-1})$.
Both constants $2$ and $2^{3/2}$ are sharp: every $C < 2$ (resp. $C < 2^{3/2}$)
admits admissible data as above violating the corresponding bound with $C$ in place of
the constant, with the alignment bound failing for every orthogonal $O$.

Only the eigenvalues of $S$ enter the gap condition. The singular values $\sigma_i$ of
$\hat V^{\top} V$ satisfy $0 \le \sigma_i \le 1$ by the orthonormality hypotheses. Over
$\mathbb{R}$, the Hermitian hypothesis is symmetry of the matrix.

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
    (hgap_left : ∀ _ : 1 < r, δ ≤
      ev ⟨r - 2, Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.lt_of_lt_of_le
        Nat.zero_lt_one hr) Nat.zero_lt_two) (Nat.le_trans hrs hsp)⟩ -
      ev ⟨r - 1, Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.lt_of_lt_of_le
        Nat.zero_lt_one hr) Nat.zero_lt_one) (Nat.le_trans hrs hsp)⟩)
    (hgap_right : ∀ (hlt : s < p), δ ≤
      ev ⟨s - 1, Nat.lt_of_le_of_lt (Nat.sub_le s 1) hlt⟩ - ev ⟨s, hlt⟩)
    (V Vhat : Matrix (Fin p) (Fin d) ℝ)
    (hV : Vᵀ * V = 1) (hVhat : Vhatᵀ * Vhat = 1)
    (heigV : ∀ j : Fin d, S *ᵥ (fun i => V i j) =
      ev ⟨r - 1 + j.val,
        Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.lt_of_lt_of_eq j.isLt hd) (r - 1))
        (Nat.le_trans (Nat.le_of_eq ((Nat.add_assoc (r - 1) (s - r) 1).symm.trans
          ((Nat.add_right_comm (r - 1) (s - r) 1).trans
            ((congrArg (· + (s - r)) (Nat.sub_add_cancel hr)).trans
              (Nat.add_sub_cancel' hrs))))) hsp)⟩ • (fun i => V i j))
    (heigVhat : ∀ j : Fin d, Shat *ᵥ (fun i => Vhat i j) =
      evhat ⟨r - 1 + j.val,
        Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.lt_of_lt_of_eq j.isLt hd) (r - 1))
        (Nat.le_trans (Nat.le_of_eq ((Nat.add_assoc (r - 1) (s - r) 1).symm.trans
          ((Nat.add_right_comm (r - 1) (s - r) 1).trans
            ((congrArg (· + (s - r)) (Nat.sub_add_cancel hr)).trans
              (Nat.add_sub_cancel' hrs))))) hsp)⟩ • (fun i => Vhat i j)) :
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
        (hgap_left' : ∀ _ : 1 < r', δ' ≤
          ev' ⟨r' - 2, Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.lt_of_lt_of_le
            Nat.zero_lt_one hr') Nat.zero_lt_two) (Nat.le_trans hrs' hsp')⟩ -
          ev' ⟨r' - 1, Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.lt_of_lt_of_le
            Nat.zero_lt_one hr') Nat.zero_lt_one) (Nat.le_trans hrs' hsp')⟩)
        (hgap_right' : ∀ (hlt : s' < p'), δ' ≤
          ev' ⟨s' - 1, Nat.lt_of_le_of_lt (Nat.sub_le s' 1) hlt⟩ - ev' ⟨s', hlt⟩)
        (V' Vhat' : Matrix (Fin p') (Fin d') ℝ)
        (hV' : V'ᵀ * V' = 1) (hVhat' : Vhat'ᵀ * Vhat' = 1)
        (heigV' : ∀ j : Fin d', S' *ᵥ (fun i => V' i j) =
          ev' ⟨r' - 1 + j.val,
        Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.lt_of_lt_of_eq j.isLt hd') (r' - 1))
        (Nat.le_trans (Nat.le_of_eq ((Nat.add_assoc (r' - 1) (s' - r') 1).symm.trans
          ((Nat.add_right_comm (r' - 1) (s' - r') 1).trans
            ((congrArg (· + (s' - r')) (Nat.sub_add_cancel hr')).trans
              (Nat.add_sub_cancel' hrs'))))) hsp')⟩ • (fun i => V' i j))
        (heigVhat' : ∀ j : Fin d', Shat' *ᵥ (fun i => Vhat' i j) =
          evhat' ⟨r' - 1 + j.val,
        Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.lt_of_lt_of_eq j.isLt hd') (r' - 1))
        (Nat.le_trans (Nat.le_of_eq ((Nat.add_assoc (r' - 1) (s' - r') 1).symm.trans
          ((Nat.add_right_comm (r' - 1) (s' - r') 1).trans
            ((congrArg (· + (s' - r')) (Nat.sub_add_cancel hr')).trans
              (Nat.add_sub_cancel' hrs'))))) hsp')⟩ • (fun i => Vhat' i j)),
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
        (hgap_left' : ∀ _ : 1 < r', δ' ≤
          ev' ⟨r' - 2, Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.lt_of_lt_of_le
            Nat.zero_lt_one hr') Nat.zero_lt_two) (Nat.le_trans hrs' hsp')⟩ -
          ev' ⟨r' - 1, Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.lt_of_lt_of_le
            Nat.zero_lt_one hr') Nat.zero_lt_one) (Nat.le_trans hrs' hsp')⟩)
        (hgap_right' : ∀ (hlt : s' < p'), δ' ≤
          ev' ⟨s' - 1, Nat.lt_of_le_of_lt (Nat.sub_le s' 1) hlt⟩ - ev' ⟨s', hlt⟩)
        (V' Vhat' : Matrix (Fin p') (Fin d') ℝ)
        (hV' : V'ᵀ * V' = 1) (hVhat' : Vhat'ᵀ * Vhat' = 1)
        (heigV' : ∀ j : Fin d', S' *ᵥ (fun i => V' i j) =
          ev' ⟨r' - 1 + j.val,
        Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.lt_of_lt_of_eq j.isLt hd') (r' - 1))
        (Nat.le_trans (Nat.le_of_eq ((Nat.add_assoc (r' - 1) (s' - r') 1).symm.trans
          ((Nat.add_right_comm (r' - 1) (s' - r') 1).trans
            ((congrArg (· + (s' - r')) (Nat.sub_add_cancel hr')).trans
              (Nat.add_sub_cancel' hrs'))))) hsp')⟩ • (fun i => V' i j))
        (heigVhat' : ∀ j : Fin d', Shat' *ᵥ (fun i => Vhat' i j) =
          evhat' ⟨r' - 1 + j.val,
        Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.lt_of_lt_of_eq j.isLt hd') (r' - 1))
        (Nat.le_trans (Nat.le_of_eq ((Nat.add_assoc (r' - 1) (s' - r') 1).symm.trans
          ((Nat.add_right_comm (r' - 1) (s' - r') 1).trans
            ((congrArg (· + (s' - r')) (Nat.sub_add_cancel hr')).trans
              (Nat.add_sub_cancel' hrs'))))) hsp')⟩ • (fun i => Vhat' i j)),
        ∀ O : Matrix (Fin d') (Fin d') ℝ, O ∈ Matrix.orthogonalGroup (Fin d') ℝ →
          C * min (√(d' : ℝ) *
            ‖(Matrix.toEuclideanLin (Shat' - S')).toContinuousLinearMap‖) ‖Shat' - S'‖ / δ' <
            ‖Vhat' * O - V'‖
     := by
  subst hev hevhat
  let e : Fin d ↪ Fin p := ⟨fun j => ⟨r - 1 + j.val, by omega⟩, fun i j hij =>
    Fin.ext (Nat.add_left_cancel (congrArg Fin.val hij))⟩
  obtain ⟨P, hPV, hP⟩ := extend_eigenframe S hS e V hV heigV
  obtain ⟨Q, hQV, hQ⟩ := extend_eigenframe Shat hShat e Vhat hVhat heigVhat
  have hanti := (Matrix.isSymmetric_toEuclideanLin_iff.mpr hS).eigenvalues_antitone
    finrank_euclideanSpace_fin
  obtain ⟨hsin, O, hO⟩ := Matrix.davisKahan_sinTheta S Shat hS hShat P Q _ _ hanti
    (LinearMap.IsSymmetric.eigenvalues_antitone _ _) hP hQ e hδ fun i hi j => by
      rcases lt_or_ge i.val (r - 1) with hir | hir
      · have hg := hgap_left (by omega)
        have ha := hanti (show i ≤ ⟨r - 2, by omega⟩ from show i.val ≤ r - 2 by omega)
        have hb := hanti (show ⟨r - 1, by omega⟩ ≤ e j from Nat.le_add_right _ _)
        rw [abs_sub_comm]
        exact le_trans (by linarith) (le_abs_self _)
      · have his : s ≤ i.val := by
          by_contra his
          exact hi ⟨⟨i.val - (r - 1), by omega⟩, Fin.ext (Nat.add_sub_cancel' hir)⟩
        have hg := hgap_right (by omega)
        have ha := hanti (show e j ≤ ⟨s - 1, by omega⟩ from
          show r - 1 + j.val ≤ s - 1 by omega)
        have hb := hanti (show ⟨s, by omega⟩ ≤ i from his)
        exact le_trans (by linarith) (le_abs_self _)
  rw [hPV, hQV] at hsin hO
  refine ⟨hsin, ⟨O, O.property, by simpa only [alignment_constant, mul_assoc] using hO⟩,
    fun ⟨hrone, hspeq⟩ => full_space_zero (by omega) V Vhat hV hVhat, fun C hC => ?_,
    fun C hC => ?_⟩
  · refine ⟨2, sharp_population, 0, Matrix.isHermitian_diagonal _, Matrix.isHermitian_zero,
      ![1, -1], fun _ => 0, sharp_eigenvalues.symm, sharp_zero_eigenvalues.symm, 1, 1, 1, le_rfl,
      le_rfl, one_le_two, rfl, 2, two_pos, fun h => absurd h (lt_irrefl 1), fun _ => by norm_num,
      sharp_frame, sharp_perturbed_frame, sharp_gram.1, sharp_gram.2.1, sharp_eigenframe,
      fun j => by simp, ?_⟩
    change _ < Matrix.sinPrincipalAnglesNorm sharp_frame sharp_perturbed_frame
    rw [sharp_sine]
    exact sharp_violation one_pos (by linarith)
  · refine ⟨2, sharp_population, 0, Matrix.isHermitian_diagonal _, Matrix.isHermitian_zero,
      ![1, -1], fun _ => 0, sharp_eigenvalues.symm, sharp_zero_eigenvalues.symm, 1, 1, 1, le_rfl,
      le_rfl, one_le_two, rfl, 2, two_pos, fun h => absurd h (lt_irrefl 1), fun _ => by norm_num,
      sharp_frame, sharp_perturbed_frame, sharp_gram.1, sharp_gram.2.1, sharp_eigenframe,
      fun j => by simp, fun O hO => ?_⟩
    rw [sharp_alignment O hO]
    exact sharp_violation (Real.sqrt_pos.mpr two_pos) (alignment_constant ▸ hC)

end MathlibExt.Analysis.DavisKahan
