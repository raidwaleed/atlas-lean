/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.LinearAlgebra.Matrix.Charpoly.LinearMap
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Magnification of a thin gravitational lens -/

open Filter Metric MeasureTheory Polynomial Topology
open scoped Manifold

namespace WantedExt.Physics

section Helpers

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

private lemma matrix_charpoly_fin_two (M : Matrix (Fin 2) (Fin 2) ℝ) :
    M.charpoly = X ^ 2 - C (M 0 0 + M 1 1) * X + C (M 0 0 * M 1 1 - M 0 1 * M 1 0) := by
  rw [Matrix.charpoly, Matrix.charmatrix, Matrix.det_fin_two]
  simp only [Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply, Fin.isValue,
    ↓reduceIte, zero_ne_one, one_ne_zero, zero_sub, RingHom.mapMatrix_apply, Matrix.map_apply,
    map_sub, map_mul, map_add]
  ring

private lemma fderiv_gradient_coord {U : Set E2} (hU : IsOpen U) {ψ : E2 → ℝ}
    (hψ : ContDiffOn ℝ 2 ψ U) {θ : E2} (hθ : θ ∈ U) (i j : Fin 2) :
    fderiv ℝ (gradient ψ) θ (EuclideanSpace.single j 1) i =
      fderiv ℝ (fderiv ℝ ψ) θ (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
  have hψ_at : ContDiffAt ℝ 2 ψ θ := hψ.contDiffAt (hU.mem_nhds hθ)
  have hf_diff : DifferentiableAt ℝ (fderiv ℝ ψ) θ :=
    (hψ_at.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  let T : (E2 →L[ℝ] ℝ) →L[ℝ] E2 :=
    (InnerProductSpace.toDual ℝ E2).symm.toContinuousLinearMap
  have hgrad_eq : gradient ψ = fun x => T (fderiv ℝ ψ x) := by
    ext x; rfl
  have hfg : fderiv ℝ (gradient ψ) θ = T.comp (fderiv ℝ (fderiv ℝ ψ) θ) := by
    rw [hgrad_eq]
    exact (T.hasFDerivAt.comp θ hf_diff.hasFDerivAt).fderiv
  have hcoord : fderiv ℝ (gradient ψ) θ (EuclideanSpace.single j 1) i =
      inner ℝ (EuclideanSpace.single i 1)
        (fderiv ℝ (gradient ψ) θ (EuclideanSpace.single j 1)) := by
    rw [EuclideanSpace.inner_single_left]
    simp
  rw [hcoord, hfg, ContinuousLinearMap.comp_apply]
  have hdual : inner ℝ (EuclideanSpace.single i 1)
      (T (fderiv ℝ (fderiv ℝ ψ) θ (EuclideanSpace.single j 1))) =
      fderiv ℝ (fderiv ℝ ψ) θ (EuclideanSpace.single j 1) (EuclideanSpace.single i 1) := by
    dsimp only [T]
    rw [real_inner_comm]
    exact InnerProductSpace.toDual_symm_apply
  rw [hdual]
  have hsymm := hψ_at.isSymmSndFDerivAt (by simp)
  exact hsymm (EuclideanSpace.single j 1) (EuclideanSpace.single i 1)

private lemma det_fderiv_eq_matrix_det (L : E2 →L[ℝ] E2) (M : Matrix (Fin 2) (Fin 2) ℝ)
    (hM : ∀ i j : Fin 2, L (EuclideanSpace.single j 1) i = M i j) :
    L.det = M.det := by
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  have hmat : LinearMap.toMatrix b.toBasis b.toBasis L.toLinearMap = M := by
    ext i j
    rw [LinearMap.toMatrix_apply]
    have hbj : b.toBasis j = EuclideanSpace.single j 1 := by
      ext k; simp [b, EuclideanSpace.basisFun_apply]
    rw [hbj]
    simpa [b, EuclideanSpace.basisFun_repr] using hM i j
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix b.toBasis L.toLinearMap, hmat]

private lemma weak_lensing_bound {κ γ ε : ℝ} (hγ : 0 ≤ γ) (hsum : |κ| + γ ≤ ε) (hε : ε < 1 / 2) :
    |1 / ((1 - κ) ^ 2 - γ ^ 2) - (1 + 2 * κ)| ≤ 16 * ε ^ 2 := by
  have hκ_le : |κ| ≤ ε := by linarith
  have hγ_le : γ ≤ ε := by linarith [abs_nonneg κ]
  have hε_nonneg : 0 ≤ ε := le_trans (abs_nonneg κ) hκ_le
  have h1 : 1 / 2 < 1 - κ - γ := by linarith [le_abs_self κ]
  have h2 : 1 / 2 < 1 - κ + γ := by linarith [le_abs_self κ]
  have hd_eq : (1 - κ) ^ 2 - γ ^ 2 = (1 - κ - γ) * (1 - κ + γ) := by ring
  have hd_gt : 1 / 4 < (1 - κ) ^ 2 - γ ^ 2 := by
    rw [hd_eq]
    nlinarith
  have hd_pos : 0 < (1 - κ) ^ 2 - γ ^ 2 := by linarith
  have hdiff : 1 / ((1 - κ) ^ 2 - γ ^ 2) - (1 + 2 * κ) =
      (3 * κ ^ 2 + γ ^ 2 - 2 * κ ^ 3 + 2 * κ * γ ^ 2) / ((1 - κ) ^ 2 - γ ^ 2) := by
    field_simp [hd_pos.ne']
    ring
  rw [hdiff, abs_div, abs_of_pos hd_pos, div_le_iff₀ hd_pos]
  have hsq_sum : κ ^ 2 + γ ^ 2 ≤ ε ^ 2 := by
    have h1' : |κ| ^ 2 + γ ^ 2 ≤ (|κ| + γ) ^ 2 := by
      nlinarith [abs_nonneg κ, hγ]
    have h2' : (|κ| + γ) ^ 2 ≤ ε ^ 2 := by
      nlinarith [abs_nonneg κ, hγ, hsum]
    simpa [sq_abs] using le_trans h1' h2'
  have hnum : |3 * κ ^ 2 + γ ^ 2 - 2 * κ ^ 3 + 2 * κ * γ ^ 2| ≤ 4 * ε ^ 2 := by
    have hsplit : 3 * κ ^ 2 + γ ^ 2 - 2 * κ ^ 3 + 2 * κ * γ ^ 2 =
        (3 * κ ^ 2 + γ ^ 2) + (-2 * κ * (κ ^ 2 - γ ^ 2)) := by ring
    rw [hsplit]
    have ht1 : |3 * κ ^ 2 + γ ^ 2| ≤ 3 * ε ^ 2 := by
      rw [abs_of_nonneg (by positivity)]
      nlinarith [sq_nonneg γ]
    have ht2 : |-2 * κ * (κ ^ 2 - γ ^ 2)| ≤ ε ^ 2 := by
      rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hsub : |κ ^ 2 - γ ^ 2| ≤ κ ^ 2 + γ ^ 2 := by
        rw [abs_le]
        constructor <;> nlinarith [sq_nonneg κ, sq_nonneg γ]
      calc
        2 * |κ| * |κ ^ 2 - γ ^ 2| ≤ 2 * (1 / 2) * (κ ^ 2 + γ ^ 2) := by
          apply mul_le_mul
          · linarith
          · exact hsub
          · exact abs_nonneg _
          · positivity
        _ = κ ^ 2 + γ ^ 2 := by ring
        _ ≤ ε ^ 2 := hsq_sum
    exact (abs_add_le _ _).trans (by linarith)
  nlinarith [sq_nonneg ε]

end Helpers

/-- **Magnification of a thin gravitational lens.** Let `U ⊆ ℝ²` be open (`ℝ²` with its
Euclidean structure and Lebesgue measure) and let the lensing potential `ψ` be `C²` on `U`. The
lens map `β θ = θ - ∇ψ θ` sends image-plane angles to source-plane angles. Write
`ψᵢⱼ θ = D²ψ θ (eᵢ, eⱼ)` for the second partial derivatives (coordinates `0, 1` play the roles
of `1, 2`), and define the convergence `κ = (ψ₁₁ + ψ₂₂) / 2`, the shear `γ₁ = (ψ₁₁ - ψ₂₂) / 2`,
`γ₂ = ψ₁₂`, `|γ| = √(γ₁² + γ₂²)`, the matrix
`A = !![1 - κ - γ₁, -γ₂; -γ₂, 1 - κ + γ₁]` and `μ = 1 / ((1 - κ)² - |γ|²)`, taken to be `0`
where the denominator vanishes. At a regular image (`det A ≠ 0`), `μ = 1 / det A` is the signed
magnification of Narayan and Bartelmann, Eq. (60); at a critical point (`det A = 0`) the value
`μ = 0` is an auxiliary convention, not a finite magnification. Then, at every point of `U`:

1. `A` is the Jacobian matrix of `β`: its `(i, j)` entry is `∂βᵢ / ∂θⱼ`;
2. the eigenvalues of `A` are `1 - κ - |γ|` and `1 - κ + |γ|` (its characteristic polynomial
   is `(X - (1 - κ - |γ|)) (X - (1 - κ + |γ|))`);
3. `det A = (1 - κ)² - |γ|²`, so `μ = 1 / det A`;
4. at every `θ₀ ∈ U` with `det A(θ₀) ≠ 0`, `β` is a `C¹` local diffeomorphism at `θ₀`, and the
   ratio `area (B(θ₀, r)) / area (β '' B(θ₀, r))` tends to `|μ(θ₀)|` as `r → 0⁺`;
5. weak lensing: if `|κ| + |γ| ≤ ε < 1 / 2`, then `μ = 1 + 2κ + O(ε²)`; the error term is
   stated with the explicit lens-independent constant `|μ - (1 + 2κ)| ≤ 16 ε²`.

Source: R. Narayan and M. Bartelmann, *Lectures on Gravitational Lensing*,
arXiv:astro-ph/9606001v2 (1997), Section 3.2, Eqs. (51)–(60), which give the Jacobian matrix,
its determinant and the signed magnification. The ball-area limit (item 4) and the explicit
weak-lensing estimate (item 5) are consequences in this formulation, not statements printed in
Eqs. (51)–(60). -/
public theorem thinLens_magnification (U : Set (EuclideanSpace ℝ (Fin 2))) (hU : IsOpen U)
    (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) (hψ : ContDiffOn ℝ 2 ψ U) :
    let e : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun i => EuclideanSpace.single i 1
    let ψ₂ : Fin 2 → Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun i j θ => fderiv ℝ (fderiv ℝ ψ) θ (e i) (e j)
    let β : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun θ => θ - gradient ψ θ
    let κ : EuclideanSpace ℝ (Fin 2) → ℝ := fun θ => (ψ₂ 0 0 θ + ψ₂ 1 1 θ) / 2
    let γ₁ : EuclideanSpace ℝ (Fin 2) → ℝ := fun θ => (ψ₂ 0 0 θ - ψ₂ 1 1 θ) / 2
    let γ₂ : EuclideanSpace ℝ (Fin 2) → ℝ := fun θ => ψ₂ 0 1 θ
    let γ : EuclideanSpace ℝ (Fin 2) → ℝ := fun θ => √(γ₁ θ ^ 2 + γ₂ θ ^ 2)
    let A : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ := fun θ =>
      !![1 - κ θ - γ₁ θ, -γ₂ θ; -γ₂ θ, 1 - κ θ + γ₁ θ]
    let μ : EuclideanSpace ℝ (Fin 2) → ℝ := fun θ => 1 / ((1 - κ θ) ^ 2 - γ θ ^ 2)
    (∀ θ ∈ U, ∀ i j : Fin 2, fderiv ℝ β θ (e j) i = A θ i j) ∧
    (∀ θ ∈ U, (A θ).charpoly = (X - C (1 - κ θ - γ θ)) * (X - C (1 - κ θ + γ θ))) ∧
    (∀ θ ∈ U, (A θ).det = (1 - κ θ) ^ 2 - γ θ ^ 2) ∧
    (∀ θ₀ ∈ U, (A θ₀).det ≠ 0 →
      IsLocalDiffeomorphAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 1 β θ₀ ∧
      Tendsto (fun r : ℝ => volume (ball θ₀ r) / volume (β '' ball θ₀ r)) (𝓝[>] 0)
        (𝓝 (ENNReal.ofReal |μ θ₀|))) ∧
    ∀ θ ∈ U, ∀ ε : ℝ, |κ θ| + γ θ ≤ ε → ε < 1 / 2 → |μ θ - (1 + 2 * κ θ)| ≤ 16 * ε ^ 2 := by
  intro e ψ₂ β κ γ₁ γ₂ γ A μ
  have hβ_contDiff : ContDiffOn ℝ 1 β U := by
    have hf : ContDiffOn ℝ 1 (fderiv ℝ ψ) U :=
      hψ.fderiv_of_isOpen hU (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
    let T : (E2 →L[ℝ] ℝ) →L[ℝ] E2 :=
      (InnerProductSpace.toDual ℝ E2).symm.toContinuousLinearMap
    have hgrad : ContDiffOn ℝ 1 (gradient ψ) U := T.contDiff.comp_contDiffOn hf
    exact contDiffOn_id.sub hgrad
  -- Part 1: Jacobian matrix of `β`.
  have hJac : ∀ θ ∈ U, ∀ i j : Fin 2, fderiv ℝ β θ (e j) i = A θ i j := by
    intro θ hθ i j
    have hψ_at : ContDiffAt ℝ 2 ψ θ := hψ.contDiffAt (hU.mem_nhds hθ)
    have hf_diff : DifferentiableAt ℝ (fderiv ℝ ψ) θ :=
      (hψ_at.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
    have hgrad_diff : DifferentiableAt ℝ (gradient ψ) θ := by
      let T : (E2 →L[ℝ] ℝ) →L[ℝ] E2 :=
        (InnerProductSpace.toDual ℝ E2).symm.toContinuousLinearMap
      exact T.differentiableAt.comp θ hf_diff
    have hβ_fderiv : fderiv ℝ β θ = ContinuousLinearMap.id ℝ E2 - fderiv ℝ (gradient ψ) θ := by
      have h := (hasFDerivAt_id θ).sub hgrad_diff.hasFDerivAt
      exact h.fderiv
    rw [hβ_fderiv, sub_apply, ContinuousLinearMap.id_apply, PiLp.sub_apply,
      fderiv_gradient_coord hU hψ hθ i j]
    fin_cases i <;> fin_cases j
    · change (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)).ofLp 0 - ψ₂ 0 0 θ = A θ 0 0
      simp only [A, κ, γ₁, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_fin_one, EuclideanSpace.single, PiLp.single_apply, ↓reduceIte]
      ring
    · change (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)).ofLp 0 - ψ₂ 0 1 θ = A θ 0 1
      simp only [A, γ₂, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, EuclideanSpace.single, PiLp.single_apply,
        zero_ne_one, ↓reduceIte]
      ring
    · change (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)).ofLp 1 - ψ₂ 1 0 θ = A θ 1 0
      simp only [A, γ₂, ψ₂, e, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, EuclideanSpace.single, PiLp.single_apply,
        one_ne_zero, ↓reduceIte]
      have hsymm := hψ_at.isSymmSndFDerivAt (by simp)
      rw [hsymm (EuclideanSpace.single 1 1) (EuclideanSpace.single 0 1)]
      ring
    · change (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)).ofLp 1 - ψ₂ 1 1 θ = A θ 1 1
      simp only [A, κ, γ₁, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one,
        Matrix.cons_val_fin_one, EuclideanSpace.single, PiLp.single_apply, ↓reduceIte]
      ring
  -- Part 3: Determinant of `A`.
  have hDet : ∀ θ ∈ U, (A θ).det = (1 - κ θ) ^ 2 - γ θ ^ 2 := by
    intro θ _
    rw [Matrix.det_fin_two]
    have hγ2 : γ θ ^ 2 = γ₁ θ ^ 2 + γ₂ θ ^ 2 := Real.sq_sqrt (by positivity)
    simp only [A, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    linarith [hγ2]
  -- Part 2: Characteristic polynomial of `A`.
  have hChar : ∀ θ ∈ U,
      (A θ).charpoly = (X - C (1 - κ θ - γ θ)) * (X - C (1 - κ θ + γ θ)) := by
    intro θ hθ
    rw [matrix_charpoly_fin_two]
    have htr : A θ 0 0 + A θ 1 1 = 2 * (1 - κ θ) := by
      simp only [A, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      ring
    have hdet' : A θ 0 0 * A θ 1 1 - A θ 0 1 * A θ 1 0 = (1 - κ θ) ^ 2 - γ θ ^ 2 := by
      simpa [Matrix.det_fin_two] using hDet θ hθ
    rw [htr, hdet']
    simp only [map_sub, map_add, map_mul, map_ofNat, map_one, map_pow]
    ring
  refine ⟨hJac, hChar, hDet, ?_, ?_⟩
  · -- Part 4: Local C¹ diffeomorphism and ball-area ratio limit.
    intro θ₀ hθ₀ hdet0
    have hβ_at : ContDiffAt ℝ 1 β θ₀ := hβ_contDiff.contDiffAt (hU.mem_nhds hθ₀)
    have hdet_L : (fderiv ℝ β θ₀).det ≠ 0 := by
      rw [det_fderiv_eq_matrix_det (fderiv ℝ β θ₀) (A θ₀) (hJac θ₀ hθ₀)]
      exact hdet0
    let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
    have hunit : IsUnit (LinearMap.toMatrix b b (fderiv ℝ β θ₀).toLinearMap).det := by
      rw [LinearMap.det_toMatrix]
      exact isUnit_iff_ne_zero.mpr hdet_L
    let equivL : E2 ≃ₗ[ℝ] E2 := LinearEquiv.ofIsUnitDet hunit
    let f' : E2 ≃L[ℝ] E2 := equivL.toContinuousLinearEquiv
    have hf'_coe : (f' : E2 →L[ℝ] E2) = fderiv ℝ β θ₀ := by
      ext v; rfl
    have hfderiv_at : HasFDerivAt β (f' : E2 →L[ℝ] E2) θ₀ := by
      rw [hf'_coe]
      exact (hβ_at.differentiableAt (by simp)).hasFDerivAt
    let eHomeo : OpenPartialHomeomorph E2 E2 := hβ_at.toOpenPartialHomeomorph β hfderiv_at (by simp)
    have hθ₀_src : θ₀ ∈ eHomeo.source :=
      hβ_at.mem_toOpenPartialHomeomorph_source hfderiv_at (by simp)
    have hinv_at : ContDiffAt ℝ 1 eHomeo.symm (β θ₀) :=
      hβ_at.to_localInverse hfderiv_at (by simp)
    obtain ⟨V, hV_nhds, hV_cd⟩ := hinv_at.contDiffOn (m := 1) le_rfl (by simp)
    let Vopen : Set E2 := interior V ∩ eHomeo.target
    have hVopen : IsOpen Vopen := isOpen_interior.inter eHomeo.open_target
    have hβθ₀_Vopen : β θ₀ ∈ Vopen :=
      ⟨mem_interior_iff_mem_nhds.mpr hV_nhds,
        hβ_at.image_mem_toOpenPartialHomeomorph_target hfderiv_at (by simp)⟩
    let W : Set E2 := (eHomeo.source ∩ eHomeo ⁻¹' Vopen) ∩ U
    have hW_open : IsOpen W :=
      (eHomeo.continuousOn.isOpen_inter_preimage eHomeo.open_source hVopen).inter hU
    have hθ₀_W : θ₀ ∈ W := ⟨⟨hθ₀_src, by
      change eHomeo θ₀ ∈ Vopen
      rwa [hβ_at.toOpenPartialHomeomorph_coe hfderiv_at (by simp)]⟩, hθ₀⟩
    let eRes : OpenPartialHomeomorph E2 E2 := eHomeo.restrOpen W hW_open
    have hΦ_src_eq : eRes.source = W :=
      Set.inter_eq_right.mpr (fun _ hx => hx.1.1)
    have hΦ_to : ContDiffOn ℝ 1 eRes eRes.source := by
      rw [hΦ_src_eq]
      have hcoe : Set.EqOn eRes β W := fun x _ =>
        congrFun (hβ_at.toOpenPartialHomeomorph_coe hfderiv_at (by simp)) x
      exact (hβ_contDiff.mono (show W ⊆ U from fun _ hx => hx.2)).congr hcoe
    have hΦ_inv : ContDiffOn ℝ 1 eRes.symm eRes.target := by
      have htgt_sub : eRes.target ⊆ V := fun y hy => by
        have hsrc : eRes.symm y ∈ W := hΦ_src_eq ▸ eRes.map_target hy
        have hmem : eHomeo (eHomeo.symm y) ∈ Vopen := hsrc.1.2
        have hy_tgt : y ∈ eHomeo.target := hy.1
        rw [eHomeo.right_inv hy_tgt] at hmem
        exact interior_subset hmem.1
      exact hV_cd.mono htgt_sub
    let Φ : PartialDiffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) E2 E2 1 :=
      { toPartialEquiv := eRes.toPartialEquiv
        open_source := eRes.open_source
        open_target := eRes.open_target
        contMDiffOn_toFun := hΦ_to.contMDiffOn
        contMDiffOn_invFun := hΦ_inv.contMDiffOn }
    have hLocDiff : IsLocalDiffeomorphAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) 1 β θ₀ := by
      have hΦ_at : IsLocalDiffeomorphAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) 1 Φ θ₀ :=
        PartialDiffeomorph.isLocalDiffeomorphAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) 1 Φ
          (by change θ₀ ∈ eRes.source; rwa [hΦ_src_eq])
      have hΦ_eq : (Φ : E2 → E2) = β :=
        hβ_at.toOpenPartialHomeomorph_coe hfderiv_at (by simp)
      rwa [hΦ_eq] at hΦ_at
    refine ⟨hLocDiff, ?_⟩
    -- Area ratio limit via change of variables on `ball θ₀ r ⊆ W`.
    have hW_nhds : W ∈ 𝓝 θ₀ := hW_open.mem_nhds hθ₀_W
    obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := Metric.mem_nhds_iff.mp hW_nhds
    have hdet_cont : ContinuousAt (fun θ => |(fderiv ℝ β θ).det|) θ₀ := by
      have hf_cont : ContinuousAt (fderiv ℝ β) θ₀ :=
        (hβ_at.fderiv_right (m := 0) (by simp)).continuousAt
      exact continuous_abs.continuousAt.comp
        (ContinuousLinearMap.continuous_det.continuousAt.comp hf_cont)
    have hdet_val : |(fderiv ℝ β θ₀).det| = |(A θ₀).det| := by
      rw [det_fderiv_eq_matrix_det (fderiv ℝ β θ₀) (A θ₀) (hJac θ₀ hθ₀)]
    have hdet_pos : 0 < |(A θ₀).det| := abs_pos.mpr hdet0
    have hμ_eq : |μ θ₀| = |(A θ₀).det|⁻¹ := by
      dsimp only [μ]
      rw [← hDet θ₀ hθ₀, one_div, abs_inv]
    rw [hμ_eq]
    rw [ENNReal.tendsto_nhds ENNReal.ofReal_ne_top]
    intro ε hε
    -- Use real ε'-squeeze around `|(A θ₀).det|⁻¹`.
    have hcont_inv : ContinuousAt (fun d : ℝ => ENNReal.ofReal d⁻¹) |(A θ₀).det| :=
      ENNReal.continuous_ofReal.continuousAt.comp (continuousAt_inv₀ hdet_pos.ne')
    have hnhds_inv : Set.Ioo (ENNReal.ofReal |(A θ₀).det|⁻¹ - ε)
        (ENNReal.ofReal |(A θ₀).det|⁻¹ + ε) ∈ 𝓝 (ENNReal.ofReal |(A θ₀).det|⁻¹) :=
      Ioo_mem_nhds (ENNReal.sub_lt_self ENNReal.ofReal_ne_top (by positivity) hε.ne')
        (ENNReal.lt_add_right ENNReal.ofReal_ne_top hε.ne')
    obtain ⟨δ, hδ_pos, hδ_inv⟩ := Metric.mem_nhds_iff.mp (hcont_inv hnhds_inv)
    let δ' : ℝ := min (δ / 2) (|(A θ₀).det| / 2)
    have hδ'_pos : 0 < δ' := lt_min (half_pos hδ_pos) (half_pos hdet_pos)
    obtain ⟨r₁, hr₁_pos, hr₁_det⟩ := Metric.continuousAt_iff.mp hdet_cont δ' hδ'_pos
    let rmax : ℝ := min r₀ r₁
    have hrmax_pos : 0 < rmax := lt_min hr₀_pos hr₁_pos
    rw [eventually_nhdsWithin_iff]
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hrmax_pos] with r hr hr_pos
    have hr_lt_r₀ : r < r₀ := by
      have h1 : |r| < rmax := by simpa [Real.dist_eq] using hr
      linarith [(abs_lt.mp h1).2, min_le_left r₀ r₁]
    have hr_lt_r₁ : r < r₁ := by
      have h1 : |r| < rmax := by simpa [Real.dist_eq] using hr
      linarith [(abs_lt.mp h1).2, min_le_right r₀ r₁]
    have hball_sub_W : ball θ₀ r ⊆ W := (Metric.ball_subset_ball hr_lt_r₀.le).trans hr₀_sub
    have hball_sub_U : ball θ₀ r ⊆ U := hball_sub_W.trans (fun _ hx => hx.2)
    have hinj : Set.InjOn β (ball θ₀ r) := by
      intro x hx y hy hxy
      have hxW := hball_sub_W hx
      have hyW := hball_sub_W hy
      have h1 : eHomeo x = eHomeo y := by
        rw [congrFun (hβ_at.toOpenPartialHomeomorph_coe hfderiv_at (by simp)) x,
          congrFun (hβ_at.toOpenPartialHomeomorph_coe hfderiv_at (by simp)) y]
        exact hxy
      exact eHomeo.injOn hxW.1.1 hyW.1.1 h1
    have hhasF : ∀ x ∈ ball θ₀ r, HasFDerivWithinAt β (fderiv ℝ β x) (ball θ₀ r) x := fun x hx =>
      ((hβ_contDiff.contDiffAt (hU.mem_nhds (hball_sub_U hx))).differentiableAt
        (by simp)).hasFDerivAt.hasFDerivWithinAt
    have himg : volume (β '' ball θ₀ r) =
        ∫⁻ x in ball θ₀ r, ENNReal.ofReal |(fderiv ℝ β x).det| := by
      have h := MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul volume
        measurableSet_ball hhasF hinj (fun _ => 1)
      simpa using h
    have hvol_pos : 0 < volume (ball θ₀ r) := measure_ball_pos volume θ₀ hr_pos
    have hvol_ne_top : volume (ball θ₀ r) ≠ ⊤ := measure_ball_lt_top.ne
    let lo : ℝ := |(A θ₀).det| - δ'
    let hi : ℝ := |(A θ₀).det| + δ'
    have hlo_pos : 0 < lo := by
      dsimp only [lo, δ']
      linarith [min_le_right (δ / 2) (|(A θ₀).det| / 2)]
    have hhi_pos : 0 < hi := by positivity
    have hbounds : ∀ x ∈ ball θ₀ r,
        ENNReal.ofReal lo ≤ ENNReal.ofReal |(fderiv ℝ β x).det| ∧
        ENNReal.ofReal |(fderiv ℝ β x).det| ≤ ENNReal.ofReal hi := by
      intro x hx
      have hx_r₁ : dist x θ₀ < r₁ := lt_trans (Metric.mem_ball.mp hx) hr_lt_r₁
      have hdx := hr₁_det hx_r₁
      rw [hdet_val, Real.dist_eq, abs_lt] at hdx
      exact ⟨ENNReal.ofReal_le_ofReal (by dsimp only [lo]; linarith),
        ENNReal.ofReal_le_ofReal (by dsimp only [hi]; linarith)⟩
    have himg_ge : ENNReal.ofReal lo * volume (ball θ₀ r) ≤ volume (β '' ball θ₀ r) := by
      rw [himg]
      calc
        ENNReal.ofReal lo * volume (ball θ₀ r) = ∫⁻ _ in ball θ₀ r, ENNReal.ofReal lo := by
          rw [setLIntegral_const]
        _ ≤ ∫⁻ x in ball θ₀ r, ENNReal.ofReal |(fderiv ℝ β x).det| :=
          lintegral_mono_ae (by
            filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
            exact (hbounds x hx).1)
    have himg_le : volume (β '' ball θ₀ r) ≤ ENNReal.ofReal hi * volume (ball θ₀ r) := by
      rw [himg]
      calc
        ∫⁻ x in ball θ₀ r, ENNReal.ofReal |(fderiv ℝ β x).det| ≤
            ∫⁻ _ in ball θ₀ r, ENNReal.ofReal hi :=
          lintegral_mono_ae (by
            filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
            exact (hbounds x hx).2)
        _ = ENNReal.ofReal hi * volume (ball θ₀ r) := by rw [setLIntegral_const]
    have himg_ne_zero : volume (β '' ball θ₀ r) ≠ 0 := by
      have hpos : 0 < ENNReal.ofReal lo * volume (ball θ₀ r) :=
        ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hlo_pos).ne' hvol_pos.ne'
      exact (lt_of_lt_of_le hpos himg_ge).ne'
    have himg_ne_top : volume (β '' ball θ₀ r) ≠ ⊤ :=
      (lt_of_le_of_lt himg_le
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_top_iff_ne_top.mpr hvol_ne_top))).ne
    have hratio_le : volume (ball θ₀ r) / volume (β '' ball θ₀ r) ≤ ENNReal.ofReal lo⁻¹ := by
      rw [ENNReal.div_le_iff_le_mul (Or.inl himg_ne_zero) (Or.inl himg_ne_top)]
      calc
        volume (ball θ₀ r) = ENNReal.ofReal lo⁻¹ * (ENNReal.ofReal lo * volume (ball θ₀ r)) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hlo_pos.le),
            inv_mul_cancel₀ hlo_pos.ne', ENNReal.ofReal_one, one_mul]
        _ ≤ ENNReal.ofReal lo⁻¹ * volume (β '' ball θ₀ r) := by gcongr
    have hratio_ge : ENNReal.ofReal hi⁻¹ ≤ volume (ball θ₀ r) / volume (β '' ball θ₀ r) := by
      rw [ENNReal.le_div_iff_mul_le (Or.inl himg_ne_zero) (Or.inl himg_ne_top)]
      calc
        ENNReal.ofReal hi⁻¹ * volume (β '' ball θ₀ r) ≤
            ENNReal.ofReal hi⁻¹ * (ENNReal.ofReal hi * volume (ball θ₀ r)) := by gcongr
        _ = volume (ball θ₀ r) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hhi_pos.le),
            inv_mul_cancel₀ hhi_pos.ne', ENNReal.ofReal_one, one_mul]
    have hlo_mem : ENNReal.ofReal lo⁻¹ ∈
        Set.Ioo (ENNReal.ofReal |(A θ₀).det|⁻¹ - ε) (ENNReal.ofReal |(A θ₀).det|⁻¹ + ε) :=
      hδ_inv (by
        rw [Metric.mem_ball, Real.dist_eq]
        dsimp only [lo]
        have : |(A θ₀).det| - δ' - |(A θ₀).det| = -δ' := by ring
        rw [this, abs_neg, abs_of_pos hδ'_pos]
        exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ_pos))
    have hhi_mem : ENNReal.ofReal hi⁻¹ ∈
        Set.Ioo (ENNReal.ofReal |(A θ₀).det|⁻¹ - ε) (ENNReal.ofReal |(A θ₀).det|⁻¹ + ε) :=
      hδ_inv (by
        rw [Metric.mem_ball, Real.dist_eq]
        dsimp only [hi]
        have : |(A θ₀).det| + δ' - |(A θ₀).det| = δ' := by ring
        rw [this, abs_of_pos hδ'_pos]
        exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ_pos))
    exact ⟨le_trans hhi_mem.1.le hratio_ge, le_trans hratio_le hlo_mem.2.le⟩
  · -- Part 5: Weak lensing estimate `|μ - (1 + 2κ)| ≤ 16 ε²`.
    intro θ _ ε hsum hε
    exact weak_lensing_bound (Real.sqrt_nonneg _) hsum hε

end WantedExt.Physics
