/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.WeinsteinConjecture3D.Internal.TruncatedAction
public import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Eigenvalues above a threshold at a critical point of bounded index

At a critical point of the truncated action whose fields are free, the second derivative is negative
definite on the eigenvectors of the total operator with large eigenvalues, up to the finitely many
directions that change the first field along eigenvectors with small eigenvalue. A bound of the
index therefore bounds the number of large eigenvalues.
-/

@[expose] public section

open Metric Set Filter Module
open scoped Topology ContDiff RealInnerProductSpace

namespace MathlibExt.Geometry.WeinsteinConjecture3D.Internal

variable {U V V₁ V₂ : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup V₁] [InnerProductSpace ℝ V₁] [FiniteDimensional ℝ V₁]
  [NormedAddCommGroup V₂] [InnerProductSpace ℝ V₂] [FiniteDimensional ℝ V₂]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]

/- The current as a real linear map of its second argument. -/
noncomputable def currentMap (σ : V →ₗ[ℝ] W →L[ℂ] W) (φ : W) : W →ₗ[ℝ] V where
  toFun := current σ φ
  map_add' x y := by
    simp only [current, reInner, map_add, inner_add_right, Complex.add_re, neg_add, add_smul,
      Finset.sum_add_distrib]
  map_smul' c x := by
    have h : ∀ L : W →L[ℂ] W, reInner φ (L (c • x)) = c * reInner φ (L x) := fun L ↦ by
      rw [show c • x = (c : ℂ) • x from (Complex.coe_smul c x).symm, map_smul, reInner,
        inner_smul_right, Complex.re_ofReal_mul]
      rfl
    simp only [current, h, RingHom.id_apply, Finset.smul_sum, smul_smul, mul_neg]

namespace ActionData

variable (𝒟 : ActionData U V₁ V₂ W)

/- **Count of large eigenvalues.** Let `(u, φ)` have free fields, a smooth confining function, a
symmetric total operator and negative subspaces of real dimension at most `d` for the action
Hessian. Assume `S₁` preserves `K` and is bounded below by `m > 0` on its orthogonal complement. If
the first field current satisfies `‖current 𝒟.σ₁ φ η‖² ≤ κ ‖η‖²` for all `η` and `2 κ < Λ m`, twice
the count above `Λ` is at most `d + dim K`. -/
theorem two_mul_card_le_of_index (A : W →L[ℂ] W) {R : ℝ} {G : U → ℝ} (hG : ContDiff ℝ ∞ G)
    {u : U} {φ : W} {b₁ : V₁} {b₂ : V₂} (hb : 𝒟.IsFields R φ b₁ b₂ 0 0) (h₁ : ‖b₁‖ < R)
    (h₂ : ‖b₂‖ < R) (hT : (𝒟.total A u b₁ b₂ : W →ₗ[ℂ] W).IsSymmetric) {d : ℕ}
    (hd : ∀ N : Submodule ℝ (U × W),
      (∀ y ∈ N, y ≠ 0 → fderiv ℝ (fderiv ℝ (𝒟.action A R G)) (u, φ) y y < 0) → finrank ℝ N ≤ d)
    {Λ m κ : ℝ} (hm : 0 < m) (hκ : ∀ η, ‖current 𝒟.σ₁ φ η‖ ^ 2 ≤ κ * ‖η‖ ^ 2)
    (hκm : 2 * κ < Λ * m) (K : Submodule ℝ V₁) (hK : ∀ x ∈ K, 𝒟.S₁ x ∈ K)
    (hKm : ∀ x ∈ Kᗮ, m * ‖x‖ ^ 2 ≤ ⟪x, 𝒟.S₁ x⟫) :
    2 * (Finset.univ.filter fun i ↦ Λ < hT.eigenvalues rfl i).card ≤ d + finrank ℝ K := by
  classical
  set J := Finset.univ.filter fun i ↦ Λ < hT.eigenvalues rfl i with hJ
  let e := hT.eigenvectorBasis rfl
  let l := hT.eigenvalues rfl
  -- combinations of the eigenvectors with large eigenvalues
  let Φ : (J → ℂ) →ₗ[ℝ] W :=
    { toFun := fun c ↦ ∑ i : J, c i • e i
      map_add' := fun c c' ↦ by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun t c ↦ by
        simp only [Pi.smul_apply, RingHom.id_apply, Finset.smul_sum, smul_assoc] }
  have hΦ : ∀ c, Φ c = ∑ i : J, c i • e i := fun _ ↦ rfl
  have he : Orthonormal ℂ fun i : J ↦ e i := e.orthonormal.comp _ Subtype.val_injective
  have hnorm : ∀ c, ‖Φ c‖ ^ 2 = ∑ i : J, ‖c i‖ ^ 2 := fun c ↦ by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ) (Φ c), hΦ, he.inner_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    exact Complex.ofReal_re _
  have hinj : Function.Injective Φ := by
    refine (injective_iff_map_eq_zero Φ).2 fun c hc ↦ ?_
    have h := hnorm c
    rw [hc, norm_zero, zero_pow two_ne_zero, eq_comm,
      Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _] at h
    funext i
    simpa using h i (Finset.mem_univ i)
  have hquad : ∀ c, Λ * ‖Φ c‖ ^ 2 ≤ reInner (Φ c) (𝒟.total A u b₁ b₂ (Φ c)) := fun c ↦ by
    have hTe : 𝒟.total A u b₁ b₂ (Φ c) = ∑ i : J, ((l i : ℂ) * c i) • e i := by
      rw [hΦ, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul]
      have h := hT.apply_eigenvectorBasis rfl (i : Fin (finrank ℂ W))
      rw [show 𝒟.total A u b₁ b₂ (e i) = (l i : ℂ) • e i from h, smul_smul, mul_comm]
    rw [reInner, hTe]
    nth_rewrite 2 [hΦ]
    rw [he.inner_sum, hnorm, Finset.mul_sum, Complex.re_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have h : (starRingEnd ℂ) (c i) * ((l i : ℂ) * c i) = ((l i * ‖c i‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_left_comm, mul_comm ((starRingEnd ℂ) (c i)), Complex.mul_conj,
        Complex.normSq_eq_norm_sq]
      push_cast
      ring
    rw [h, Complex.ofReal_re]
    exact mul_le_mul_of_nonneg_right (Finset.mem_filter.1 i.2).2.le (sq_nonneg _)
  -- the combinations whose current is orthogonal to `K`
  let P : (J → ℂ) →ₗ[ℝ] K :=
    (K.orthogonalProjectionOnto : V₁ →ₗ[ℝ] K).comp ((currentMap 𝒟.σ₁ φ).comp Φ)
  let N : Submodule ℝ (U × W) := (LinearMap.ker P).map ((LinearMap.inr ℝ U W).comp Φ)
  have hN : finrank ℝ N = finrank ℝ (LinearMap.ker P) :=
    (Submodule.equivMapOfInjective ((LinearMap.inr ℝ U W).comp Φ)
      (LinearMap.inr_injective.comp hinj) (LinearMap.ker P)).finrank_eq.symm
  have hdim : finrank ℝ (J → ℂ) = 2 * J.card := by
    rw [finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
      Complex.finrank_real_complex, smul_eq_mul, mul_comm]
  have hker : finrank ℝ (J → ℂ) ≤ finrank ℝ (LinearMap.ker P) + finrank ℝ K := by
    rw [← LinearMap.finrank_range_add_finrank_ker P, add_comm]
    exact Nat.add_le_add_left (Submodule.finrank_le _) _
  have hneg : ∀ y ∈ N, y ≠ 0 → fderiv ℝ (fderiv ℝ (𝒟.action A R G)) (u, φ) y y < 0 := by
    rintro _ ⟨c, hc, rfl⟩ hy
    set η := Φ c with hη
    have hη0 : 0 < ‖η‖ ^ 2 := by
      have : η ≠ 0 := fun h ↦ hy (by simp [← hη, h])
      positivity
    have hperp : current 𝒟.σ₁ φ η ∈ Kᗮ := by
      have h : K.orthogonalProjectionOnto (current 𝒟.σ₁ φ η) = 0 := LinearMap.mem_ker.1 hc
      exact Submodule.orthogonalProjectionOnto_eq_zero_iff.1 h
    -- the variations of the two fields
    have hS₁ : ∀ x ∈ Kᗮ, 𝒟.S₁ x ∈ Kᗮ := fun x hx ↦ by
      rw [Submodule.mem_orthogonal] at hx ⊢
      intro y hy
      rw [← 𝒟.symmS₁]
      exact hx _ (hK y hy)
    obtain ⟨c₁, hc₁K, hc₁⟩ : ∃ c₁ ∈ Kᗮ, 𝒟.S₁ c₁ = current 𝒟.σ₁ φ η := by
      have hi : Function.Injective ((𝒟.S₁ : V₁ →ₗ[ℝ] V₁).restrict hS₁) := by
        refine (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_
        have h := hKm x x.2
        have h0 : 𝒟.S₁ x = 0 := congrArg Subtype.val hx
        rw [h0, inner_zero_right] at h
        have h1 : ‖(x : V₁)‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right h hm
        exact Subtype.ext (by simpa using le_antisymm h1 (sq_nonneg _))
      obtain ⟨x, hx⟩ := LinearMap.injective_iff_surjective.1 hi ⟨_, hperp⟩
      exact ⟨x, x.2, congrArg Subtype.val hx⟩
    obtain ⟨c₂, hc₂⟩ : ∃ c₂, 𝒟.S₂ c₂ = current 𝒟.σ₂ φ η := by
      have hi : Function.Injective (𝒟.S₂ : V₂ →ₗ[ℝ] V₂) := by
        refine (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_
        have h := 𝒟.le₂ x
        have h0 : 𝒟.S₂ x = 0 := hx
        rw [h0, inner_zero_right] at h
        have h1 : ‖x‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right h 𝒟.pos
        simpa using le_antisymm h1 (sq_nonneg _)
      exact LinearMap.injective_iff_surjective.1 hi _
    have hy' : ((LinearMap.inr ℝ U W).comp Φ) c = (0, η) := rfl
    rw [hy', (𝒟.second_derivative_action A hG hb h₁ h₂).2 η c₁ c₂ hc₁ hc₂]
    have e₁ := hKm c₁ hc₁K
    have e₂ := real_inner_le_norm c₁ (𝒟.S₁ c₁)
    have e₃ := hκ η
    rw [← hc₁] at e₃
    have e₄ : 0 ≤ ⟪c₂, 𝒟.S₂ c₂⟫ :=
      (mul_nonneg 𝒟.pos.le (sq_nonneg _)).trans (𝒟.le₂ c₂)
    have e₅ : m * ⟪c₁, 𝒟.S₁ c₁⟫ ≤ κ * ‖η‖ ^ 2 := by
      refine le_trans ?_ e₃
      nlinarith [sq_nonneg (‖𝒟.S₁ c₁‖ - m * ‖c₁‖), mul_le_mul_of_nonneg_left e₁ hm.le,
        mul_le_mul_of_nonneg_left e₂ hm.le]
    have e₆ := hquad c
    have e₇ : m * (4 * ⟪c₁, 𝒟.S₁ c₁⟫) < m * (2 * (Λ * ‖η‖ ^ 2)) := by
      nlinarith [mul_lt_mul_of_pos_right hκm hη0]
    have e₈ := lt_of_mul_lt_mul_left e₇ hm.le
    linarith
  have h := hd N hneg
  omega

end ActionData

end MathlibExt.Geometry.WeinsteinConjecture3D.Internal
