/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib
public import MathlibExt.Geometry.WeinsteinConjecture3DDefs

import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
import Mathlib.Geometry.Manifold.VectorBundle.Hom
import Mathlib.Geometry.Manifold.VectorBundle.MDifferentiable

/-!
# Reeb vector fields of contact forms in dimension three are smooth

Let `(α, dα)` satisfy the contact condition on a Hausdorff manifold of dimension three, and let
`R` be a Reeb vector field, given only as a pointwise assignment of tangent vectors. Then `R` is
a smooth vector field, and it vanishes nowhere.
-/

@[expose] public section

open Bundle Filter Module Set VectorField
open scoped Manifold ContDiff Topology Bundle

namespace MathlibExt.Geometry.WeinsteinConjecture3D.Internal

open MathlibExt.Geometry.WeinsteinConjecture3DWanted.Geometry.WeinsteinConjecture3DProblem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {α : OneForm I (M := M)} {dα : TwoForm I (M := M)} {R : ∀ x : M, TangentSpace I x}

/- On a Hausdorff manifold every tangent vector is the value of a smooth vector field. -/
theorem exists_smoothVectorField_eq [T2Space M] (x : M) (v : TangentSpace I x) :
    ∃ X : SmoothVectorField I (M := M), X x = v := by
  obtain ⟨U, hU, h⟩ := FiberBundle.exists_contMDiffOn_extend I E (k := ∞) v
  obtain ⟨ψ, -, hψ⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := I) x).mem_iff.mp
    (interior_mem_nhds.mpr hU)
  exact ⟨⟨(ψ : M → ℝ) • FiberBundle.extend E v,
    ψ.contMDiff.contMDiffOn.smul_section_of_tsupport isOpen_interior hψ
      (h.mono interior_subset)⟩, by simp⟩

/- The exterior derivative of a one-form is alternating at every point. -/
theorem apply_self_eq_zero [T2Space M] (h : IsExteriorDerivative I α dα) (x : M)
    (v : TangentSpace I x) : dα x v v = 0 := by
  obtain ⟨X, rfl⟩ := exists_smoothVectorField_eq x v
  have := h X X x
  simp only [mlieBracket_self, Pi.zero_apply, map_zero, sub_zero] at this
  rw [this]
  exact sub_self _

/- The exterior derivative of a one-form is antisymmetric at every point. -/
theorem apply_swap [T2Space M] (h : IsExteriorDerivative I α dα) (x : M)
    (u v : TangentSpace I x) : dα x u v = - dα x v u := by
  have h1 := apply_self_eq_zero h x (u + v)
  have hu := apply_self_eq_zero h x u
  have hv := apply_self_eq_zero h x v
  simp only [map_add, add_apply] at h1
  linarith

/- In dimension three the pairing `dα + α ⊗ α` of a contact form is nondegenerate. -/
private theorem eq_zero_of_pairing_eq_zero [T2Space M] (hE : finrank ℝ E = 3)
    (hc : IsContactForm3 I α dα) (x : M) (u : TangentSpace I x)
    (hu : ∀ v : TangentSpace I x, dα x u v + α x u * α x v = 0) : u = 0 := by
  obtain ⟨hα, a, b, ha, hb, hab⟩ := hc.2 x
  have hself := apply_self_eq_zero hc.1 x
  have hαu : α x u = 0 := by
    have := hu u
    rw [hself u, zero_add] at this
    exact mul_self_eq_zero.mp this
  have hdu : ∀ v, dα x u v = 0 := fun v ↦ by simpa [hαu] using hu v
  -- the kernel of `α x` is a plane, spanned by `a` and `b`
  have hfin : finrank ℝ (TangentSpace I x) = 3 := hE
  have hker : finrank ℝ (LinearMap.ker (α x).toLinearMap) = 2 := by
    have h1 := (α x).toLinearMap.finrank_range_add_finrank_ker
    have h2 : finrank ℝ (LinearMap.range (α x).toLinearMap) = 1 := by
      have hsurj : LinearMap.range (α x).toLinearMap = ⊤ := by
        refine LinearMap.range_eq_top.2 (LinearMap.surjective ?_)
        intro h0
        exact hα (by ext v; exact congrArg (fun L : TangentSpace I x →ₗ[ℝ] ℝ ↦ L v) h0)
      rw [hsurj, finrank_top, finrank_self]
    omega
  have hli : LinearIndependent ℝ ![(⟨a, ha⟩ : LinearMap.ker (α x).toLinearMap), ⟨b, hb⟩] := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    have hst' : s • a + t • b = 0 := congrArg Subtype.val hst
    have h1 : dα x (s • a + t • b) b = 0 := by rw [hst']; simp
    have h2 : dα x (s • a + t • b) a = 0 := by rw [hst']; simp
    have hba : dα x b a = - dα x a b := apply_swap hc.1 x b a
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hself, mul_zero,
      add_zero, zero_add, hba, mul_neg, neg_eq_zero, mul_eq_zero, hab, or_false] at h1 h2
    exact ⟨h1, h2⟩
  have hspan := hli.span_eq_top_of_card_eq_finrank (by simp [hker])
  have hmem : (⟨u, hαu⟩ : LinearMap.ker (α x).toLinearMap) ∈
      Submodule.span ℝ (Set.range ![(⟨a, ha⟩ : LinearMap.ker (α x).toLinearMap), ⟨b, hb⟩]) := by
    rw [hspan]; trivial
  rw [Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, Set.union_empty,
    Set.singleton_union, Submodule.mem_span_pair] at hmem
  obtain ⟨s, t, hst⟩ := hmem
  have hst' : s • a + t • b = u := congrArg Subtype.val hst
  have h1 := hdu b
  have h2 := hdu a
  have hba : dα x b a = - dα x a b := apply_swap hc.1 x b a
  rw [← hst'] at h1 h2
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hself, mul_zero,
    add_zero, zero_add, hba, mul_neg, neg_eq_zero, mul_eq_zero, hab, or_false] at h1 h2
  rw [← hst', h1, h2]
  simp

omit [FiniteDimensional ℝ E] in
/- A Reeb vector field vanishes nowhere. -/
theorem reeb_ne_zero (hR : IsReebVectorField I α dα R) (x : M) : R x ≠ 0 := by
  intro h
  have := (hR x).1
  rw [h, map_zero] at this
  exact zero_ne_one this

omit [FiniteDimensional ℝ E] in
/- A covector read in the trivialization of the cotangent bundle at `x₀`. -/
theorem coord_oneForm (x₀ x : M) (hx : x ∈ (trivializationAt E (TangentSpace I) x₀).baseSet)
    (φ : TangentSpace I x →L[ℝ] ℝ) (u : E) :
    (trivializationAt (E →L[ℝ] ℝ) (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) x₀ ⟨x, φ⟩).2 u =
      φ ((trivializationAt E (TangentSpace I) x₀).symm x u) := by
  rw [hom_trivializationAt_apply]
  simp [ContinuousLinearMap.inCoordinates, Trivialization.symmL_apply _ hx]

omit [FiniteDimensional ℝ E] in
/- A bilinear form read in the trivialization at `x₀`. -/
theorem coord_twoForm (x₀ x : M) (hx : x ∈ (trivializationAt E (TangentSpace I) x₀).baseSet)
    (φ : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) (u v : E) :
    (trivializationAt (E →L[ℝ] E →L[ℝ] ℝ)
      (fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) x₀ ⟨x, φ⟩).2 u v =
      φ ((trivializationAt E (TangentSpace I) x₀).symm x u)
        ((trivializationAt E (TangentSpace I) x₀).symm x v) := by
  rw [hom_trivializationAt_apply]
  have hx' : x ∈ (trivializationAt (E →L[ℝ] ℝ)
      (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) x₀).baseSet := by
    simpa using hx
  simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply,
    Trivialization.symmL_apply _ hx]
  rw [Trivialization.continuousLinearMapAt_apply, Trivialization.coe_linearMapAt_of_mem _ hx']
  exact coord_oneForm x₀ x hx _ v

/- **Reeb vector fields are smooth.** On a Hausdorff manifold of dimension three, a pointwise
Reeb vector field of a contact form is a smooth vector field. -/
theorem contMDiff_reeb [T2Space M] (hE : finrank ℝ E = 3) (hc : IsContactForm3 I α dα)
    (hR : IsReebVectorField I α dα R) :
    ContMDiff I I.tangent ∞ (fun x ↦ (⟨x, R x⟩ : TangentBundle I M)) := by
  intro x₀
  refine (contMDiffAt_section_iff x₀).2 ?_
  have hα := (contMDiffAt_section_iff x₀).1 (α.contMDiff x₀)
  have hdα := (contMDiffAt_section_iff x₀).1 (dα.contMDiff x₀)
  set e := trivializationAt E (TangentSpace I (M := M)) x₀ with he
  have hx₀ : x₀ ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x₀
  set a : M → E →L[ℝ] ℝ := fun x ↦
    (trivializationAt (E →L[ℝ] ℝ) (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) x₀ ⟨x, α x⟩).2 with ha
  set A : M → E →L[ℝ] E →L[ℝ] ℝ := fun x ↦ (trivializationAt (E →L[ℝ] E →L[ℝ] ℝ)
      (fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) x₀ ⟨x, dα x⟩).2 with hA
  -- the pairing `dα + α ⊗ α` in coordinates
  set B : M → E →L[ℝ] E →L[ℝ] ℝ := fun x ↦ A x + (a x).smulRight (a x) with hB
  have hBs : ContMDiffAt I 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ) ∞ B x₀ := by
    refine hdα.add ?_
    have h1 : ContDiff ℝ ∞ (fun c : E →L[ℝ] ℝ ↦ c.smulRight c) := by
      exact contDiff_id.smulRight contDiff_id
    exact h1.contMDiff.contMDiffAt.comp x₀ hα
  have hBv : ∀ x ∈ e.baseSet, ∀ u v : E, B x u v =
      dα x (e.symm x u) (e.symm x v) + α x (e.symm x u) * α x (e.symm x v) := by
    intro x hx u v
    simp only [hB, hA, ha, add_apply, ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul]
    rw [coord_twoForm x₀ x hx, coord_oneForm x₀ x hx, coord_oneForm x₀ x hx]
  have hinv : (B x₀).IsInvertible := by
    have hinj : Function.Injective (B x₀) := by
      rw [injective_iff_map_eq_zero]
      intro u hu
      have h0 : e.symm x₀ u = 0 := by
        refine eq_zero_of_pairing_eq_zero hE hc x₀ _ fun v ↦ ?_
        have := hBv x₀ hx₀ u (e ⟨x₀, v⟩).2
        rw [hu] at this
        rw [e.symm_apply_apply_mk hx₀ v] at this
        simpa using this.symm
      have h1 : (e ⟨x₀, e.symm x₀ u⟩).2 = u := by
        rw [e.apply_mk_symm hx₀]
      rw [h0] at h1
      rw [← h1]
      exact (e.linear ℝ hx₀).map_zero
    have hdim : finrank ℝ E = finrank ℝ (E →L[ℝ] ℝ) := by
      rw [← (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := E) (F' := ℝ)).finrank_eq,
        Module.finrank_linearMap_self]
    have hbij := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (B x₀).toLinearMap) hdim).1 hinj
    exact ⟨(LinearEquiv.ofBijective (B x₀).toLinearMap ⟨hinj, hbij⟩).toContinuousLinearEquiv, by
      ext; rfl⟩
  have hBinv : ∀ᶠ x in 𝓝 x₀, (B x).IsInvertible := by
    obtain ⟨L, hL⟩ := hinv
    have := hBs.continuousAt.preimage_mem_nhds
      ((ContinuousLinearEquiv.isOpen (𝕜 := ℝ) (E := E) (F := E →L[ℝ] ℝ)).mem_nhds ⟨L, hL⟩)
    filter_upwards [this] with x hx
    exact hx
  have hkey : (fun x ↦ (e ⟨x, R x⟩).2) =ᶠ[𝓝 x₀] fun x ↦ (B x).inverse (a x) := by
    filter_upwards [hBinv, e.open_baseSet.mem_nhds hx₀] with x hx hxe
    obtain ⟨L, hL⟩ := hx
    have h1 : B x (e ⟨x, R x⟩).2 = a x := by
      ext v
      rw [hBv x hxe, e.symm_apply_apply_mk hxe, (hR x).1, (hR x).2, zero_add, one_mul, ha,
        coord_oneForm x₀ x hxe]
    rw [← h1, ← hL, ContinuousLinearMap.inverse_equiv]
    simp
  refine ContMDiffAt.congr_of_eventuallyEq ?_ hkey
  have h2 : ContMDiffAt I 𝓘(ℝ, (E →L[ℝ] ℝ) →L[ℝ] E) ∞ (fun x ↦ (B x).inverse) x₀ :=
    (hinv.contDiffAt_map_inverse).contMDiffAt.comp x₀ hBs
  exact h2.clm_apply hα

end MathlibExt.Geometry.WeinsteinConjecture3D.Internal
