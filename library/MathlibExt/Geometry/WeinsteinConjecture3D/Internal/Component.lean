/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib
public import MathlibExt.Geometry.WeinsteinConjecture3DDefs

import MathlibExt.Geometry.Manifold.Riemannian.MetricOfSmoothPairings
import MathlibExt.Geometry.WeinsteinConjecture3D.Internal.FormsFromPairings
import MathlibExt.Geometry.WeinsteinConjecture3D.Internal.FrameCalculus
import MathlibExt.Geometry.WeinsteinConjecture3D.Internal.ReebField

/-!
# Reduction to a connected component

A connected component of a closed manifold is open and closed, so it is a closed connected manifold,
and the contact form and its Reeb field restrict to it.
-/

@[expose] public section

open Bundle Filter Module Set VectorField
open scoped Manifold ContDiff Topology Bundle

namespace MathlibExt.Geometry.WeinsteinConjecture3D.Internal

open MathlibExt.Geometry.WeinsteinConjecture3DWanted.Geometry.WeinsteinConjecture3DProblem

section Restriction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-! ### The inclusion of an open set -/

/- The derivative of the inclusion of an open set is the identity, in the preferred charts. -/
private theorem hasMFDerivAt_subtype_val {U : TopologicalSpace.Opens M} (x : U) :
    HasMFDerivAt I I (Subtype.val : U → M) x (ContinuousLinearMap.id ℝ E) := by
  refine ⟨continuous_subtype_val.continuousAt, ?_⟩
  refine (hasFDerivWithinAt_id _ _).congr_of_eventuallyEq ?_ ?_
  · filter_upwards [extChartAt_target_mem_nhdsWithin (I := I) x] with z hz
    exact (extChartAt I x).right_inv hz
  · exact (extChartAt I x).right_inv (mem_extChartAt_target x)

private theorem mfderiv_subtype_val {U : TopologicalSpace.Opens M} (x : U) :
    mfderiv I I (Subtype.val : U → M) x = ContinuousLinearMap.id ℝ E :=
  (hasMFDerivAt_subtype_val x).mfderiv

variable [IsManifold I ∞ M]

/- A smooth field on an open set, as a map to the tangent bundle of the whole manifold. -/
private theorem contMDiff_field_subtype_val {U : TopologicalSpace.Opens M}
    (X : SmoothVectorField I (M := U)) :
    ContMDiff I I.tangent ∞ (fun x : U ↦ (⟨x.1, X x⟩ : TangentBundle I M)) := by
  have h1 : ContMDiff I.tangent I.tangent ∞ (tangentMap I I (Subtype.val : U → M)) :=
    (contMDiff_subtype_val (n := ∞)).contMDiff_tangentMap (by simp)
  refine (h1.comp X.contMDiff).congr fun x ↦ ?_
  change (⟨x.1, X x⟩ : TangentBundle I M) = ⟨x.1, mfderiv I I (Subtype.val : U → M) x (X x)⟩
  rw [mfderiv_subtype_val]
  rfl

variable [FiniteDimensional ℝ E] [T2Space M]

/- A smooth field on an open set agrees near each point of the set with a global one. -/
private theorem exists_field_eventuallyEq {U : TopologicalSpace.Opens M}
    (X : SmoothVectorField I (M := U)) (x₀ : U) :
    ∃ S : SmoothVectorField I (M := M), ∀ᶠ y : U in 𝓝 x₀, S y.1 = X y := by
  classical
  let s : ∀ y : M, TangentSpace I y := fun y ↦ if h : y ∈ U then X ⟨y, h⟩ else (0 : E)
  have hs : ∀ y : U, s y.1 = X y := fun y ↦ dite_eq_left y.2
  have h1 : ContMDiffOn I I.tangent ∞ (fun x ↦ (⟨x, s x⟩ : TangentBundle I M)) U := fun y hy ↦ by
    refine ContMDiffAt.contMDiffWithinAt ?_
    refine (contMDiffAt_subtype_iff (x := (⟨y, hy⟩ : U))).1 ?_
    refine ((contMDiff_field_subtype_val X) ⟨y, hy⟩).congr_of_eventuallyEq
      (Eventually.of_forall fun z ↦ ?_)
    change (⟨z.1, s z.1⟩ : TangentBundle I M) = ⟨z.1, X z⟩
    rw [hs z]
  obtain ⟨S, hS⟩ := exists_contMDiffSection_eventuallyEq (I := I) (n := ⊤) U.isOpen h1 x₀.2
  refine ⟨S, ?_⟩
  filter_upwards [continuous_subtype_val.continuousAt.eventually hS] with y hy
  rw [hy, hs]

omit [T2Space M] in
/- The Lie bracket of two fields on an open set, computed with global fields. -/
private theorem mlieBracket_subtype_val {U : TopologicalSpace.Opens M}
    {X Y : SmoothVectorField I (M := U)} {S T : SmoothVectorField I (M := M)} {x : U}
    (hS : ∀ᶠ y : U in 𝓝 x, S y.1 = X y) (hT : ∀ᶠ y : U in 𝓝 x, T y.1 = Y y) :
    mlieBracket I X Y x = mlieBracket I S T x.1 := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have h2 : IsManifold I (minSmoothness ℝ 2) M := by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact IsManifold.of_le (n := ∞) (by simp)
  have h3 : IsManifold I (minSmoothness ℝ 2) U := by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact IsManifold.of_le (n := ∞) (by simp)
  have hp : ∀ (S : SmoothVectorField I (M := M)) (y : U),
      mpullback I I (Subtype.val : U → M) S y = S y.1 := fun S y ↦ by
    rw [mpullback_apply, mfderiv_subtype_val]
    exact congrArg (fun L : E →L[ℝ] E ↦ L (S y.1)) ContinuousLinearMap.inverse_id
  have e1 : (X : ∀ y : U, TangentSpace I y) =ᶠ[𝓝 x] mpullback I I (Subtype.val : U → M) S := by
    filter_upwards [hS] with y hy
    rw [hp, hy]
  have e2 : (Y : ∀ y : U, TangentSpace I y) =ᶠ[𝓝 x] mpullback I I (Subtype.val : U → M) T := by
    filter_upwards [hT] with y hy
    rw [hp, hy]
  rw [e1.mlieBracket_vectorField_eq e2, ← mpullback_mlieBracket (n := ∞)
    ((S.contMDiff x.1).mdifferentiableAt (by simp)) ((T.contMDiff x.1).mdifferentiableAt (by simp))
    (contMDiff_subtype_val x) (by rw [minSmoothness_of_isRCLikeNormedField]; simp), mpullback_apply,
    mfderiv_subtype_val]
  exact congrArg (fun L : E →L[ℝ] E ↦ L (mlieBracket I S T x.1)) ContinuousLinearMap.inverse_id

/-! ### Restriction of forms -/

/- **Smooth two-forms from smooth pairings.** A field of bilinear forms on the tangent spaces whose
values on all pairs of smooth vector fields are smooth functions is a smooth two-form. -/
theorem exists_twoForm_of_apply
    (φ : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (h : ∀ X Y : SmoothVectorField I (M := M), ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x ↦ φ x (X x) (Y x))) :
    ∃ a : TwoForm I (M := M), ∀ x, a x = φ x := by
  refine ⟨⟨φ, fun x₀ ↦ (contMDiffAt_section_iff x₀).2 ?_⟩, fun x ↦ rfl⟩
  set e := trivializationAt E (TangentSpace I (M := M)) x₀ with he
  have hx₀ : x₀ ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x₀
  let b := Module.finBasis ℝ E
  -- the coordinate of `φ` in terms of its values on a local frame
  let c : Fin (finrank ℝ E) → E →L[ℝ] ℝ := fun i ↦ (b.coord i).toContinuousLinearMap
  have hkey : (fun x ↦ (trivializationAt (E →L[ℝ] E →L[ℝ] ℝ)
      (fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) x₀ ⟨x, φ x⟩).2) =ᶠ[𝓝 x₀]
      fun x ↦ ∑ i, ∑ j, (φ x (e.localFrame b i x) (e.localFrame b j x)) •
        (c i).smulRight (c j) := by
    filter_upwards [e.open_baseSet.mem_nhds hx₀] with x hx
    ext u v
    rw [coord_twoForm x₀ x hx, ← he]
    have h1 : ∀ u, e.symm x u = ∑ i, b.repr u i • e.localFrame b i x := fun u ↦ by
      conv_lhs => rw [← b.sum_repr u]
      rw [← e.symmL_apply (R := ℝ) hx, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, e.symmL_apply hx]
      simp [e.localFrame_apply_of_mem_baseSet b hx, Trivialization.basisAt]
    rw [h1 u, map_sum, sum_apply, sum_apply, sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, smul_apply, h1 v, map_sum, sum_apply, sum_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, smul_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_apply,
      smul_eq_mul, smul_eq_mul, smul_eq_mul]
    change b.repr u i * (b.repr v j * _) = _ * (b.repr u i * b.repr v j)
    ring
  refine ContMDiffAt.congr_of_eventuallyEq ?_ hkey
  refine ContMDiffAt.sum fun i _ ↦ ContMDiffAt.sum fun j _ ↦ ?_
  have hs : ContMDiffAt I 𝓘(ℝ, ℝ) ∞
      (fun x ↦ φ x (e.localFrame b i x) (e.localFrame b j x)) x₀ := by
    obtain ⟨S, hS⟩ := exists_contMDiffSection_eventuallyEq (I := I) (n := ⊤) e.open_baseSet
      (e.contMDiffOn_localFrame_baseSet ∞ b i) hx₀
    obtain ⟨T, hT⟩ := exists_contMDiffSection_eventuallyEq (I := I) (n := ⊤) e.open_baseSet
      (e.contMDiffOn_localFrame_baseSet ∞ b j) hx₀
    refine (h S T x₀).congr_of_eventuallyEq ?_
    filter_upwards [hS, hT] with y hy hz
    rw [hy, hz]
  exact hs.smul contMDiffAt_const

/- The restriction of a one-form to an open set. -/
private theorem exists_oneForm_restrict (α : OneForm I (M := M)) (U : TopologicalSpace.Opens M) :
    ∃ β : OneForm I (M := U), ∀ (x : U) (v : E), β x v = α x.1 v := by
  obtain ⟨β, hβ⟩ := exists_oneForm_of_apply (M := U) (I := I) (fun x ↦ (α x.1 : E →L[ℝ] ℝ))
    fun X x₀ ↦ by
      obtain ⟨S, hS⟩ := exists_field_eventuallyEq X x₀
      refine (((contMDiff_oneForm_apply α S.contMDiff).comp contMDiff_subtype_val) x₀
        |>.congr_of_eventuallyEq ?_)
      filter_upwards [hS] with y hy
      change α y.1 (X y) = α y.1 (S y.1)
      rw [hy]
  exact ⟨β, fun x v ↦ congrArg (fun L : E →L[ℝ] ℝ ↦ L v) (hβ x)⟩

/- The restriction of a two-form to an open set. -/
private theorem exists_twoForm_restrict (α : TwoForm I (M := M)) (U : TopologicalSpace.Opens M) :
    ∃ β : TwoForm I (M := U), ∀ (x : U) (u v : E), β x u v = α x.1 u v := by
  obtain ⟨β, hβ⟩ := exists_twoForm_of_apply (M := U) (I := I)
    (fun x ↦ (α x.1 : E →L[ℝ] E →L[ℝ] ℝ)) fun X Y x₀ ↦ by
      obtain ⟨S, hS⟩ := exists_field_eventuallyEq X x₀
      obtain ⟨T, hT⟩ := exists_field_eventuallyEq Y x₀
      refine (((contMDiff_twoForm_apply α S.contMDiff T.contMDiff).comp contMDiff_subtype_val) x₀
        |>.congr_of_eventuallyEq ?_)
      filter_upwards [hS, hT] with y hy hz
      change α y.1 (X y) (Y y) = α y.1 (S y.1) (T y.1)
      rw [hy, hz]
  exact ⟨β, fun x u v ↦ congrArg (fun L : E →L[ℝ] E →L[ℝ] ℝ ↦ L u v) (hβ x)⟩

/- The exterior derivative of the restriction of a one-form. -/
private theorem isExteriorDerivative_restrict {α : OneForm I (M := M)} {dα : TwoForm I (M := M)}
    (h : IsExteriorDerivative I α dα) {U : TopologicalSpace.Opens M} {β : OneForm I (M := U)}
    {dβ : TwoForm I (M := U)} (hβ : ∀ (x : U) (v : E), β x v = α x.1 v)
    (hdβ : ∀ (x : U) (u v : E), dβ x u v = dα x.1 u v) : IsExteriorDerivative I β dβ := by
  intro X Y x
  obtain ⟨S, hS⟩ := exists_field_eventuallyEq X x
  obtain ⟨T, hT⟩ := exists_field_eventuallyEq Y x
  have hder : ∀ (S T : SmoothVectorField I (M := M)) (X Y : SmoothVectorField I (M := U)),
      (∀ᶠ y : U in 𝓝 x, S y.1 = X y) → (∀ᶠ y : U in 𝓝 x, T y.1 = Y y) →
        mfderiv I 𝓘(ℝ, ℝ) (fun y : U ↦ β y (Y y)) x (X x) =
          mfderiv I 𝓘(ℝ, ℝ) (fun y : M ↦ α y (T y)) x.1 (S x.1) := fun S T X Y hS hT ↦ by
    have h1 : (fun y : U ↦ β y (Y y)) =ᶠ[𝓝 x] (fun y : M ↦ α y (T y)) ∘ Subtype.val := by
      filter_upwards [hT] with y hy
      change β y (Y y) = α y.1 (T y.1)
      rw [hy]
      exact hβ y (Y y)
    have h2 := ((contMDiff_oneForm_apply α T.contMDiff) x.1).mdifferentiableAt (by simp)
    rw [h1.mfderiv_eq, mfderiv_comp x h2 (hasMFDerivAt_subtype_val x).mdifferentiableAt,
      mfderiv_subtype_val, hS.self_of_nhds]
    rfl
  have h1 := h S T x.1
  simp only at h1 ⊢
  rw [hder S T X Y hS hT, hder T S Y X hT hS, mlieBracket_subtype_val hS hT]
  refine (hdβ x (X x) (Y x)).trans ?_
  rw [hS.self_of_nhds, hT.self_of_nhds] at h1
  refine h1.trans ?_
  rw [hS.self_of_nhds, hT.self_of_nhds]
  exact congrArg _ (hβ x _).symm

end Restriction

/- **Reduction to connected manifolds.** Let `M` be a nonempty closed manifold. If on every
connected compact open subset of `M` the Reeb field of every contact form has a closed orbit, then
the Reeb field of every contact form on `M` has a closed orbit. -/
theorem hasClosedReebOrbit_of_connected {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [T2Space M] [CompactSpace M] [Nonempty M]
    (h : ∀ U : TopologicalSpace.Opens M, ConnectedSpace U → CompactSpace U →
      ∀ (α : OneForm I (M := U)) (dα : TwoForm I (M := U)) (R : ∀ x : U, TangentSpace I x),
        IsContactForm3 I α dα → IsReebVectorField I α dα R → HasClosedReebOrbit I R)
    (α : OneForm I (M := M)) (dα : TwoForm I (M := M)) (R : ∀ x : M, TangentSpace I x)
    (hα : IsContactForm3 I α dα) (hR : IsReebVectorField I α dα R) : HasClosedReebOrbit I R := by
  have : LocallyConnectedSpace H := I.toHomeomorph.isOpenEmbedding.locallyConnectedSpace
  have : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace H M
  obtain ⟨x₀⟩ := ‹Nonempty M›
  let U : TopologicalSpace.Opens M := ⟨connectedComponent x₀, isOpen_connectedComponent⟩
  have hU : ConnectedSpace U := isConnected_iff_connectedSpace.1 isConnected_connectedComponent
  have hU' : CompactSpace U := isCompact_iff_compactSpace.1 isClosed_connectedComponent.isCompact
  obtain ⟨β, hβ⟩ := exists_oneForm_restrict α U
  obtain ⟨dβ, hdβ⟩ := exists_twoForm_restrict dα U
  have hc : IsContactForm3 I β dβ := by
    refine ⟨isExteriorDerivative_restrict hα.1 hβ hdβ, fun x ↦ ?_⟩
    obtain ⟨h1, u, v, hu, hv, huv⟩ := hα.2 x.1
    refine ⟨fun h0 ↦ h1 ?_, u, v, (hβ x u).trans hu, (hβ x v).trans hv, ?_⟩
    · ext w
      refine (hβ x w).symm.trans ?_
      rw [h0]
      rfl
    · rw [show dβ x u v = dα x.1 u v from hdβ x u v]
      exact huv
  obtain ⟨γ, T, hT, hper, ⟨hγ, hγ'⟩, s, t, hst⟩ := h U hU hU' β dβ (fun x ↦ (R x.1 : E)) hc
    fun x ↦ ⟨(hβ x _).trans (hR x.1).1, fun v ↦ (hdβ x _ v).trans ((hR x.1).2 v)⟩
  refine ⟨Subtype.val ∘ γ, T, hT, fun t ↦ congrArg Subtype.val (hper t),
    ⟨contMDiff_subtype_val.comp hγ, fun t ↦ ?_⟩, s, t, fun h ↦ hst (Subtype.ext h)⟩
  rw [mfderiv_comp t (hasMFDerivAt_subtype_val (γ t)).mdifferentiableAt
    ((hγ t).mdifferentiableAt (by simp)), mfderiv_subtype_val]
  exact hγ' t

end MathlibExt.Geometry.WeinsteinConjecture3D.Internal
