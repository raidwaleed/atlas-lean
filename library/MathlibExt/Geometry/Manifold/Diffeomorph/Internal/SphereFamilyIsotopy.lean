/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Geometry.Manifold.Instances.Sphere
import MathlibExt.Geometry.Manifold.Diffeomorph.Internal.LocalDeformation
import MathlibExt.Geometry.Manifold.Diffeomorph.PlaneIsotopy
import Mathlib.Analysis.InnerProductSpace.Calculus

@[expose] public section

/-!
# Isotopies of families of diffeomorphisms of the two-sphere

Consider a smooth family of diffeomorphisms, with smooth inverses, of the unit sphere of a
three-dimensional real inner product space, and suppose that its maps are the identity for large
parameters. Then it is smoothly isotopic to a smooth family of linear isometries, through
diffeomorphisms that are the identity for large parameters.
-/

noncomputable section

open scoped ContDiff InnerProductSpace Manifold Topology
open Metric (sphere)
open Set

namespace Diffeomorph.Internal

/-! ### Smooth families of diffeomorphisms -/

section Family

variable {Q Q' E H M : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [NormedAddCommGroup Q']
  [NormedSpace ℝ Q'] [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace H M]

/-- `F` is a smooth family of self-maps of a manifold, parametrized by a normed space, with the
smooth family `F'` of inverse maps. -/
private structure IsDiffeoFamily (I : ModelWithCorners ℝ E H) (F F' : Q × M → M) : Prop where
  smooth : ContMDiff (𝓘(ℝ, Q).prod I) I ∞ F
  smooth' : ContMDiff (𝓘(ℝ, Q).prod I) I ∞ F'
  right_inv : ∀ q x, F (q, F' (q, x)) = x
  left_inv : ∀ q x, F' (q, F (q, x)) = x

namespace IsDiffeoFamily

variable {I : ModelWithCorners ℝ E H} {F F' G G' : Q × M → M}

/-- The inverse maps form a family of diffeomorphisms. -/
private lemma inv (h : IsDiffeoFamily I F F') : IsDiffeoFamily I F' F :=
  ⟨h.smooth', h.smooth, h.left_inv, h.right_inv⟩

/-- The compositions of the maps of two families form a family of diffeomorphisms. -/
private lemma comp (h : IsDiffeoFamily I F F') (k : IsDiffeoFamily I G G') :
    IsDiffeoFamily I (fun z ↦ F (z.1, G z)) fun z ↦ G' (z.1, F' z) where
  smooth := h.smooth.comp (contMDiff_fst.prodMk k.smooth)
  smooth' := k.smooth'.comp (contMDiff_fst.prodMk h.smooth')
  right_inv q x := by simp only [k.right_inv, h.right_inv]
  left_inv q x := by simp only [h.left_inv, k.left_inv]

/-- A smooth change of parameters gives a family of diffeomorphisms. -/
private lemma reparam (h : IsDiffeoFamily I F F') {φ : Q' → Q} (hφ : ContDiff ℝ ∞ φ) :
    IsDiffeoFamily I (fun z : Q' × M ↦ F (φ z.1, z.2)) fun z ↦ F' (φ z.1, z.2) where
  smooth := h.smooth.comp ((hφ.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)
  smooth' := h.smooth'.comp ((hφ.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)
  right_inv q := h.right_inv (φ q)
  left_inv q := h.left_inv (φ q)

end IsDiffeoFamily

end Family

section Sphere

variable {Q V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {n : ℕ}

/-- The restrictions of a family of linear isometries to the unit sphere. -/
private def isometryFamily (A : Q → V ≃ₗᵢ[ℝ] V) (z : Q × sphere (0 : V) 1) : sphere (0 : V) 1 :=
  ⟨A z.1 z.2, by simp⟩

variable [Fact (Module.finrank ℝ V = n + 1)]

/-- The restrictions of a smooth family of linear isometries to the unit sphere form a smooth family
of diffeomorphisms. -/
private lemma isDiffeoFamily_isometryFamily [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    {A : Q → V ≃ₗᵢ[ℝ] V}
    (hA : ContDiff ℝ ∞ fun q ↦ ((A q).toContinuousLinearEquiv : V →L[ℝ] V)) :
    IsDiffeoFamily (𝓡 n) (isometryFamily A) (isometryFamily fun q ↦ (A q).symm) := by
  have : FiniteDimensional ℝ V := .of_fact_finrank_eq_succ n
  have hs : ∀ {A : Q → V ≃ₗᵢ[ℝ] V},
      ContDiff ℝ ∞ (fun q ↦ ((A q).toContinuousLinearEquiv : V →L[ℝ] V)) →
      ContMDiff (𝓘(ℝ, Q).prod (𝓡 n)) (𝓡 n) ∞ (isometryFamily A) := by
    intro A hA
    have h1 : ContMDiff 𝓘(ℝ, (V →L[ℝ] V) × V) 𝓘(ℝ, V) ∞ fun z : (V →L[ℝ] V) × V ↦ z.1 z.2 :=
      (contDiff_fst.clm_apply contDiff_snd).contMDiff
    exact (h1.comp ((hA.contMDiff.comp contMDiff_fst).prodMk_space
      (contMDiff_coe_sphere.comp contMDiff_snd))).codRestrict_sphere fun z ↦ by simp
  refine ⟨hs hA, hs ?_, fun q x ↦ Subtype.ext ((A q).apply_symm_apply x),
    fun q x ↦ Subtype.ext ((A q).symm_apply_apply x)⟩
  rw [contDiff_iff_contDiffAt]
  intro q
  refine ((contDiffAt_map_inverse (A q).toContinuousLinearEquiv).comp q
    hA.contDiffAt).congr_of_eventuallyEq (.of_forall fun r ↦ ?_)
  exact (ContinuousLinearMap.inverse_equiv (A r).toContinuousLinearEquiv).symm

/-! ### Stereographic charts -/

private lemma chart_mem_maximalAtlas (v : sphere (0 : V) 1) :
    stereographic' n v ∈ IsManifold.maximalAtlas (𝓡 n) ∞ (sphere (0 : V) 1) :=
  IsManifold.subset_maximalAtlas ⟨v, rfl⟩

/-- The stereographic chart at `v` is smooth away from `v`. -/
private lemma contMDiffAt_chart {v x : sphere (0 : V) 1} (hx : x ≠ v) :
    ContMDiffAt (𝓡 n) (𝓡 n) ∞ (stereographic' n v) x := by
  refine (contMDiffOn_of_mem_maximalAtlas (chart_mem_maximalAtlas v)).contMDiffAt ?_
  rw [stereographic'_source]
  exact isOpen_compl_singleton.mem_nhds hx

/-- The inverse of the stereographic chart at `v` is smooth. -/
private lemma contMDiff_chart_symm (v : sphere (0 : V) 1) :
    ContMDiff (𝓡 n) (𝓡 n) ∞ (stereographic' n v).symm := by
  have := contMDiffOn_symm_of_mem_maximalAtlas (chart_mem_maximalAtlas (n := n) v)
  rwa [stereographic'_target, contMDiffOn_univ] at this

/-- The inverse of the stereographic chart at `v` does not take the value `v`. -/
private lemma chart_symm_ne (v : sphere (0 : V) 1) (y : EuclideanSpace ℝ (Fin n)) :
    (stereographic' n v).symm y ≠ v := by
  have := (stereographic' n v).map_target (x := y) (by simp)
  rwa [stereographic'_source] at this

/-- Away from `v`, the inverse of the stereographic chart at `v` undoes the chart. -/
private lemma chart_symm_chart {v x : sphere (0 : V) 1} (hx : x ≠ v) :
    (stereographic' n v).symm (stereographic' n v x) = x :=
  (stereographic' n v).left_inv (by rwa [stereographic'_source])

/-- The stereographic chart at `v` undoes its inverse. -/
private lemma chart_chart_symm (v : sphere (0 : V) 1) (y : EuclideanSpace ℝ (Fin n)) :
    stereographic' n v ((stereographic' n v).symm y) = y :=
  (stereographic' n v).right_inv (by simp)

/-- The stereographic chart at `-v` maps `v` to the origin. -/
private lemma chart_center (v : sphere (0 : V) 1) : stereographic' n (-v) v = 0 := by
  have h := stereographic_apply_neg (-v)
  rw [neg_neg] at h
  rw [stereographic', OpenPartialHomeomorph.trans_apply, h]
  exact map_zero
    (OrthonormalBasis.fromOrthogonalSpanSingleton n (ne_zero_of_mem_unit_sphere (-v))).repr

/-- The inverse of the stereographic chart at `-v` maps the origin to `v`. -/
private lemma chart_symm_zero (v : sphere (0 : V) 1) : (stereographic' n (-v)).symm 0 = v := by
  rw [← chart_center v, chart_symm_chart (ne_neg_of_mem_unit_sphere ℝ v)]

/-! ### Families of diffeomorphisms in a stereographic chart -/

open scoped Classical in
/-- The family of self-maps of the sphere that fix `v` and are given by `H` in the stereographic
chart at `v`. -/
private def lift (v : sphere (0 : V) 1)
    (H : Q × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (z : Q × sphere (0 : V) 1) :
    sphere (0 : V) 1 :=
  if z.2 = v then v else (stereographic' n v).symm (H (z.1, stereographic' n v z.2))

variable {v x : sphere (0 : V) 1}
  {H H' : Q × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}

/-- The maps of the lifted family fix the centre `v` of the projection. -/
private lemma lift_self (v : sphere (0 : V) 1)
    (H : Q × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (q : Q) :
    lift v H (q, v) = v := ite_eq_left rfl

/-- The lifted family away from the centre `v` of the projection. -/
private lemma lift_of_ne (H : Q × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (q : Q)
    (hx : x ≠ v) :
    lift v H (q, x) = (stereographic' n v).symm (H (q, stereographic' n v x)) := ite_eq_right hx

/-- The lifted map fixes a point if the original map fixes its stereographic coordinates. -/
private lemma lift_eq_self {q : Q} (h : H (q, stereographic' n v x) = stereographic' n v x) :
    lift v H (q, x) = x := by
  by_cases hx : x = v
  · rw [hx, lift_self]
  · rw [lift_of_ne H q hx, h, chart_symm_chart hx]

private lemma lift_lift (h : ∀ q y, H (q, H' (q, y)) = y) (q : Q) (x : sphere (0 : V) 1) :
    lift v H (q, lift v H' (q, x)) = x := by
  by_cases hx : x = v
  · rw [hx, lift_self, lift_self]
  · rw [lift_of_ne H' q hx, lift_of_ne H q (chart_symm_ne v _), chart_chart_symm, h,
      chart_symm_chart hx]

variable [NormedAddCommGroup Q] [NormedSpace ℝ Q]

private lemma contMDiff_lift (hH : ContDiff ℝ ∞ H) {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK : IsCompact K) (hHK : ∀ q, ∀ y ∉ K, H (q, y) = y) :
    ContMDiff (𝓘(ℝ, Q).prod (𝓡 n)) (𝓡 n) ∞ (lift v H) := by
  rintro ⟨q, x⟩
  by_cases hx : x = v
  · -- near `v` the family is constant
    have hc : IsCompact ((stereographic' n v).symm '' K) :=
      hK.image (contMDiff_chart_symm v).continuous
    refine contMDiffAt_snd.congr_of_eventuallyEq ?_
    filter_upwards [(hc.isClosed.isOpen_compl.preimage continuous_snd).mem_nhds
      (show (q, x) ∈ _ from fun ⟨y, _, hy⟩ ↦ chart_symm_ne v y (hy.trans hx))] with z hz
    by_cases hzv : z.2 = v
    · rw [show z = (z.1, z.2) from rfl, hzv, lift_self]
    · exact lift_eq_self (hHK _ _ fun h ↦ hz ⟨_, h, chart_symm_chart hzv⟩)
  · have h1 : ContMDiffAt (𝓘(ℝ, Q).prod (𝓡 n)) 𝓘(ℝ, Q × EuclideanSpace ℝ (Fin n)) ∞
        (fun z : Q × sphere (0 : V) 1 ↦ (z.1, stereographic' n v z.2)) (q, x) :=
      contMDiffAt_fst.prodMk_space ((contMDiffAt_chart hx).comp (q, x) contMDiffAt_snd)
    refine ((contMDiff_chart_symm v).contMDiffAt.comp (q, x)
      (hH.contMDiff.contMDiffAt.comp (q, x) h1)).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_ne.preimage continuous_snd).mem_nhds hx] with z hz
    exact lift_of_ne H z.1 hz

/-- A smooth family of diffeomorphisms of the Euclidean space, with smooth inverses, that all are
the identity outside one compact set gives a smooth family of diffeomorphisms of the sphere. -/
private lemma isDiffeoFamily_lift (hH : ContDiff ℝ ∞ H) (hH' : ContDiff ℝ ∞ H')
    (h1 : ∀ q y, H (q, H' (q, y)) = y) (h2 : ∀ q y, H' (q, H (q, y)) = y)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K) (hHK : ∀ q, ∀ y ∉ K, H (q, y) = y) :
    IsDiffeoFamily (𝓡 n) (lift v H) (lift v H') :=
  ⟨contMDiff_lift hH hK hHK, contMDiff_lift hH' hK fun q y hy ↦ by
    have := h2 q y
    rwa [hHK q y hy] at this, lift_lift h1, lift_lift h2⟩

/-! ### Derivatives in stereographic charts -/

/-- The derivative at the origin of the inverse of the stereographic chart at `-v` is a linear
isometry into the orthogonal complement of `v`. -/
private lemma exists_hasFDerivAt_chart_symm (v : sphere (0 : V) 1) :
    ∃ J : EuclideanSpace ℝ (Fin n) →ₗᵢ[ℝ] V, (∀ w, ⟪(v : V), J w⟫_ℝ = 0) ∧
      HasFDerivAt (fun y ↦ ((stereographic' n (-v)).symm y : V)) J.toContinuousLinearMap 0 := by
  let U : (ℝ ∙ ((-v : sphere (0 : V) 1) : V))ᗮ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
    (OrthonormalBasis.fromOrthogonalSpanSingleton n (ne_zero_of_mem_unit_sphere (-v))).repr
  refine ⟨(ℝ ∙ ((-v : sphere (0 : V) 1) : V))ᗮ.subtypeₗᵢ.comp U.symm.toLinearIsometry,
    fun w ↦ ?_, ?_⟩
  · have h : ⟪-(v : V), (U.symm w : V)⟫_ℝ = 0 :=
      Submodule.mem_orthogonal_singleton_iff_inner_right.mp (U.symm w).2
    rwa [inner_neg_left, neg_eq_zero] at h
  · have h1 : (fun y ↦ ((stereographic' n (-v)).symm y : V)) =
        (stereoInvFunAux ((-v : sphere (0 : V) 1) : V) ∘ ((↑) : (ℝ ∙ _)ᗮ → V)) ∘ U.symm := by
      funext y
      rw [stereographic'_symm_apply]
      simp only [Function.comp_apply, stereoInvFunAux_apply, smul_add]
      rfl
    rw [h1]
    have h2 : HasFDerivAt U.symm (U.symm.toContinuousLinearEquiv : _ →L[ℝ] _) 0 :=
      U.symm.toContinuousLinearEquiv.hasFDerivAt
    exact HasFDerivAt.comp (0 : EuclideanSpace ℝ (Fin n))
      (by rw [map_zero]; exact hasFDerivAt_stereoInvFunAux_comp_coe _) h2

variable {Φ Φ' : sphere (0 : V) 1 → sphere (0 : V) 1}

/-- A smooth self-map of the sphere is smooth in stereographic coordinates near a point that is not
mapped to the centre `w` of the second projection. -/
private lemma contDiffAt_chart_comp (hΦ : ContMDiff (𝓡 n) (𝓡 n) ∞ Φ) {v w : sphere (0 : V) 1}
    {y : EuclideanSpace ℝ (Fin n)} (hy : Φ ((stereographic' n v).symm y) ≠ w) :
    ContDiffAt ℝ ∞ (fun y ↦ stereographic' n w (Φ ((stereographic' n v).symm y))) y :=
  contMDiffAt_iff_contDiffAt.mp ((contMDiffAt_chart hy).comp y
    (hΦ.comp (contMDiff_chart_symm v)).contMDiffAt)

/-- The derivative at `v` of a self-map `Φ` of the sphere with `Φ v = w`, as a map to `V`, in terms
of its derivative in the stereographic charts at `-v` and `-w`. -/
private lemma fderiv_chart_symm_eq (hΦ : ContMDiff (𝓡 n) (𝓡 n) ∞ Φ) {v w : sphere (0 : V) 1}
    (hw : Φ v = w) {J : EuclideanSpace ℝ (Fin n) →L[ℝ] V}
    (hJ : HasFDerivAt (fun y ↦ ((stereographic' n (-w)).symm y : V)) J 0) :
    fderiv ℝ (fun y ↦ (Φ ((stereographic' n (-v)).symm y) : V)) 0 =
      J.comp (fderiv ℝ (fun y ↦ stereographic' n (-w) (Φ ((stereographic' n (-v)).symm y))) 0) := by
  have h0 : Φ ((stereographic' n (-v)).symm 0) = w := by rw [chart_symm_zero, hw]
  have hne : Φ ((stereographic' n (-v)).symm 0) ≠ -w := by
    rw [h0]
    exact ne_neg_of_mem_unit_sphere ℝ w
  have h1 := ((contDiffAt_chart_comp hΦ hne).differentiableAt (by simp)).hasFDerivAt
  have h2 : HasFDerivAt (fun y ↦ ((stereographic' n (-w)).symm (stereographic' n (-w)
      (Φ ((stereographic' n (-v)).symm y))) : V)) (J.comp _) 0 :=
    HasFDerivAt.comp (g := fun y ↦ ((stereographic' n (-w)).symm y : V)) 0
      (by rw [h0, chart_center]; exact hJ) h1
  refine (h2.congr_of_eventuallyEq ?_).fderiv
  filter_upwards [(hΦ.comp (contMDiff_chart_symm (-v))).continuous.continuousAt.eventually_ne hne]
    with y hy
  exact congrArg _ (chart_symm_chart hy).symm

/-- A smooth self-map of the sphere with a smooth left inverse has injective derivatives. -/
private lemma injective_fderiv_chart_symm (hΦ : ContMDiff (𝓡 n) (𝓡 n) ∞ Φ)
    (hΦ' : ContMDiff (𝓡 n) (𝓡 n) ∞ Φ') (h : ∀ x, Φ' (Φ x) = x) (v : sphere (0 : V) 1) :
    Function.Injective (fderiv ℝ (fun y ↦ (Φ ((stereographic' n (-v)).symm y) : V)) 0) := by
  obtain ⟨J, -, hJ⟩ := exists_hasFDerivAt_chart_symm (n := n) (Φ v)
  rw [fderiv_chart_symm_eq hΦ rfl hJ]
  refine J.injective.comp ?_
  -- the map in the charts has a left inverse near the origin
  let κ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun y ↦
    stereographic' n (-v) (Φ' ((stereographic' n (-Φ v)).symm y))
  have h0 : Φ ((stereographic' n (-v)).symm 0) = Φ v := by rw [chart_symm_zero]
  have hne : Φ ((stereographic' n (-v)).symm 0) ≠ -Φ v := by
    rw [h0]
    exact ne_neg_of_mem_unit_sphere ℝ _
  have h1 := ((contDiffAt_chart_comp hΦ hne).differentiableAt (by simp)).hasFDerivAt
  have h2 : HasFDerivAt κ (fderiv ℝ κ 0)
      (stereographic' n (-Φ v) (Φ ((stereographic' n (-v)).symm 0))) := by
    rw [h0, chart_center]
    refine ((contDiffAt_chart_comp hΦ' ?_).differentiableAt (by simp)).hasFDerivAt
    rw [chart_symm_zero, h]
    exact ne_neg_of_mem_unit_sphere ℝ v
  have h3 := (h2.comp 0 h1).unique ((hasFDerivAt_id 0).congr_of_eventuallyEq (by
    filter_upwards [(hΦ.comp (contMDiff_chart_symm (-v))).continuous.continuousAt.eventually_ne
      hne] with y hy
    simp only [κ, Function.comp_apply, id] at hy ⊢
    rw [chart_symm_chart hy, h, chart_chart_symm]))
  exact Function.LeftInverse.injective (g := fderiv ℝ κ 0) fun w ↦ congr($h3 w)

end Sphere

/-! ### Orthonormal frames -/

section Frame

variable {P V : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup V]
  [InnerProductSpace ℝ V]

/-- If `b` is an orthonormal basis and `y p` are orthonormal families with the same index set that
depend smoothly on `p`, then the linear isometries that map `b` to `y p` depend smoothly on `p`. -/
private lemma exists_isometry_of_orthonormal {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V)
    {y : P → ι → V} (hy : ∀ p, Orthonormal ℝ (y p)) (hys : ∀ i, ContDiff ℝ ∞ fun p ↦ y p i) :
    ∃ A : P → V ≃ₗᵢ[ℝ] V, ContDiff ℝ ∞ (fun p ↦ ((A p).toContinuousLinearEquiv : V →L[ℝ] V)) ∧
      ∀ p i, A p (b i) = y p i := by
  have : FiniteDimensional ℝ V := b.toBasis.finiteDimensional_of_finite
  have hc : ∀ p, ∃ c : OrthonormalBasis ι ℝ V, ∀ i, c i = y p i := by
    intro p
    obtain ⟨c, hc⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq
      (Module.finrank_eq_card_basis b.toBasis) (v := y p) (s := univ)
      ((hy p).comp _ Subtype.val_injective)
    exact ⟨c, fun i ↦ hc i (mem_univ i)⟩
  choose c hc using hc
  refine ⟨fun p ↦ b.equiv (c p) (Equiv.refl ι), ?_, fun p i ↦ by simp [hc]⟩
  have h1 : (fun p ↦ ((b.equiv (c p) (Equiv.refl ι)).toContinuousLinearEquiv : V →L[ℝ] V)) =
      fun p ↦ ∑ i, (innerSL ℝ (b i)).smulRight (y p i) := by
    funext p
    ext z
    conv_lhs => rw [← b.sum_repr z]
    simp [b.repr_apply_apply, hc]
  rw [h1]
  exact ContDiff.sum fun i _ ↦ contDiff_const.smulRight (hys i)

/-- Smooth orthonormalization of linearly independent pairs `(a p, b p)` of vectors that are
orthogonal to unit vectors `n p`. Orthonormal pairs are not changed. -/
private lemma exists_orthonormalization {n a b : P → V} (hn : ContDiff ℝ ∞ n) (ha : ContDiff ℝ ∞ a)
    (hb : ContDiff ℝ ∞ b) (hn1 : ∀ p, ‖n p‖ = 1) (hna : ∀ p, ⟪n p, a p⟫_ℝ = 0)
    (hnb : ∀ p, ⟪n p, b p⟫_ℝ = 0) (hab : ∀ p (s t : ℝ), s • a p + t • b p = 0 → s = 0 ∧ t = 0) :
    ∃ y : P → Fin 3 → V, (∀ i, ContDiff ℝ ∞ fun p ↦ y p i) ∧ (∀ p, Orthonormal ℝ (y p)) ∧
      (∀ p, y p 0 = n p) ∧
      (∀ p, ∃ α β γ : ℝ, 0 < α ∧ 0 < γ ∧ a p = α • y p 1 ∧ b p = β • y p 1 + γ • y p 2) ∧
      ∀ p, ‖a p‖ = 1 → ‖b p‖ = 1 → ⟪a p, b p⟫_ℝ = 0 → y p 1 = a p ∧ y p 2 = b p := by
  have ha0 : ∀ p, a p ≠ 0 := fun p h ↦ one_ne_zero (hab p 1 0 (by simp [h])).1
  let u : P → V := fun p ↦ ‖a p‖⁻¹ • a p
  let c : P → V := fun p ↦ b p - ⟪u p, b p⟫_ℝ • u p
  have hc0 : ∀ p, c p ≠ 0 := by
    intro p h
    refine one_ne_zero (hab p (-(⟪u p, b p⟫_ℝ * ‖a p‖⁻¹)) 1 ?_).2
    rw [← h]
    simp only [c, u]
    module
  let w : P → V := fun p ↦ ‖c p‖⁻¹ • c p
  have hu1 : ∀ p, ‖u p‖ = 1 := fun p ↦ norm_smul_inv_norm (𝕜 := ℝ) (ha0 p)
  have hw1 : ∀ p, ‖w p‖ = 1 := fun p ↦ norm_smul_inv_norm (𝕜 := ℝ) (hc0 p)
  have hus : ContDiff ℝ ∞ u := ((ha.norm ℝ ha0).inv fun p ↦ norm_ne_zero_iff.mpr (ha0 p)).smul ha
  have hcs : ContDiff ℝ ∞ c := hb.sub ((hus.inner ℝ hb).smul hus)
  have hws : ContDiff ℝ ∞ w :=
    ((hcs.norm ℝ hc0).inv fun p ↦ norm_ne_zero_iff.mpr (hc0 p)).smul hcs
  have hnu : ∀ p, ⟪n p, u p⟫_ℝ = 0 := fun p ↦ by simp [u, inner_smul_right, hna]
  have huc : ∀ p, ⟪u p, c p⟫_ℝ = 0 := fun p ↦ by
    simp [c, inner_sub_right, inner_smul_right, hu1]
  refine ⟨fun p ↦ ![n p, u p, w p], fun i ↦ ?_, fun p ↦ ?_, fun p ↦ rfl, fun p ↦ ?_,
    fun p h1 h2 h3 ↦ ?_⟩
  · fin_cases i
    exacts [hn, hus, hws]
  · simp [orthonormal_vecCons_iff, Fin.forall_fin_two, hn1, hu1, hw1, hnu, w, inner_smul_right, huc,
      c, inner_sub_right, hnb]
  · refine ⟨‖a p‖, ⟪u p, b p⟫_ℝ, ‖c p‖, norm_pos_iff.mpr (ha0 p), norm_pos_iff.mpr (hc0 p), ?_, ?_⟩
    · simp [u, norm_ne_zero_iff.mpr (ha0 p)]
    · simp [w, norm_ne_zero_iff.mpr (hc0 p), c]
  · have h4 : u p = a p := by simp [u, h1]
    have h5 : c p = b p := by simp [c, h4, h3]
    simp [w, h4, h5, h2]

/-- Let `F` be a smooth family of diffeomorphisms of the two-sphere that are the identity for large
parameters, and let `v` be a point. There is a smooth family `A` of linear isometries that are the
identity for large parameters such that all maps `A⁻¹ ∘ F` fix `v` and, in the stereographic chart
at `-v`, the segments from the identity to their derivatives at `v` consist of injective maps. -/
private lemma exists_frame [Fact (Module.finrank ℝ V = 2 + 1)]
    {F F' : P × sphere (0 : V) 1 → sphere (0 : V) 1} (h : IsDiffeoFamily (𝓡 2) F F')
    (v : sphere (0 : V) 1) {R : ℝ} (hR : ∀ p x, R ≤ ‖p‖ → F (p, x) = x) :
    ∃ A : P → V ≃ₗᵢ[ℝ] V, ContDiff ℝ ∞ (fun p ↦ ((A p).toContinuousLinearEquiv : V →L[ℝ] V)) ∧
      (∀ p z, R ≤ ‖p‖ → A p z = z) ∧
      (∀ p, isometryFamily (fun p ↦ (A p).symm) (p, F (p, v)) = v) ∧
      ∀ p, ∀ s ∈ Icc (0 : ℝ) 1, ∀ w, (1 - s) • w + s • fderiv ℝ (fun y ↦ stereographic' 2 (-v)
        (isometryFamily (fun p ↦ (A p).symm) (p, F (p, (stereographic' 2 (-v)).symm y)))) 0 w = 0 →
          w = 0 := by
  have : FiniteDimensional ℝ V := .of_fact_finrank_eq_succ 2
  obtain ⟨J, hJv, hJ⟩ := exists_hasFDerivAt_chart_symm (n := 2) v
  -- the derivative of the family at `v`
  have hslice : ∀ p, ContMDiff (𝓡 2) (𝓡 2) ∞ fun x ↦ F (p, x) := fun p ↦
    h.smooth.comp (contMDiff_const.prodMk contMDiff_id)
  have hslice' : ∀ p, ContMDiff (𝓡 2) (𝓡 2) ∞ fun x ↦ F' (p, x) := fun p ↦
    h.smooth'.comp (contMDiff_const.prodMk contMDiff_id)
  let G : P × EuclideanSpace ℝ (Fin 2) → V := fun z ↦ F (z.1, (stereographic' 2 (-v)).symm z.2)
  have hG : ContDiff ℝ ∞ G := by
    rw [← contMDiff_iff_contDiff]
    exact contMDiff_coe_sphere.comp (h.smooth.comp (contDiff_fst.contMDiff.prodMk
      ((contMDiff_chart_symm (-v)).comp contDiff_snd.contMDiff)))
  let B : P → EuclideanSpace ℝ (Fin 2) →L[ℝ] V := fun p ↦ fderiv ℝ (fun y ↦ G (p, y)) 0
  have hB : ContDiff ℝ ∞ B :=
    ContDiff.fderiv (f := fun p y ↦ G (p, y)) (n := ∞) (m := ∞) hG contDiff_const (by simp)
  have hBinj : ∀ p, Function.Injective (B p) := fun p ↦
    injective_fderiv_chart_symm (hslice p) (hslice' p) (h.left_inv p) v
  have hG0 : ∀ p, G (p, 0) = F (p, v) := fun p ↦ by simp only [G, chart_symm_zero]
  have hGd : ∀ p, HasFDerivAt (fun y ↦ G (p, y)) (B p) 0 := fun p ↦
    ((hG.comp (by fun_prop : ContDiff ℝ ∞ fun y ↦ (p, y))).differentiable (by simp) 0).hasFDerivAt
  have hBn : ∀ p w, ⟪(F (p, v) : V), B p w⟫_ℝ = 0 := by
    intro p w
    have h1 := (hGd p).norm_sq.unique ((hasFDerivAt_const (1 : ℝ) _).congr_of_eventuallyEq
      (.of_forall fun y ↦ by simp [G]))
    have h2 := congr($h1 w)
    rw [hG0] at h2
    simpa using h2
  -- an orthonormal basis with first vector `v`, and its images
  let e : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun i ↦ EuclideanSpace.single i 1
  have he : ∀ w : EuclideanSpace ℝ (Fin 2), w = w 0 • e 0 + w 1 • e 1 := fun w ↦ by
    ext i
    fin_cases i <;> simp [e]
  have hx : Orthonormal ℝ ![(v : V), J (e 0), J (e 1)] := by
    simp [orthonormal_vecCons_iff, Fin.forall_fin_two, hJv, e, EuclideanSpace.inner_single_left]
  obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq
    (Fact.out : Module.finrank ℝ V = 2 + 1) (v := ![(v : V), J (e 0), J (e 1)]) (s := univ)
    (hx.comp _ Subtype.val_injective)
  obtain ⟨y, hys, hy, hy0, hyB, hy1⟩ := exists_orthonormalization (n := fun p ↦ (F (p, v) : V))
    (a := fun p ↦ B p (e 0)) (b := fun p ↦ B p (e 1))
    (by simpa only [Function.comp_def, hG0] using hG.comp (contDiff_prodMk_left 0))
    (hB.clm_apply contDiff_const) (hB.clm_apply contDiff_const) (fun p ↦ by simp)
    (fun p ↦ hBn p _) (fun p ↦ hBn p _) fun p s t hst ↦ by
      rw [← map_smul, ← map_smul, ← map_add] at hst
      have h1 := hBinj p (hst.trans (map_zero _).symm)
      exact ⟨by simpa [e] using congr($h1 0), by simpa [e] using congr($h1 1)⟩
  obtain ⟨A, hA, hAb⟩ := exists_isometry_of_orthonormal b hy hys
  have hAv : ∀ p, A p v = F (p, v) := fun p ↦ by
    rw [← hy0, ← hAb, hb 0 (mem_univ _)]
    rfl
  have hA0 : ∀ p, A p (J (e 0)) = y p 1 := fun p ↦ by
    rw [← hAb, hb 1 (mem_univ _)]
    rfl
  have hA1 : ∀ p, A p (J (e 1)) = y p 2 := fun p ↦ by
    rw [← hAb, hb 2 (mem_univ _)]
    rfl
  have hfix : ∀ p, isometryFamily (fun p ↦ (A p).symm) (p, F (p, v)) = v := fun p ↦
    Subtype.ext ((A p).symm_apply_eq.mpr (hAv p).symm)
  refine ⟨A, hA, fun p z hp ↦ ?_, hfix, fun p s hs w hw ↦ ?_⟩
  · -- for large parameters all maps are the identity
    have hBJ : B p = J.toContinuousLinearMap := (hGd p).unique
      (hJ.congr_of_eventuallyEq (.of_forall fun y ↦ by simp only [G, hR p _ hp]))
    obtain ⟨h1, h2⟩ := hy1 p (by simp [hBJ, e]) (by simp [hBJ, e])
      (by simp [hBJ, e, EuclideanSpace.inner_single_left])
    have h3 : ((A p).toLinearEquiv : V →ₗ[ℝ] V) = LinearMap.id := b.toBasis.ext fun i ↦ by
      have h4 : A p (b i) = b i := by
        rw [hAb, hb i (mem_univ i)]
        fin_cases i
        exacts [(hy0 p).trans (congrArg _ (hR p v hp)), h1.trans congr($hBJ _),
          h2.trans congr($hBJ _)]
      simpa using h4
    exact LinearMap.congr_fun h3 z
  · -- the derivative is upper triangular with positive diagonal entries
    have hΦ : ContMDiff (𝓡 2) (𝓡 2) ∞ fun x ↦
        isometryFamily (fun p ↦ (A p).symm) (p, F (p, x)) :=
      ((isDiffeoFamily_isometryFamily hA).inv.comp h).smooth.comp
        (contMDiff_const.prodMk contMDiff_id)
    set Q := fderiv ℝ (fun y ↦ stereographic' 2 (-v)
      (isometryFamily (fun p ↦ (A p).symm) (p, F (p, (stereographic' 2 (-v)).symm y)))) 0 with hQ
    have hAJ : ∀ w, A p (J (Q w)) = B p w := by
      intro w
      have h1 := fderiv_chart_symm_eq hΦ (hfix p) hJ
      have h2 := ((A p).symm.toContinuousLinearEquiv.hasFDerivAt.comp 0 (hGd p)).fderiv
      have h3 := congr($(h1.symm.trans h2) w)
      exact ((A p).symm_apply_eq.mp h3.symm).symm
    obtain ⟨α, β, γ, hα, hγ, h1, h2⟩ := hyB p
    have hinj : ∀ w w', A p (J w) = A p (J w') → w = w' := fun w w' h ↦
      J.injective ((A p).injective h)
    have h3 : Q (e 0) = α • e 0 := hinj _ _ (by rw [hAJ, h1, map_smul, map_smul, hA0])
    have h4 : Q (e 1) = β • e 0 + γ • e 1 := hinj _ _ (by
      rw [hAJ, h2, map_add, map_add, map_smul, map_smul, map_smul, map_smul, hA0, hA1])
    have hpos : ∀ κ > 0, 0 < (1 - s) + s * κ := fun κ hκ ↦ by
      rcases hs.1.eq_or_lt with h0 | h0
      · simp [← h0]
      · have := sub_nonneg.mpr hs.2
        positivity
    have hQw : Q w = (w 0 * α + w 1 * β) • e 0 + (w 1 * γ) • e 1 := by
      conv_lhs => rw [he w, map_add, map_smul, map_smul, h3, h4]
      module
    have h5 : w 1 = 0 := by
      have h6 : (1 - s) * w 1 + s * (w 1 * γ) = 0 := by simpa [hQw, e] using congr($hw 1)
      refine (mul_eq_zero.mp (?_ : w 1 * ((1 - s) + s * γ) = 0)).resolve_right (hpos γ hγ).ne'
      linear_combination h6
    have h7 : w 0 = 0 := by
      have h6 : (1 - s) * w 0 + s * (w 0 * α) = 0 := by simpa [hQw, e, h5] using congr($hw 0)
      refine (mul_eq_zero.mp (?_ : w 0 * ((1 - s) + s * α) = 0)).resolve_right (hpos α hα).ne'
      linear_combination h6
    rw [he w, h5, h7, zero_smul, zero_smul, add_zero]

end Frame

/-! ### Isotopies -/

variable {P V : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fact (Module.finrank ℝ V = 2 + 1)]
  {F F' : P × sphere (0 : V) 1 → sphere (0 : V) 1} {v : sphere (0 : V) 1} {R : ℝ}

/-- Let `F` be a smooth family of diffeomorphisms that fix `v` and are the identity for large
parameters. If, in the stereographic chart at `-v`, the segments from the identity to the
derivatives at `v` consist of injective maps, then `F` agrees near `v` with the end of an isotopy
from the identity whose maps are the identity for large parameters. -/
private lemma exists_isotopy_near_point (h : IsDiffeoFamily (𝓡 2) F F')
    (hR : ∀ p x, R ≤ ‖p‖ → F (p, x) = x) (hv : ∀ p, F (p, v) = v)
    (hinj : ∀ p, ∀ s ∈ Icc (0 : ℝ) 1, ∀ w, (1 - s) • w + s • fderiv ℝ (fun y ↦
      stereographic' 2 (-v) (F (p, (stereographic' 2 (-v)).symm y))) 0 w = 0 → w = 0) :
    ∃ H H' : (ℝ × P) × sphere (0 : V) 1 → sphere (0 : V) 1, IsDiffeoFamily (𝓡 2) H H' ∧
      (∀ p x, H ((0, p), x) = x) ∧ (∀ t p x, R ≤ ‖p‖ → H ((t, p), x) = x) ∧
      ∃ U ∈ 𝓝 v, ∀ p, ∀ x ∈ U, H ((1, p), x) = F (p, x) := by
  have hne : v ≠ -v := ne_neg_of_mem_unit_sphere ℝ v
  -- the family in the stereographic chart at `-v`
  have hG : ContMDiff 𝓘(ℝ, P × EuclideanSpace ℝ (Fin 2)) (𝓡 2) ∞
      fun z : P × EuclideanSpace ℝ (Fin 2) ↦ F (z.1, (stereographic' 2 (-v)).symm z.2) :=
    h.smooth.comp (contDiff_fst.contMDiff.prodMk
      ((contMDiff_chart_symm (-v)).comp contDiff_snd.contMDiff))
  obtain ⟨H, H', hH, hH', hHH', hH'H, hH1, hHR, hH0, δ, hδ, hHδ⟩ := exists_deformation_near_zero
    (q := fun z : P × EuclideanSpace ℝ (Fin 2) ↦
      stereographic' 2 (-v) (F (z.1, (stereographic' 2 (-v)).symm z.2)))
    (U := {z | F (z.1, (stereographic' 2 (-v)).symm z.2) ≠ -v}) (R := R)
    (isOpen_ne.preimage hG.continuous) (fun p ↦ by simpa [chart_symm_zero, hv] using hne)
    (fun z hz ↦ (contMDiffAt_iff_contDiffAt.mp
      ((contMDiffAt_chart hz).comp z hG.contMDiffAt)).contDiffWithinAt)
    (fun p ↦ by simp only [chart_symm_zero, hv, chart_center]) hinj
    (fun p y hp ↦ by simpa only [mem_ofPred_eq, hR p _ hp] using chart_symm_ne _ y)
    (fun p y hp ↦ by simp only [hR p _ hp, chart_chart_symm])
  refine ⟨lift (-v) H, lift (-v) H', isDiffeoFamily_lift hH hH' hHH' hH'H
    (isCompact_closedBall 0 1) (fun q y hy ↦ hH1 q y ?_), fun p x ↦ lift_eq_self (hH0 _ _),
    fun t p x hp ↦ lift_eq_self (hHR t p _ hp), {x | x ≠ -v ∧ ‖stereographic' 2 (-v) x‖ < δ}, ?_,
    fun p x hx ↦ ?_⟩
  · simpa using (not_le.mp (by simpa using hy)).le
  · exact (isOpen_ne.eventually_mem hne).and
      ((contMDiffAt_chart hne).continuousAt.norm.eventually_lt_const (by simpa [chart_center]))
  · obtain ⟨h1, h2⟩ := hHδ p _ hx.2.le
    rw [lift_of_ne H _ hx.1, h2, chart_symm_chart h1, chart_symm_chart hx.1]

/-- A smooth family of diffeomorphisms that all are the identity on one neighbourhood of `v` and are
the identity for large parameters is isotopic to the identity, through maps that are the identity
for large parameters. -/
private lemma exists_isotopy_of_eq_near_point (h : IsDiffeoFamily (𝓡 2) F F')
    (hR : ∀ p x, R ≤ ‖p‖ → F (p, x) = x) {U : Set (sphere (0 : V) 1)} (hU : U ∈ 𝓝 v)
    (hFU : ∀ p, ∀ x ∈ U, F (p, x) = x) :
    ∃ H H' : (ℝ × P) × sphere (0 : V) 1 → sphere (0 : V) 1, IsDiffeoFamily (𝓡 2) H H' ∧
      (∀ p x, H ((0, p), x) = x) ∧ (∀ p x, H ((1, p), x) = F (p, x)) ∧
      ∃ R', ∀ t p x, R' ≤ ‖p‖ → H ((t, p), x) = x := by
  have : FiniteDimensional ℝ V := .of_fact_finrank_eq_succ 2
  have hv : ∀ p, F (p, v) = v := fun p ↦ hFU p v (mem_of_mem_nhds hU)
  have hv' : ∀ p, F' (p, v) = v := fun p ↦ by
    have := h.left_inv p v
    rwa [hv] at this
  have hne : ∀ p x, x ≠ v → F (p, x) ≠ v := fun p x hx hFx ↦ hx (by
    rw [← h.left_inv p x, hFx, hv'])
  have hne' : ∀ p x, x ≠ v → F' (p, x) ≠ v := fun p x hx hFx ↦ hx (by
    rw [← h.right_inv p x, hFx, hv])
  -- the family in the stereographic chart at `v`
  have hs : ∀ {G : P × sphere (0 : V) 1 → sphere (0 : V) 1},
      ContMDiff (𝓘(ℝ, P).prod (𝓡 2)) (𝓡 2) ∞ G → (∀ p x, x ≠ v → G (p, x) ≠ v) →
      ContDiff ℝ ∞ fun z : P × EuclideanSpace ℝ (Fin 2) ↦
        stereographic' 2 v (G (z.1, (stereographic' 2 v).symm z.2)) := by
    intro G hG hGv
    rw [← contMDiff_iff_contDiff]
    exact fun z ↦ (contMDiffAt_chart (hGv z.1 _ (chart_symm_ne v z.2))).comp z
      (hG.comp (contDiff_fst.contMDiff.prodMk
        ((contMDiff_chart_symm v).comp contDiff_snd.contMDiff))).contMDiffAt
  have hK : IsCompact (stereographic' 2 v '' (interior U)ᶜ) :=
    isOpen_interior.isClosed_compl.isCompact.image_of_continuousOn fun x hx ↦
      (contMDiffAt_chart fun hxv ↦ hx (by
        rw [hxv]
        exact mem_interior_iff_mem_nhds.mpr hU)).continuousAt.continuousWithinAt
  have hsupp : ∀ z ∉ Metric.closedBall 0 R ×ˢ (stereographic' 2 v '' (interior U)ᶜ),
      stereographic' 2 v (F (z.1, (stereographic' 2 v).symm z.2)) = z.2 := by
    intro z hz
    rw [mem_prod, not_and_or, mem_closedBall_zero_iff, not_le] at hz
    rcases hz with hz | hz
    · rw [hR _ _ hz.le, chart_chart_symm]
    · have h1 : (stereographic' 2 v).symm z.2 ∈ interior U := by
        by_contra h1
        exact hz ⟨_, h1, chart_chart_symm v z.2⟩
      rw [hFU _ _ (interior_subset h1), chart_chart_symm]
  obtain ⟨H, H', hH, hH', hHH', hH'H, hH0, hH1, C, hC, hHC⟩ :=
    exists_family_isotopy_of_finrank_eq_two (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2))
      (hs h.smooth hne) (hs h.smooth' hne')
      (fun p y ↦ by rw [chart_symm_chart (hne' p _ (chart_symm_ne v y)), h.right_inv,
        chart_chart_symm])
      (fun p y ↦ by rw [chart_symm_chart (hne p _ (chart_symm_ne v y)), h.left_inv,
        chart_chart_symm])
      ⟨_, (isCompact_closedBall 0 R).prod hK, hsupp⟩
  obtain ⟨R', hR'⟩ := (hC.image continuous_fst).isBounded.exists_norm_le
  refine ⟨lift v fun z ↦ H (z.1.1, z.1.2, z.2), lift v fun z ↦ H' (z.1.1, z.1.2, z.2),
    isDiffeoFamily_lift (hH.comp (by fun_prop)) (hH'.comp (by fun_prop)) (fun q ↦ hHH' q.1 q.2)
      (fun q ↦ hH'H q.1 q.2) (hC.image continuous_snd)
      fun q y hy ↦ hHC q.1 (q.2, y) fun h ↦ hy ⟨_, h, rfl⟩,
    fun p x ↦ lift_eq_self (hH0 _ _), fun p x ↦ ?_, R' + 1, fun t p x hp ↦ lift_eq_self
      (hHC t (p, _) fun h ↦ ?_)⟩
  · by_cases hx : x = v
    · rw [hx, lift_self, hv]
    · rw [lift_of_ne _ _ hx, hH1, chart_symm_chart hx, chart_symm_chart (hne p x hx)]
  · linarith [hR' p ⟨_, h, rfl⟩]

/-- A smooth family of diffeomorphisms of the unit sphere of a three-dimensional space `V`, with
smooth inverses, that are the identity for large parameters is isotopic to a smooth family of linear
isometries of `V`, through maps that are the identity for large parameters. -/
theorem exists_sphere_family_isotopy (hF : ContMDiff (𝓘(ℝ, P).prod (𝓡 2)) (𝓡 2) ∞ F)
    (hF' : ContMDiff (𝓘(ℝ, P).prod (𝓡 2)) (𝓡 2) ∞ F') (hr : ∀ p x, F (p, F' (p, x)) = x)
    (hl : ∀ p x, F' (p, F (p, x)) = x) (hR : ∀ p x, R ≤ ‖p‖ → F (p, x) = x) :
    ∃ (A : P → V ≃ₗᵢ[ℝ] V) (H H' : (ℝ × P) × sphere (0 : V) 1 → sphere (0 : V) 1),
      ContDiff ℝ ∞ (fun p ↦ ((A p).toContinuousLinearEquiv : V →L[ℝ] V)) ∧
      ContMDiff (𝓘(ℝ, ℝ × P).prod (𝓡 2)) (𝓡 2) ∞ H ∧
      ContMDiff (𝓘(ℝ, ℝ × P).prod (𝓡 2)) (𝓡 2) ∞ H' ∧
      (∀ q x, H (q, H' (q, x)) = x) ∧ (∀ q x, H' (q, H (q, x)) = x) ∧
      (∀ p x, (H ((0, p), x) : V) = A p x) ∧ (∀ p x, H ((1, p), x) = F (p, x)) ∧
      ∃ R', ∀ t p x, R' ≤ ‖p‖ → H ((t, p), x) = x := by
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := ℝ) (by
    rw [(Fact.out : Module.finrank ℝ V = 2 + 1)]
    exact three_pos)
  obtain ⟨v, hv⟩ : (sphere (0 : V) 1).Nonempty := NormedSpace.sphere_nonempty.mpr zero_le_one
  have h : IsDiffeoFamily (𝓡 2) F F' := ⟨hF, hF', hr, hl⟩
  -- after composition with isometries, the maps fix `v` and satisfy the condition on derivatives
  obtain ⟨A, hA, hAR, hAv, hinj⟩ := exists_frame h ⟨v, hv⟩ hR
  have hAf := isDiffeoFamily_isometryFamily (n := 2) hA
  have h1 := hAf.inv.comp h
  have hAR' : ∀ p x, R ≤ ‖p‖ → isometryFamily (fun p ↦ (A p).symm) (p, x) = x := fun p x hp ↦
    Subtype.ext ((A p).symm_apply_eq.mpr (hAR p x hp).symm)
  have h1R : ∀ p x, R ≤ ‖p‖ → isometryFamily (fun p ↦ (A p).symm) (p, F (p, x)) = x :=
    fun p x hp ↦ by rw [hR p x hp, hAR' p x hp]
  obtain ⟨K, K', hK, hK0, hKR, U, hU, hKU⟩ := exists_isotopy_near_point h1 h1R hAv hinj
  -- after composition with the inverse of the end of this isotopy, they are the identity near `v`
  have h2 := (hK.reparam (φ := fun p : P ↦ ((1 : ℝ), p)) (by fun_prop)).inv.comp h1
  have hKR' : ∀ t p x, R ≤ ‖p‖ → K' ((t, p), x) = x := fun t p x hp ↦ by
    have := hK.left_inv (t, p) x
    rwa [hKR t p x hp] at this
  obtain ⟨L, L', hL, hL0, hL1, R', hLR⟩ := exists_isotopy_of_eq_near_point (R := R) h2
    (fun p x hp ↦ by simp only [h1R p x hp, hKR' 1 p x hp]) hU
    (fun p x hx ↦ by simp only [← hKU p x hx, hK.left_inv])
  have h3 := (hAf.reparam (φ := Prod.snd) contDiff_snd).comp (hK.comp hL)
  refine ⟨A, _, _, hA, h3.smooth, h3.smooth', h3.right_inv, h3.left_inv, fun p x ↦ ?_,
    fun p x ↦ ?_, max R R', fun t p x hp ↦ ?_⟩
  · simp only [hL0, hK0]
    rfl
  · simp only [hL1, hK.right_inv]
    exact hAf.right_inv p _
  · simp only [hLR t p x ((le_max_right _ _).trans hp), hKR t p x ((le_max_left _ _).trans hp)]
    exact Subtype.ext (hAR p x ((le_max_left _ _).trans hp))

end Diffeomorph.Internal
