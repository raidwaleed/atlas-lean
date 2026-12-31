/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Annulus.Internal.Cellular
public import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
import MathlibExt.Topology.Compactification.OnePoint.PartialProperMap
import MathlibExt.Geometry.Euclidean.Inversion.Mobius
/-!
# The generalized Schoenflies theorem for bicollared spheres

A bicollared `(n-1)`-sphere in the one-point compactification of an `n`-dimensional real inner
product space bounds a closed ball on each side. A bicollared sphere in the space itself is the
image of the unit sphere under a homeomorphism of the space.
The theorem is due to M. Brown, *A proof of the generalized Schoenflies theorem*, Bull. Amer. Math.
Soc. 66 (1960), and is formalized here.
-/

@[expose] public section

open Metric Set Filter Topology OnePoint MathlibExt.Geometry.Mobius

namespace MathlibExt.Topology.Annulus.Internal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

section Inversion

variable [FiniteDimensional ℝ E]

/-- The inversion in the unit sphere, as a homeomorphism of the one-point compactification. -/
private noncomputable def onePointInv : OnePoint E ≃ₜ OnePoint E where
  toEquiv := (extendedInversion_involutive (0 : E) one_pos).toPerm
  continuous_toFun := extendedInversion_continuous 0 one_pos
  continuous_invFun := extendedInversion_continuous 0 one_pos

private theorem onePointInv_infty : onePointInv (∞ : OnePoint E) = ((0 : E) : OnePoint E) := rfl

private theorem onePointInv_zero : onePointInv ((0 : E) : OnePoint E) = ∞ :=
  extendedInversion_center 0 1

private theorem onePointInv_coe {x : E} (hx : x ≠ 0) :
    onePointInv (x : OnePoint E) = ((EuclideanGeometry.inversion 0 1 x : E) : OnePoint E) :=
  extendedInversion_coe_of_ne 1 hx

private theorem onePointInv_onePointInv (x : OnePoint E) : onePointInv (onePointInv x) = x :=
  extendedInversion_involutive 0 one_pos x

private theorem onePointInv_of_norm_eq_one {x : E} (hx : ‖x‖ = 1) :
    onePointInv (x : OnePoint E) = x := by
  rw [onePointInv_coe (norm_ne_zero_iff.1 (hx.trans_ne one_ne_zero)),
    EuclideanGeometry.inversion_of_mem_sphere (mem_sphere_zero_iff_norm.2 hx)]

end Inversion

private theorem norm_inversion (x : E) : ‖EuclideanGeometry.inversion 0 1 x‖ = ‖x‖⁻¹ := by
  simpa using EuclideanGeometry.dist_inversion_center (0 : E) x 1

-- For every point `z` of the one-point compactification there is a homeomorphism sending `z` to
-- `∞`.
private theorem exists_homeomorph_apply_eq_infty [FiniteDimensional ℝ E] (z : OnePoint E) :
    ∃ S : OnePoint E ≃ₜ OnePoint E, S z = ∞ := by
  induction z using OnePoint.rec with
  | infty => exact ⟨Homeomorph.refl _, rfl⟩
  | coe z =>
    refine ⟨(Homeomorph.onePointCongr (Homeomorph.addRight (-z))).trans onePointInv, ?_⟩
    change onePointInv (((z + -z : E) : OnePoint E)) = ∞
    rw [add_neg_cancel, onePointInv_zero]

-- A bicollar of a sphere in the one-point compactification of `E`, with its two sides: an open
-- embedding `e` of the punctured space, whose value on the unit sphere is the bicollared sphere,
-- and disjoint open sets `V` and `W` that cover the complement of the sphere and contain the images
-- of the punctured open ball and of the exterior of the closed ball.
@[nolint docBlame]
structure Bicollar (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  /-- The open embedding of the punctured space. -/
  e : {x : E // x ≠ 0} → OnePoint E
  /-- The inner side. -/
  V : Set (OnePoint E)
  /-- The outer side. -/
  W : Set (OnePoint E)
  isOpenEmbedding : IsOpenEmbedding e
  isOpen_V : IsOpen V
  isOpen_W : IsOpen W
  disjoint : Disjoint V W
  union_eq : V ∪ W = (e '' {x | ‖(x : E)‖ = 1})ᶜ
  mem_V : ∀ x : {x : E // x ≠ 0}, ‖(x : E)‖ < 1 → e x ∈ V
  mem_W : ∀ x : {x : E // x ≠ 0}, 1 < ‖(x : E)‖ → e x ∈ W

namespace Bicollar

variable (B : Bicollar E)

private theorem norm_lt_of_mem_V {x : {x : E // x ≠ 0}} (hx : B.e x ∈ B.V) : ‖(x : E)‖ < 1 := by
  by_contra! h
  rcases h.eq_or_lt with h | h
  · have h1 : B.e x ∈ B.V ∪ B.W := Or.inl hx
    rw [B.union_eq] at h1
    exact h1 ⟨x, h.symm, rfl⟩
  · exact disjoint_left.1 B.disjoint hx (B.mem_W x h)

private theorem lt_norm_of_mem_W {x : {x : E // x ≠ 0}} (hx : B.e x ∈ B.W) : 1 < ‖(x : E)‖ := by
  by_contra! h
  rcases h.eq_or_lt with h | h
  · have h1 : B.e x ∈ B.V ∪ B.W := Or.inr hx
    rw [B.union_eq] at h1
    exact h1 ⟨x, h, rfl⟩
  · exact disjoint_left.1 B.disjoint (B.mem_V x h) hx

private theorem mem_or_mem_or_mem (u : OnePoint E) :
    u ∈ B.V ∨ u ∈ B.W ∨ ∃ x : {x : E // x ≠ 0}, ‖(x : E)‖ = 1 ∧ B.e x = u := by
  by_cases h : u ∈ B.e '' {x | ‖(x : E)‖ = 1}
  · obtain ⟨x, hx, rfl⟩ := h
    exact Or.inr (Or.inr ⟨x, hx, rfl⟩)
  · have h1 : u ∈ B.V ∪ B.W := by rw [B.union_eq]; exact h
    rcases h1 with h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)

/-- The inversion in the unit sphere, as a homeomorphism of the punctured space. -/
private noncomputable def inversion : {x : E // x ≠ 0} ≃ₜ {x : E // x ≠ 0} where
  toFun x := ⟨EuclideanGeometry.inversion 0 1 (x : E),
    (EuclideanGeometry.inversion_eq_center one_ne_zero).not.2 x.2⟩
  invFun x := ⟨EuclideanGeometry.inversion 0 1 (x : E),
    (EuclideanGeometry.inversion_eq_center one_ne_zero).not.2 x.2⟩
  left_inv x := Subtype.ext (EuclideanGeometry.inversion_inversion 0 one_ne_zero (x : E))
  right_inv x := Subtype.ext (EuclideanGeometry.inversion_inversion 0 one_ne_zero (x : E))
  continuous_toFun := (continuous_const.inversion continuous_const continuous_subtype_val
    fun x => x.2).subtype_mk _
  continuous_invFun := (continuous_const.inversion continuous_const continuous_subtype_val
    fun x => x.2).subtype_mk _

private theorem inversion_of_norm_eq_one {x : {x : E // x ≠ 0}} (hx : ‖(x : E)‖ = 1) :
    inversion x = x :=
  Subtype.ext (EuclideanGeometry.inversion_of_mem_sphere (mem_sphere_zero_iff_norm.2 hx))

/-- The bicollar with the two sides exchanged, obtained by composing with the inversion. -/
private noncomputable def swap : Bicollar E where
  e := B.e ∘ inversion
  V := B.W
  W := B.V
  isOpenEmbedding := B.isOpenEmbedding.comp inversion.isOpenEmbedding
  isOpen_V := B.isOpen_W
  isOpen_W := B.isOpen_V
  disjoint := B.disjoint.symm
  union_eq := by
    rw [union_comm, B.union_eq]
    congr 1
    ext u
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, by rw [Function.comp_apply, inversion_of_norm_eq_one hx]⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, by rw [Function.comp_apply, inversion_of_norm_eq_one hx]⟩
  mem_V x hx := B.mem_W _ (((one_lt_inv₀ (norm_pos_iff.2 x.2)).2 hx).trans_eq
    (norm_inversion (x : E)).symm)
  mem_W x hx := B.mem_V _ ((norm_inversion (x : E)).trans_lt (inv_lt_one_of_one_lt₀ hx))

private theorem swap_e (x : {x : E // x ≠ 0}) : B.swap.e x = B.e (inversion x) := rfl

private theorem swap_e_of_norm_eq_one {x : {x : E // x ≠ 0}} (hx : ‖(x : E)‖ = 1) :
    B.swap.e x = B.e x := by
  rw [swap_e, inversion_of_norm_eq_one hx]

private theorem inversion_inversion (x : {x : E // x ≠ 0}) : inversion (inversion x) = x :=
  inversion.left_inv x

private theorem range_swap_e : range B.swap.e = range B.e :=
  inversion.surjective.range_comp B.e

open Classical in
-- The map of the one-point compactification to itself that inverts the bicollar, collapses the rest
-- of the inner side to `0` and the rest of the outer side to `∞`.
@[nolint docBlame]
noncomputable def collapseFun (u : OnePoint E) : OnePoint E :=
  if h : u ∈ range B.e then ((h.choose : E) : OnePoint E)
  else if u ∈ B.V then ((0 : E) : OnePoint E) else ∞

-- The collapse map inverts the bicollar.
@[simp] theorem collapseFun_e (x : {x : E // x ≠ 0}) :
    B.collapseFun (B.e x) = ((x : E) : OnePoint E) := by
  have h : B.e x ∈ range B.e := mem_range_self x
  rw [collapseFun, dite_eq_left h, B.isOpenEmbedding.injective h.choose_spec]

private theorem collapseFun_of_mem_V {u : OnePoint E} (hu : u ∉ range B.e) (hV : u ∈ B.V) :
    B.collapseFun u = ((0 : E) : OnePoint E) := by
  rw [collapseFun, dite_eq_right hu, ite_eq_left hV]

private theorem collapseFun_of_mem_W {u : OnePoint E} (hu : u ∉ range B.e) (hW : u ∈ B.W) :
    B.collapseFun u = ∞ := by
  rw [collapseFun, dite_eq_right hu, ite_eq_right fun hV => disjoint_left.1 B.disjoint hV hW]

private theorem mem_V_or_mem_W_of_notMem_range {u : OnePoint E} (hu : u ∉ range B.e) :
    u ∈ B.V ∨ u ∈ B.W := by
  rcases B.mem_or_mem_or_mem u with h | h | ⟨x, -, rfl⟩
  · exact Or.inl h
  · exact Or.inr h
  · exact absurd (mem_range_self x) hu

private theorem collapseFun_eq_zero_iff {u : OnePoint E} :
    B.collapseFun u = ((0 : E) : OnePoint E) ↔ u ∈ B.V \ range B.e := by
  by_cases hu : u ∈ range B.e
  · obtain ⟨x, rfl⟩ := hu
    rw [collapseFun_e, OnePoint.coe_eq_coe]
    exact ⟨fun h => absurd h x.2, fun h => absurd (mem_range_self x) h.2⟩
  · rcases B.mem_V_or_mem_W_of_notMem_range hu with h | h
    · exact ⟨fun _ => ⟨h, hu⟩, fun _ => B.collapseFun_of_mem_V hu h⟩
    · rw [B.collapseFun_of_mem_W hu h]
      exact ⟨fun h1 => absurd h1 (infty_ne_coe _), fun h1 => absurd h
        (disjoint_left.1 B.disjoint h1.1)⟩

private theorem swap_collapseFun [FiniteDimensional ℝ E] (u : OnePoint E) :
    B.swap.collapseFun u = onePointInv (B.collapseFun u) := by
  by_cases hu : u ∈ range B.e
  · obtain ⟨x, rfl⟩ := hu
    have h1 : B.e x = B.swap.e (inversion x) := by rw [swap_e, inversion_inversion]
    rw [collapseFun_e, onePointInv_coe x.2, h1, collapseFun_e]
    rfl
  · have hu' : u ∉ range B.swap.e := by rwa [range_swap_e]
    rcases B.mem_V_or_mem_W_of_notMem_range hu with h | h
    · rw [B.collapseFun_of_mem_V hu h, B.swap.collapseFun_of_mem_W hu' h, onePointInv_zero]
    · rw [B.collapseFun_of_mem_W hu h, B.swap.collapseFun_of_mem_V hu' h, onePointInv_infty]

private theorem collapseFun_eq_infty_iff [FiniteDimensional ℝ E] {u : OnePoint E} :
    B.collapseFun u = ∞ ↔ u ∈ B.W \ range B.e := by
  have h1 := B.swap.collapseFun_eq_zero_iff (u := u)
  rw [swap_collapseFun, range_swap_e] at h1
  rw [← onePointInv_onePointInv (B.collapseFun u)]
  constructor
  · intro h
    refine h1.1 ?_
    rw [← onePointInv_onePointInv (onePointInv (B.collapseFun u)), h, onePointInv_infty]
  · intro h
    rw [h1.2 h, onePointInv_zero]

private theorem collapseFun_injective_off {u v : OnePoint E} (h : B.collapseFun u = B.collapseFun v)
    :
    u = v ∨ B.collapseFun u = ((0 : E) : OnePoint E) ∨ B.collapseFun u = ∞ := by
  by_cases hu : u ∈ range B.e
  · by_cases hv : v ∈ range B.e
    · obtain ⟨x, rfl⟩ := hu
      obtain ⟨y, rfl⟩ := hv
      rw [collapseFun_e, collapseFun_e, OnePoint.coe_eq_coe, Subtype.coe_inj] at h
      exact Or.inl (by rw [h])
    · rw [h]
      rcases B.mem_V_or_mem_W_of_notMem_range hv with hv' | hv'
      · exact Or.inr (Or.inl (B.collapseFun_of_mem_V hv hv'))
      · exact Or.inr (Or.inr (B.collapseFun_of_mem_W hv hv'))
  · rcases B.mem_V_or_mem_W_of_notMem_range hu with hu' | hu'
    · exact Or.inr (Or.inl (B.collapseFun_of_mem_V hu hu'))
    · exact Or.inr (Or.inr (B.collapseFun_of_mem_W hu hu'))

private theorem continuousAt_collapseFun_e (x : {x : E // x ≠ 0}) :
    ContinuousAt B.collapseFun (B.e x) := by
  rw [← B.isOpenEmbedding.continuousAt_iff]
  have h : B.collapseFun ∘ B.e = fun x : {x : E // x ≠ 0} => ((x : E) : OnePoint E) :=
    funext fun x => B.collapseFun_e x
  rw [h]
  exact (OnePoint.continuous_coe.comp continuous_subtype_val).continuousAt

private theorem isCompact_image_annulus [ProperSpace E] {ε : ℝ} (hε : 0 < ε) :
    IsCompact (B.e '' {x | ε ≤ ‖(x : E)‖ ∧ ‖(x : E)‖ ≤ 1}) := by
  refine IsCompact.image ?_ B.isOpenEmbedding.continuous
  rw [Subtype.isCompact_iff]
  have h : ((↑) '' {x : {x : E // x ≠ 0} | ε ≤ ‖(x : E)‖ ∧ ‖(x : E)‖ ≤ 1} : Set E) =
      closedBall 0 1 \ ball 0 ε := by
    ext y
    constructor
    · rintro ⟨x, ⟨h1, h2⟩, rfl⟩
      exact ⟨by simpa using h2, by simpa using h1⟩
    · rintro ⟨h1, h2⟩
      have h3 : ε ≤ ‖y‖ := by simpa using h2
      have h4 : y ≠ 0 := norm_pos_iff.1 (hε.trans_le h3)
      exact ⟨⟨y, h4⟩, ⟨h3, by simpa using h1⟩, rfl⟩
  rw [h]
  exact (isCompact_closedBall 0 1).diff isOpen_ball

private theorem continuousAt_collapseFun_of_mem_V [ProperSpace E] {u : OnePoint E} (hu : u ∈ B.V) :
    ContinuousAt B.collapseFun u := by
  by_cases hr : u ∈ range B.e
  · obtain ⟨x, rfl⟩ := hr
    exact B.continuousAt_collapseFun_e x
  · rw [ContinuousAt, B.collapseFun_of_mem_V hr hu, nhds_coe_eq]
    intro N hN
    obtain ⟨ε, hε0, hε⟩ := Metric.mem_nhds_iff.1 (mem_map.1 hN)
    have hK := B.isCompact_image_annulus (lt_min hε0 one_pos)
    have h1 : B.V ∩ (B.e '' {x | min ε 1 ≤ ‖(x : E)‖ ∧ ‖(x : E)‖ ≤ 1})ᶜ ∈ 𝓝 u := by
      refine (B.isOpen_V.inter hK.isClosed.isOpen_compl).mem_nhds ⟨hu, ?_⟩
      rintro ⟨x, -, rfl⟩
      exact hr (mem_range_self x)
    refine Filter.mem_map.2 (mem_of_superset h1 ?_)
    rintro v ⟨hv, hv'⟩
    rw [mem_preimage]
    by_cases hvr : v ∈ range B.e
    · obtain ⟨x, rfl⟩ := hvr
      rw [collapseFun_e]
      refine hε ?_
      rw [mem_ball_zero_iff]
      by_contra! h
      exact hv' ⟨x, ⟨(min_le_left _ _).trans h, (B.norm_lt_of_mem_V hv).le⟩, rfl⟩
    · rw [B.collapseFun_of_mem_V hvr hv]
      exact hε (mem_ball_self hε0)

private theorem continuous_collapseFun [FiniteDimensional ℝ E] : Continuous B.collapseFun := by
  have : ProperSpace E := FiniteDimensional.proper_real E
  rw [continuous_iff_continuousAt]
  intro u
  rcases B.mem_or_mem_or_mem u with h | h | ⟨x, -, rfl⟩
  · exact B.continuousAt_collapseFun_of_mem_V h
  · have h1 := B.swap.continuousAt_collapseFun_of_mem_V h
    have h2 : B.collapseFun = onePointInv ∘ B.swap.collapseFun := by
      funext v
      rw [Function.comp_apply, swap_collapseFun, onePointInv_onePointInv]
    rw [h2]
    exact onePointInv.continuous.continuousAt.comp h1
  · exact B.continuousAt_collapseFun_e x

private theorem nonempty_V_sdiff_range [Nontrivial E] :
    (B.V \ range B.e).Nonempty := by
  by_contra h
  have h1 : B.V ⊆ range B.e := by rwa [not_nonempty_iff_eq_empty, sdiff_eq_empty] at h
  have h2 : IsCompact (B.Wᶜ) := B.isOpen_W.isClosed_compl.isCompact
  have h3 : B.Wᶜ ⊆ range B.e := by
    intro u hu
    rcases B.mem_or_mem_or_mem u with h | h | ⟨x, -, rfl⟩
    · exact h1 h
    · exact absurd h hu
    · exact mem_range_self x
  have h4 := (B.isOpenEmbedding.isInducing.isCompact_preimage' h2 h3).image continuous_subtype_val
  have h5 : (0 : E) ∈ closure ((↑) '' (B.e ⁻¹' B.Wᶜ) : Set E) := by
    rw [mem_closure_iff_nhds]
    intro N hN
    have h6 : N ∩ ball (0 : E) 1 ∩ {0}ᶜ ∈ 𝓝[≠] (0 : E) :=
      inter_mem (mem_nhdsWithin_of_mem_nhds (inter_mem hN (ball_mem_nhds _ one_pos)))
        self_mem_nhdsWithin
    have : (𝓝[≠] (0 : E)).NeBot := Module.punctured_nhds_neBot ℝ E 0
    obtain ⟨x, ⟨hx1, hx2⟩, hx3⟩ := Filter.nonempty_of_mem h6
    refine ⟨x, hx1, ⟨x, hx3⟩, ?_, rfl⟩
    exact fun hW => absurd (B.lt_norm_of_mem_W hW) (not_lt.2 (mem_ball_zero_iff.1 hx2).le)
  rw [h4.isClosed.closure_eq] at h5
  obtain ⟨x, -, hx⟩ := h5
  exact x.2 hx

private theorem surjective_collapseFun [FiniteDimensional ℝ E] [Nontrivial E] :
    Function.Surjective B.collapseFun := by
  intro y
  induction y using OnePoint.rec with
  | infty =>
    obtain ⟨u, hu⟩ := B.swap.nonempty_V_sdiff_range
    rw [range_swap_e] at hu
    exact ⟨u, B.collapseFun_eq_infty_iff.2 hu⟩
  | coe y =>
    by_cases hy : y = 0
    · obtain ⟨u, hu⟩ := B.nonempty_V_sdiff_range
      exact ⟨u, by rw [hy]; exact B.collapseFun_eq_zero_iff.2 hu⟩
    · exact ⟨B.e ⟨y, hy⟩, B.collapseFun_e _⟩

end Bicollar

omit [InnerProductSpace ℝ E] in
-- A continuous self-map of the one-point compactification of a proper normed space with `∞` as
-- its only preimage of `∞` restricts to a closed continuous self-map of the space.
private theorem exists_restrict_of_preimage_infty [ProperSpace E] {F : OnePoint E → OnePoint E}
    (hF : Continuous F) (hinf : ∀ u, F u = ∞ ↔ u = ∞) :
    ∃ F' : E → E, Continuous F' ∧ IsClosedMap F' ∧ ∀ x : E, ((F' x : E) : OnePoint E) = F x := by
  let f : PointedOnePointMap E E := ⟨⟨F, hF⟩, (hinf ∞).2 rfl⟩
  have hd : f.domain = univ := eq_univ_of_forall fun x h => coe_ne_infty x ((hinf _).1 h)
  let e : E ≃ₜ f.domain := (Homeomorph.Set.univ E).symm.trans (Homeomorph.setCongr hd.symm)
  have hp : IsProperMap (f.partialMap ∘ e) := f.partialMap_isProperMap.comp e.isProperMap
  exact ⟨f.partialMap ∘ e, hp.continuous, hp.isClosedMap, fun x => f.partialMap_coe (e x)⟩

-- Generalized Schoenflies theorem, one side. The inner side of a bicollared sphere in the
-- one-point compactification, together with the sphere, is the image of the closed unit ball
-- under an embedding that extends the parametrization of the sphere.
private theorem Bicollar.exists_embedding_closedBall [FiniteDimensional ℝ E] [Nontrivial E]
    (B : Bicollar E) :
    ∃ Φ : E → OnePoint E, ContinuousOn Φ (closedBall 0 1) ∧ InjOn Φ (closedBall 0 1) ∧
      Φ '' closedBall 0 1 = B.Wᶜ ∧ ∀ x : {x : E // x ≠ 0}, ‖(x : E)‖ = 1 → Φ x = B.e x := by
  have : ProperSpace E := FiniteDimensional.proper_real E
  set c := B.collapseFun with hc
  -- move a point of the outer part of the collar to infinity, in the source and in the target
  obtain ⟨x₁, hx₁⟩ := exists_norm_eq E (zero_le_two : (0 : ℝ) ≤ 2)
  have hx₁0 : x₁ ≠ 0 := by
    rintro rfl
    simp at hx₁
  set z := B.e ⟨x₁, hx₁0⟩
  have hzW : z ∈ B.W := B.mem_W _ (by rw [hx₁]; norm_num)
  have hcz : c z = (x₁ : OnePoint E) := B.collapseFun_e _
  obtain ⟨S₁, hS₁⟩ := exists_homeomorph_apply_eq_infty z
  obtain ⟨S₂, hS₂⟩ := exists_homeomorph_apply_eq_infty (x₁ : OnePoint E)
  have hS₁' : S₁.symm ∞ = z := by rw [← hS₁, Homeomorph.symm_apply_apply]
  have hinf : ∀ u, (S₂ ∘ c ∘ S₁.symm) u = ∞ ↔ u = ∞ := by
    intro u
    constructor
    · intro h
      have h1 : c (S₁.symm u) = c z := by
        rw [hcz]
        exact S₂.injective (h.trans hS₂.symm)
      rcases B.collapseFun_injective_off h1 with h2 | h2 | h2
      · rw [← S₁.apply_symm_apply u, h2, hS₁]
      · rw [← hc, h1, hcz, OnePoint.coe_eq_coe] at h2
        exact absurd h2 hx₁0
      · rw [← hc, h1, hcz] at h2
        exact absurd h2 (coe_ne_infty _)
    · rintro rfl
      rw [Function.comp_apply, Function.comp_apply, hS₁', hcz, hS₂]
  obtain ⟨F, hFc, hFcl, hF⟩ := exists_restrict_of_preimage_infty
    (S₂.continuous.comp (B.continuous_collapseFun.comp S₁.symm.continuous)) hinf
  have hF' : ∀ x : E, ((F x : E) : OnePoint E) = S₂ (c (S₁.symm x)) := hF
  have hFs : Function.Surjective F := by
    intro y
    obtain ⟨u, hu⟩ := (S₂.surjective.comp (B.surjective_collapseFun.comp S₁.symm.surjective)) y
    obtain ⟨x, rfl⟩ := ne_infty_iff_exists.1 fun h => coe_ne_infty y (hu.symm.trans ((hinf u).2 h))
    exact ⟨x, OnePoint.coe_injective ((hF x).trans hu)⟩
  -- the two exceptional values
  obtain ⟨α, hα⟩ : ∃ α : E, (α : OnePoint E) = S₂ ((0 : E) : OnePoint E) :=
    ne_infty_iff_exists.1 fun h => hx₁0
      (OnePoint.coe_injective (S₂.injective (h.trans hS₂.symm))).symm
  obtain ⟨β, hβ⟩ : ∃ β : E, (β : OnePoint E) = S₂ ∞ :=
    ne_infty_iff_exists.1 fun h => infty_ne_coe x₁ (S₂.injective (h.trans hS₂.symm))
  have hαβ : α ≠ β := by
    rintro rfl
    exact coe_ne_infty (0 : E) (S₂.injective (hα.symm.trans hβ))
  have hFα : ∀ x, F x = α ↔ c (S₁.symm x) = ((0 : E) : OnePoint E) := fun x => by
    rw [← OnePoint.coe_eq_coe, hF', hα, S₂.injective.eq_iff]
  have hFβ : ∀ x, F x = β ↔ c (S₁.symm x) = ∞ := fun x => by
    rw [← OnePoint.coe_eq_coe, hF', hβ, S₂.injective.eq_iff]
  have hFinj : ∀ x y, F x = F y → x = y ∨ F x = α ∨ F x = β := by
    intro x y hxy
    have h1 : c (S₁.symm x) = c (S₁.symm y) := S₂.injective (by rw [← hF', ← hF', hxy])
    rcases B.collapseFun_injective_off h1 with h2 | h2 | h2
    · exact Or.inl (OnePoint.coe_injective (S₁.symm.injective h2))
    · exact Or.inr (Or.inl ((hFα x).2 h2))
    · exact Or.inr (Or.inr ((hFβ x).2 h2))
  -- compactness of closed sets that avoid infinity
  have hcomp : ∀ K : Set (OnePoint E), IsClosed K → z ∉ K →
      IsCompact ((↑) ⁻¹' (S₁.symm ⁻¹' K) : Set E) := by
    intro K hK hzK
    refine ((isClosed_iff_of_notMem ?_).1 (hK.preimage S₁.symm.continuous)).2
    rwa [mem_preimage, hS₁']
  have hA : IsCompact (F ⁻¹' {α}) := by
    have h1 := hcomp (c ⁻¹' {((0 : E) : OnePoint E)})
      (isClosed_singleton.preimage B.continuous_collapseFun) (by
        rw [mem_preimage, hcz, mem_singleton_iff, OnePoint.coe_eq_coe]
        exact hx₁0)
    convert h1 using 1
    ext x
    exact hFα x
  have hAne : (F ⁻¹' {α}).Nonempty := hFs α
  set U : Set E := (↑) ⁻¹' (S₁.symm ⁻¹' B.V)
  have hUo : IsOpen U :=
    (B.isOpen_V.preimage S₁.symm.continuous).preimage OnePoint.continuous_coe
  have hAU : F ⁻¹' {α} ⊆ U := fun x hx => (B.collapseFun_eq_zero_iff.1 ((hFα x).1 hx)).1
  obtain ⟨κ, hκc, hκs, hκU, p, hκp, hκi⟩ := exists_collapse hA hAne hUo hAU
    fun V hV hAV ε hε => exists_homeomorph_shrink hFc hFcl hFs hαβ hFinj hA hV hAV hε
  have hκU' : ∀ d ∈ U, κ d ∈ U := by
    intro d hd
    by_contra h
    rcases hκi _ _ (hκU _ h) with h1 | h1
    · exact h (by rw [h1]; exact hd)
    · exact h (hAU h1)
  set D : Set E := (↑) ⁻¹' (S₁.symm ⁻¹' B.Wᶜ)
  have hDc : IsCompact D := hcomp _ B.isOpen_W.isClosed_compl (not_not.2 hzW)
  have hUD : U ⊆ D := fun x hx => disjoint_left.1 B.disjoint hx
  have hκD : ∀ d ∈ D, κ d ∈ D := by
    intro d hd
    by_cases hdU : d ∈ U
    · exact hUD (hκU' d hdU)
    · rwa [hκU d hdU]
  -- the collapse map sends `D` onto the closed ball
  have hq1 : ∀ d ∈ D, ∃ y ∈ closedBall (0 : E) 1, c (S₁.symm d) = (y : OnePoint E) := by
    intro d hd
    by_cases hr : S₁.symm d ∈ range B.e
    · obtain ⟨x, hx⟩ := hr
      refine ⟨x, ?_, by rw [← hx]; exact B.collapseFun_e x⟩
      rw [mem_closedBall_zero_iff]
      by_contra! h
      exact hd (hx ▸ B.mem_W x h)
    · refine ⟨0, by simp, ?_⟩
      rcases B.mem_V_or_mem_W_of_notMem_range hr with h | h
      · exact B.collapseFun_of_mem_V hr h
      · exact absurd h hd
  have hq2 : ∀ y ∈ closedBall (0 : E) 1, ∃ d ∈ D, c (S₁.symm d) = (y : OnePoint E) := by
    intro y hy
    by_cases hy0 : y = 0
    · obtain ⟨d, hd⟩ := hAne
      exact ⟨d, hUD (hAU hd), by rw [hy0]; exact (hFα d).1 hd⟩
    · have h1 : B.e ⟨y, hy0⟩ ∉ B.W := fun h =>
        absurd (B.lt_norm_of_mem_W h) (not_lt.2 (by simpa using hy))
      obtain ⟨d, hd⟩ : ∃ d : E, (d : OnePoint E) = S₁ (B.e ⟨y, hy0⟩) :=
        ne_infty_iff_exists.1 fun h => h1 (S₁.injective (h.trans hS₁.symm) ▸ hzW)
      have h2 : S₁.symm d = B.e ⟨y, hy0⟩ := by rw [hd, Homeomorph.symm_apply_apply]
      refine ⟨d, ?_, by rw [h2]; exact B.collapseFun_e _⟩
      change S₁.symm d ∈ B.Wᶜ
      rw [h2]
      exact h1
  choose! σ hσD hσ using hq2
  -- `κ` is constant on the fibres of the collapse map in `D`
  have hκσ : ∀ d ∈ D, ∀ y ∈ closedBall (0 : E) 1, c (S₁.symm d) = (y : OnePoint E) →
      κ (σ y) = κ d := by
    intro d _ y hy hdy
    have h1 : c (S₁.symm (σ y)) = c (S₁.symm d) := (hσ y hy).trans hdy.symm
    rcases B.collapseFun_injective_off h1 with h2 | h2 | h2
    · rw [OnePoint.coe_injective (S₁.symm.injective h2)]
    · have h3 : σ y ∈ F ⁻¹' {α} := (hFα _).2 h2
      have h4 : d ∈ F ⁻¹' {α} := (hFα _).2 (h1.symm.trans h2)
      rw [(hκp _).2 h3, (hκp _).2 h4]
    · rw [← hc, hσ y hy] at h2
      exact absurd h2 (coe_ne_infty _)
  refine ⟨fun y => S₁.symm (κ (σ y)), ?_, ?_, ?_, ?_⟩
  · refine S₁.symm.continuous.comp_continuousOn (OnePoint.continuous_coe.comp_continuousOn ?_)
    rw [continuousOn_iff_isClosed]
    intro t ht
    refine ⟨(↑) ⁻¹' ((fun d : E => c (S₁.symm d)) '' (D ∩ κ ⁻¹' t)), ?_, ?_⟩
    · refine IsClosed.preimage OnePoint.continuous_coe (IsCompact.isClosed ?_)
      refine (hDc.inter_right (ht.preimage hκc)).image ?_
      exact B.continuous_collapseFun.comp (S₁.symm.continuous.comp OnePoint.continuous_coe)
    · ext y
      constructor
      · rintro ⟨h1, hy⟩
        exact ⟨⟨σ y, ⟨hσD y hy, h1⟩, hσ y hy⟩, hy⟩
      · rintro ⟨⟨d, ⟨hd, hdt⟩, hdy⟩, hy⟩
        refine ⟨?_, hy⟩
        rw [mem_preimage, hκσ d hd y hy hdy]
        exact hdt
  · intro y hy y' hy' hyy'
    have h1 : κ (σ y) = κ (σ y') := OnePoint.coe_injective (S₁.symm.injective hyy')
    rw [← OnePoint.coe_eq_coe, ← hσ y hy, ← hσ y' hy']
    rcases hκi _ _ h1 with h2 | h2
    · rw [h2]
    · have h3 : σ y' ∈ F ⁻¹' {α} := (hκp _).1 (h1.symm.trans ((hκp _).2 h2))
      rw [(hFα _).1 h2, (hFα _).1 h3]
  · ext w
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hκD _ (hσD y hy)
    · intro hw
      obtain ⟨d, hd⟩ : ∃ d : E, (d : OnePoint E) = S₁ w :=
        ne_infty_iff_exists.1 fun h => hw (S₁.injective (h.trans hS₁.symm) ▸ hzW)
      have hdw : S₁.symm d = w := by rw [hd, Homeomorph.symm_apply_apply]
      have hdD : d ∈ D := by
        change S₁.symm d ∈ B.Wᶜ
        rwa [hdw]
      obtain ⟨d', hd'⟩ := hκs d
      have hd'D : d' ∈ D := by
        by_cases h : d' ∈ U
        · exact hUD h
        · rw [hκU d' h] at hd'
          rwa [hd']
      obtain ⟨y, hy, hyd⟩ := hq1 d' hd'D
      refine ⟨y, hy, ?_⟩
      simp only
      rw [hκσ d' hd'D y hy hyd, hd', hdw]
  · intro x hx
    have hxW : B.e x ∉ B.W := fun h => absurd (B.lt_norm_of_mem_W h) (by rw [hx]; exact lt_irrefl _)
    have hxV : B.e x ∉ B.V := fun h => absurd (B.norm_lt_of_mem_V h) (by rw [hx]; exact lt_irrefl _)
    obtain ⟨d, hd⟩ : ∃ d : E, (d : OnePoint E) = S₁ (B.e x) :=
      ne_infty_iff_exists.1 fun h => hxW (S₁.injective (h.trans hS₁.symm) ▸ hzW)
    have hdx : S₁.symm d = B.e x := by rw [hd, Homeomorph.symm_apply_apply]
    have hdD : d ∈ D := by
      change S₁.symm d ∈ B.Wᶜ
      rwa [hdx]
    have hdU : d ∉ U := by
      change S₁.symm d ∉ B.V
      rwa [hdx]
    simp only
    rw [hκσ d hdD x (by rw [mem_closedBall_zero_iff, hx]) (by rw [hdx]; exact B.collapseFun_e x),
      hκU d hdU, hdx]

-- Generalized Schoenflies theorem. Every bicollared sphere in the one-point compactification of
-- a finite-dimensional real inner product space is the image of the unit sphere under a
-- homeomorphism of the compactification that extends its parametrization.
private theorem Bicollar.exists_homeomorph [FiniteDimensional ℝ E] [Nontrivial E] (B : Bicollar E) :
    ∃ H : OnePoint E ≃ₜ OnePoint E, ∀ x : {x : E // x ≠ 0}, ‖(x : E)‖ = 1 →
      H ((x : E) : OnePoint E) = B.e x := by
  classical
  have : ProperSpace E := FiniteDimensional.proper_real E
  obtain ⟨Φ₁, h1c, h1i, h1r, h1e⟩ := B.exists_embedding_closedBall
  obtain ⟨Φ₂, h2c, h2i, h2r, h2e⟩ := B.swap.exists_embedding_closedBall
  have h2e' : ∀ x : {x : E // x ≠ 0}, ‖(x : E)‖ = 1 → Φ₂ x = B.e x := fun x hx => by
    rw [h2e x hx, swap_e_of_norm_eq_one B hx]
  have h2r' : Φ₂ '' closedBall 0 1 = B.Vᶜ := h2r
  -- the coordinate on the complement of infinity
  set τ : OnePoint E → E := fun u => u.elim 0 id
  have hτcoe : ∀ x : E, τ x = x := fun _ => rfl
  have hτc : ContinuousOn τ {∞}ᶜ := by
    intro u hu
    obtain ⟨x, rfl⟩ := ne_infty_iff_exists.1 hu
    refine ContinuousAt.continuousWithinAt ?_
    rw [OnePoint.continuousAt_coe]
    exact continuousAt_id
  set C₁ : Set (OnePoint E) := (↑) '' closedBall (0 : E) 1
  set C₂ : Set (OnePoint E) := ((↑) '' ball (0 : E) 1)ᶜ
  have hC₁c : IsClosed C₁ := ((isCompact_closedBall _ _).image OnePoint.continuous_coe).isClosed
  have hC₂c : IsClosed C₂ := (OnePoint.isOpenMap_coe _ isOpen_ball).isClosed_compl
  have hinv : ∀ u ∈ C₂, ∃ y ∈ closedBall (0 : E) 1, onePointInv u = (y : OnePoint E) := by
    intro u hu
    induction u using OnePoint.rec with
    | infty => exact ⟨0, by simp, rfl⟩
    | coe x =>
      have h1 : 1 ≤ ‖x‖ := by
        by_contra! h
        exact hu ⟨x, by simpa using h, rfl⟩
      have h0 : x ≠ 0 := norm_pos_iff.1 (one_pos.trans_le h1)
      refine ⟨_, ?_, onePointInv_coe h0⟩
      rw [mem_closedBall_zero_iff, norm_inversion]
      exact inv_le_one_of_one_le₀ h1
  set H : OnePoint E → OnePoint E := fun u =>
    if u ∈ C₁ then Φ₁ (τ u) else Φ₂ (τ (onePointInv u)) with hH
  have hH1 : ∀ x ∈ closedBall (0 : E) 1, H x = Φ₁ x := fun x hx =>
    ite_eq_left (mem_image_of_mem _ hx)
  have hH2 : ∀ u ∈ C₂, H u = Φ₂ (τ (onePointInv u)) := by
    intro u hu
    by_cases hu1 : u ∈ C₁
    · obtain ⟨x, hx, rfl⟩ := hu1
      have h1 : ‖x‖ = 1 := by
        refine le_antisymm (by simpa using hx) ?_
        by_contra! h
        exact hu ⟨x, by simpa using h, rfl⟩
      have h0 : x ≠ 0 := by
        rintro rfl
        simp at h1
      rw [hH1 x hx, onePointInv_of_norm_eq_one h1, hτcoe, h1e ⟨x, h0⟩ h1, h2e' ⟨x, h0⟩ h1]
    · exact ite_eq_right hu1
  have hcover : ∀ u, u ∈ C₁ ∨ u ∈ C₂ := by
    intro u
    by_cases hu : u ∈ C₂
    · exact Or.inr hu
    · obtain ⟨x, hx, rfl⟩ := not_not.1 hu
      exact Or.inl ⟨x, ball_subset_closedBall hx, rfl⟩
  have hHc : Continuous H := by
    have hcov : C₁ ∪ C₂ = univ := eq_univ_of_forall hcover
    rw [← continuousOn_univ, ← hcov]
    refine ContinuousOn.union_of_isClosed ?_ ?_ hC₁c hC₂c
    · refine ContinuousOn.congr (f := fun u => Φ₁ (τ u)) ?_ fun u hu => ite_eq_left hu
      refine h1c.comp (hτc.mono ?_) ?_
      · rintro _ ⟨x, -, rfl⟩
        exact coe_ne_infty x
      · rintro _ ⟨x, hx, rfl⟩
        exact hx
    · refine ContinuousOn.congr (f := fun u => Φ₂ (τ (onePointInv u))) ?_ hH2
      refine h2c.comp (hτc.comp onePointInv.continuous.continuousOn ?_) ?_
      · intro u hu
        obtain ⟨y, -, hy⟩ := hinv u hu
        rw [hy]
        exact coe_ne_infty y
      · intro u hu
        obtain ⟨y, hy, hyu⟩ := hinv u hu
        simp only
        rw [hyu]
        exact hy
  -- values on the sphere
  have hsph : ∀ w, w ∈ B.Wᶜ → w ∈ B.Vᶜ → ∃ x : {x : E // x ≠ 0}, ‖(x : E)‖ = 1 ∧ B.e x = w := by
    intro w h1 h2
    rcases B.mem_or_mem_or_mem w with h | h | h
    · exact absurd h h2
    · exact absurd h h1
    · exact h
  have hmix : ∀ u ∈ C₁, ∀ v ∈ C₂, H u = H v → u = v := by
    rintro _ ⟨x, hx, rfl⟩ v hv huv
    obtain ⟨y, hy, hyv⟩ := hinv v hv
    rw [hH1 x hx, hH2 v hv, hyv, hτcoe] at huv
    obtain ⟨s, hs, hsx⟩ := hsph (Φ₁ x) (h1r ▸ mem_image_of_mem _ hx)
      (huv ▸ h2r' ▸ mem_image_of_mem _ hy)
    have hsB : (s : E) ∈ closedBall (0 : E) 1 := by rw [mem_closedBall_zero_iff, hs]
    have h3 : (s : E) = x := h1i hsB hx ((h1e s hs).trans hsx)
    have h4 : (s : E) = y := h2i hsB hy ((h2e' s hs).trans (hsx.trans huv))
    rw [← onePointInv_onePointInv v, hyv, ← h4, onePointInv_of_norm_eq_one hs, h3]
  have hHi : Function.Injective H := by
    intro u v huv
    rcases hcover u with hu | hu <;> rcases hcover v with hv | hv
    · obtain ⟨x, hx, rfl⟩ := hu
      obtain ⟨y, hy, rfl⟩ := hv
      rw [hH1 x hx, hH1 y hy] at huv
      rw [h1i hx hy huv]
    · exact hmix u hu v hv huv
    · exact (hmix v hv u hu huv.symm).symm
    · obtain ⟨x, hx, hxu⟩ := hinv u hu
      obtain ⟨y, hy, hyv⟩ := hinv v hv
      rw [hH2 u hu, hH2 v hv, hxu, hyv] at huv
      rw [← onePointInv_onePointInv u, ← onePointInv_onePointInv v, hxu, hyv, h2i hx hy huv]
  have hHs : Function.Surjective H := by
    intro w
    by_cases hw : w ∈ B.W
    · have h1 : w ∈ Φ₂ '' closedBall 0 1 := by
        rw [h2r']
        exact fun h => disjoint_left.1 B.disjoint h hw
      obtain ⟨y, hy, rfl⟩ := h1
      have h2 : onePointInv (y : OnePoint E) ∈ C₂ := by
        rintro ⟨x, hx, hxy⟩
        have h3 : ‖x‖ < 1 := by simpa using hx
        have h4 : ‖y‖ ≤ 1 := by simpa using hy
        by_cases hy0 : y = 0
        · rw [hy0, onePointInv_zero] at hxy
          exact coe_ne_infty x hxy
        · rw [onePointInv_coe hy0, OnePoint.coe_eq_coe] at hxy
          rw [hxy, norm_inversion] at h3
          exact absurd h3 (not_lt.2 ((one_le_inv₀ (norm_pos_iff.2 hy0)).2 h4))
      refine ⟨onePointInv (y : OnePoint E), ?_⟩
      rw [hH2 _ h2, onePointInv_onePointInv, hτcoe]
    · have h1 : w ∈ Φ₁ '' closedBall 0 1 := by
        rw [h1r]
        exact hw
      obtain ⟨x, hx, rfl⟩ := h1
      exact ⟨x, hH1 x hx⟩
  refine ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective H ⟨hHi, hHs⟩) hHc, ?_⟩
  intro x hx
  exact (hH1 x (by rw [mem_closedBall_zero_iff, hx])).trans (h1e x hx)

-- For every point `v` of the open unit ball there is a homeomorphism of the space that is the
-- identity off the open unit ball and sends `0` to `v`.
private theorem exists_homeomorph_apply_zero_eq [CompleteSpace E] {v : E} (hv : ‖v‖ < 1) :
    ∃ N : E ≃ₜ E, N 0 = v ∧ ∀ x, 1 ≤ ‖x‖ → N x = x := by
  have h1 : LipschitzWith ‖v‖₊ fun x : E => (max 0 (1 - ‖x‖)) • v :=
    LipschitzWith.of_dist_le_mul fun x y => by
      rw [dist_eq_norm, ← sub_smul, norm_smul, mul_comm, coe_nnNorm, dist_eq_norm]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg v)
      calc ‖max 0 (1 - ‖x‖) - max 0 (1 - ‖y‖)‖
          ≤ |(1 - ‖x‖) - (1 - ‖y‖)| := by
            rw [Real.norm_eq_abs]
            exact abs_max_sub_max_le_abs _ _ _ |>.trans' (by rw [max_comm 0, max_comm 0])
        _ = |‖y‖ - ‖x‖| := by congr 1; ring
        _ ≤ ‖x - y‖ := by rw [norm_sub_rev]; exact abs_norm_sub_norm_le _ _
  obtain ⟨N, hN⟩ := exists_homeomorph_id_add h1 hv
  refine ⟨N, by simp [hN], fun x hx => ?_⟩
  rw [hN, max_eq_left (by linarith), zero_smul, add_zero]

-- For every point `q` of the one-point compactification off the unit sphere there is a
-- homeomorphism that fixes the unit sphere pointwise and sends `∞` to `q`.
private theorem exists_homeomorph_apply_infty_eq [FiniteDimensional ℝ E] {q : OnePoint E}
    (hq : ∀ x : E, ‖x‖ = 1 → q ≠ x) :
    ∃ M : OnePoint E ≃ₜ OnePoint E, M ∞ = q ∧ ∀ x : E, ‖x‖ = 1 → M x = x := by
  have : ProperSpace E := FiniteDimensional.proper_real E
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  -- the case of a point of the open ball
  have key : ∀ v : E, ‖v‖ < 1 → ∃ M : OnePoint E ≃ₜ OnePoint E, M ((0 : E) : OnePoint E) = v ∧
      ∀ x : E, ‖x‖ = 1 → M x = x := by
    intro v hv
    obtain ⟨N, hN0, hN1⟩ := exists_homeomorph_apply_zero_eq hv
    exact ⟨Homeomorph.onePointCongr N, congrArg _ hN0, fun x hx => congrArg _ (hN1 x hx.ge)⟩
  by_cases h : ∃ v : E, ‖v‖ < 1 ∧ q = v
  · obtain ⟨v, hv, rfl⟩ := h
    obtain ⟨M, hM0, hM1⟩ := key v hv
    refine ⟨onePointInv.trans M, ?_, fun x hx => ?_⟩
    · rw [Homeomorph.trans_apply, onePointInv_infty, hM0]
    · rw [Homeomorph.trans_apply, onePointInv_of_norm_eq_one hx, hM1 x hx]
  · obtain ⟨v, hv, hvq⟩ : ∃ v : E, ‖v‖ < 1 ∧ onePointInv q = v := by
      induction q using OnePoint.rec with
      | infty => exact ⟨0, by simp, rfl⟩
      | coe x =>
        have h1 : 1 < ‖x‖ := by
          refine lt_of_le_of_ne ?_ fun h1 => hq x h1.symm rfl
          by_contra! h1
          exact h ⟨x, h1, rfl⟩
        have h0 : x ≠ 0 := norm_pos_iff.1 (one_pos.trans h1)
        refine ⟨_, ?_, onePointInv_coe h0⟩
        rw [norm_inversion]
        exact inv_lt_one_of_one_lt₀ h1
    obtain ⟨M, hM0, hM1⟩ := key v hv
    refine ⟨(onePointInv.trans M).trans onePointInv, ?_, fun x hx => ?_⟩
    · change onePointInv (M (onePointInv ∞)) = q
      rw [onePointInv_infty, hM0, ← hvq, onePointInv_onePointInv]
    · change onePointInv (M (onePointInv x)) = x
      rw [onePointInv_of_norm_eq_one hx, hM1 x hx, onePointInv_of_norm_eq_one hx]

omit [InnerProductSpace ℝ E] in
-- A homeomorphism of the one-point compactification that fixes `∞` restricts to a homeomorphism
-- of the space.
private theorem exists_homeomorph_restrict (H : OnePoint E ≃ₜ OnePoint E) (hH : H ∞ = ∞) :
    ∃ H' : E ≃ₜ E, ∀ x : E, ((H' x : E) : OnePoint E) = H x := by
  have h1 : ∀ x, x ∈ ({∞}ᶜ : Set (OnePoint E)) ↔ H x ∈ ({∞}ᶜ : Set (OnePoint E)) := fun x =>
    not_congr ⟨fun h => by rw [mem_singleton_iff.1 h, hH]; rfl,
      fun h => H.injective (h.trans hH.symm)⟩
  refine ⟨(OnePoint.finitePartHomeomorph.trans (H.subtype h1)).trans
    OnePoint.finitePartHomeomorph.symm, fun x => ?_⟩
  exact congrArg Subtype.val (OnePoint.finitePartHomeomorph.apply_symm_apply
    (H.subtype h1 (OnePoint.finitePartHomeomorph x)))

-- Generalized Schoenflies theorem in the space. A bicollared sphere in the one-point
-- compactification that avoids `∞` is the image of the unit sphere under a homeomorphism of the
-- space that extends its parametrization.
theorem Bicollar.exists_homeomorph_of_ne_infty [FiniteDimensional ℝ E] [Nontrivial E]
    (B : Bicollar E) (hB : ∀ x : {x : E // x ≠ 0}, ‖(x : E)‖ = 1 → B.e x ≠ ∞) :
    ∃ H : E ≃ₜ E, ∀ x : {x : E // x ≠ 0}, ‖(x : E)‖ = 1 →
      ((H x : E) : OnePoint E) = B.e x := by
  have hne : ∀ x : E, ‖x‖ = 1 → x ≠ 0 := by
    rintro x hx rfl
    simp at hx
  obtain ⟨H, hH⟩ := B.exists_homeomorph
  obtain ⟨M, hM0, hM1⟩ := exists_homeomorph_apply_infty_eq (q := H.symm ∞) fun x hx h => by
    refine hB ⟨x, hne x hx⟩ hx ?_
    rw [← hH ⟨x, hne x hx⟩ hx, ← h, Homeomorph.apply_symm_apply]
  obtain ⟨H', hH'⟩ := exists_homeomorph_restrict (M.trans H) (by
    rw [Homeomorph.trans_apply, hM0, Homeomorph.apply_symm_apply])
  refine ⟨H', fun x hx => ?_⟩
  rw [hH', Homeomorph.trans_apply, hM1 x hx, hH x hx]

end MathlibExt.Topology.Annulus.Internal
