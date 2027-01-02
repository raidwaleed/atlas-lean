/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal.Correspondences.Components
public import MathlibExt.AlgebraicGeometry.VanishingIdeal
public import MathlibExt.AlgebraicGeometry.SmoothReduced
public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import Mathlib.AlgebraicGeometry.Morphisms.OpenImmersion

/-!
# The pieces of a graph

The finite correspondence of a map `a : U ⟶ X` is a sum over the irreducible components of `U`.
The integral subscheme of `U × X` for a component is the graph of `a` on that component: its
projection to `U` is an open immersion onto the component (`graph_piece`).

The irreducible components of a space that is covered by disjoint open pieces are the components of
the pieces (`pieceMap_bijective`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal.GraphProducts
open _root_.CategoryTheory _root_.CategoryTheory.Limits
open _root_.AlgebraicGeometry TopologicalSpace Topology
open MathlibExt.AlgebraicGeometry FiniteTransferCycleModels

section Pieces
variable {T : Type*} [TopologicalSpace T] {E : Type*} [TopologicalSpace E] {m : E → T}

/- The closure of the image of a component under an open embedding is a component. -/
lemma image_component (hm : IsOpenEmbedding m) (c : irreducibleComponents E) :
    closure (m '' c.1) ∈ irreducibleComponents T := by
  refine ⟨(c.2.1.image m hm.continuous.continuousOn).closure, fun W hW hcW => ?_⟩
  have hc : c.1 ⊆ m ⁻¹' W := fun x hx => hcW (subset_closure ⟨x, hx, rfl⟩)
  obtain ⟨x, hx⟩ := c.2.1.1
  have hn : (W ∩ Set.range m).Nonempty := ⟨m x, hc hx, x, rfl⟩
  have h₁ : m ⁻¹' W ⊆ c.1 := c.2.2 (hW.preimage hm hn) hc
  refine (subset_closure_inter_of_isPreirreducible_of_isOpen hW.2 hm.isOpen_range hn).trans
    (closure_mono ?_)
  rintro _ ⟨hy, y, rfl⟩
  exact ⟨y, h₁ hy, rfl⟩

/- The component is recovered as a preimage. -/
private lemma preimage_image_component (hm : IsOpenEmbedding m) (c : irreducibleComponents E) :
    m ⁻¹' closure (m '' c.1) = c.1 := by
  have hc : c.1 ⊆ m ⁻¹' closure (m '' c.1) := fun x hx => subset_closure ⟨x, hx, rfl⟩
  obtain ⟨x, hx⟩ := c.2.1.1
  exact Set.Subset.antisymm (c.2.2 ((image_component hm c).1.preimage hm ⟨m x, hc hx, x,
      rfl⟩) hc) hc

variable {ι : Type*} {F : ι → Type*} [∀ i, TopologicalSpace (F i)] {n : ∀ i, F i → T}
  (hn : ∀ i, IsOpenEmbedding (n i))

/- The component of the whole space given by a component of a piece. -/
def pieceMap (c : Σ i, irreducibleComponents (F i)) : irreducibleComponents T :=
  ⟨closure (n c.1 '' c.2.1), image_component (hn c.1) c.2⟩

/- **The components of a disjoint union of open pieces are the components of the pieces.** -/
theorem pieceMap_bijective
    (hd : ∀ i j, (Set.range (n i) ∩ Set.range (n j)).Nonempty → i = j)
    (hc : ∀ t, ∃ i, t ∈ Set.range (n i)) : Function.Bijective (pieceMap hn) := by
  constructor
  · rintro ⟨i, c⟩ ⟨j, d⟩ h
    have h' : closure (n i '' c.1) = closure (n j '' d.1) := congrArg Subtype.val h
    have hi := image_component (hn i) c
    obtain ⟨x, hx⟩ := c.2.1.1
    obtain ⟨y, hy⟩ := d.2.1.1
    have h₁ : (closure (n i '' c.1) ∩ Set.range (n i)).Nonempty :=
      ⟨n i x, subset_closure ⟨x, hx, rfl⟩, x, rfl⟩
    have h₂ : (closure (n i '' c.1) ∩ Set.range (n j)).Nonempty :=
      ⟨n j y, h' ▸ subset_closure ⟨y, hy, rfl⟩, y, rfl⟩
    obtain ⟨t, -, ht⟩ := hi.1.2 _ _ (hn i).isOpen_range (hn j).isOpen_range h₁ h₂
    obtain rfl := hd i j ⟨t, ht⟩
    have e : c.1 = d.1 := by
      rw [← preimage_image_component (hn i) c, h', preimage_image_component (hn i) d]
    rw [Subtype.ext e]
  · intro e
    obtain ⟨t, ht⟩ := e.2.1.1
    obtain ⟨i, x, rfl⟩ := hc t
    have he := preimage_mem_irreducibleComponents e.2 (hn i) ⟨n i x, ht, x, rfl⟩
    refine ⟨⟨i, ⟨_, he⟩⟩, Subtype.ext ?_⟩
    exact closure_image_preimage_of_isPreirreducible (n i) (hn i).isOpenMap e.1 ⟨x, ht⟩ e.2.1.2
      (isClosed_of_mem_irreducibleComponents _ e.2)

end Pieces

variable {k : Type} [Field k]

/- Smooth schemes over a field are reduced. -/
instance smooth_isReduced (U : SmoothScheme k) : IsReduced U.scheme.left :=
  isReduced_of_smooth_over_field U.smooth

instance graphMap_closed {U X : SmoothScheme k} (a : U ⟶ X) : IsClosedImmersion (graphMap a) := by
  have h : graphMap a ≫ pullback.fst U.scheme.hom X.scheme.hom = 𝟙 _ := pullback.lift_fst _ _ _
  have : IsClosedImmersion (graphMap a ≫ pullback.fst U.scheme.hom X.scheme.hom) := by
    rw [h]; infer_instance
  exact IsClosedImmersion.of_comp (graphMap a) (pullback.fst U.scheme.hom X.scheme.hom)

/- **The piece of a graph over a component** is the graph of the map on that component. -/
theorem graph_piece (G : GraphSystem k) {U X : SmoothScheme k} (a : U ⟶ X)
    (z : irreducibleComponents U.scheme.left) :
    let g := (G.geometry U X a).image z
    let j := g.presentation.inclusion ≫ pullback.fst U.scheme.hom X.scheme.hom
    IsOpenImmersion j ∧ Set.range j = z.1 ∧ g.presentation.inclusion = j ≫ graphMap a := by
  intro g j
  let Γ := graphMap a
  have hΓ : Γ ≫ pullback.fst U.scheme.hom X.scheme.hom = 𝟙 _ := pullback.lift_fst _ _ _
  have hz := isClosed_of_mem_irreducibleComponents _ z.2
  -- the support is the image of the component
  have hs : Set.range g.presentation.inclusion = Γ '' z.1 := by
    rw [g.presentation.support_eq, (G.geometry U X a).image_eq z, ← Set.image_singleton,
      Γ.isClosedEmbedding.closure_image_eq, z.2.1.closure_genericPoint hz]
  -- the inclusion factors through the graph
  obtain ⟨j', hj', -⟩ := IsClosedImmersion.existsUnique_comp_eq_of_range_subset_of_isReduced Γ
    g.presentation.inclusion (by
      rw [hs]
      exact Set.image_subset_range _ _)
  have ej : j = j' := by
    change g.presentation.inclusion ≫ _ = _
    rw [← hj', Category.assoc, hΓ, Category.comp_id]
  have hr : Set.range j = z.1 := by
    apply Γ.isClosedEmbedding.injective.image_injective
    rw [← hs, ← hj', ej, ← Set.range_comp]
    rfl
  have hcl : IsClosedImmersion j := by
    have : IsClosedImmersion (j' ≫ Γ) := by rw [hj']; infer_instance
    rw [ej]
    exact IsClosedImmersion.of_comp j' Γ
  refine ⟨?_, hr, by rw [ej, hj']⟩
  -- a closed immersion onto an open subset of a reduced scheme is an open immersion
  let O : U.scheme.left.Opens := ⟨z.1, component_open G z⟩
  have hO : Set.range j ⊆ Set.range O.ι := by
    rw [hr, Scheme.Opens.range_ι]
    exact subset_rfl
  let l := IsOpenImmersion.lift O.ι j hO
  have hl : l ≫ O.ι = j := IsOpenImmersion.lift_fac _ _ _
  have h₁ : IsClosedImmersion l := by
    have : IsClosedImmersion (l ≫ O.ι) := by rw [hl]; exact hcl
    exact IsClosedImmersion.of_comp l O.ι
  have h₂ : Surjective l := ⟨fun x => by
    have hx : O.ι x ∈ Set.range j := by
      rw [hr]
      exact (Scheme.Opens.range_ι O).subset ⟨x, rfl⟩
    obtain ⟨y, hy⟩ := hx
    refine ⟨y, O.ι.isOpenEmbedding.injective ?_⟩
    rw [← Scheme.Hom.comp_apply, hl, hy]⟩
  have : IsIso l := isIso_of_isClosedImmersion_of_surjective l
  rw [← hl]
  infer_instance

end MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal.GraphProducts
