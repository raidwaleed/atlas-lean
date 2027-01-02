/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.GeneralMotivicBundleThom

/-!
# Irreducible components of a smooth scheme

The irreducible components of a smooth scheme are its connected components
(`component_eq_connected`), so they are open (`component_open`). The generic point of a component
lies in each nonempty open part of it (`generic_in_subopen`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal
open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite
open _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry FiniteTransferCycleModels
open TopologicalSpace

variable {k : Type} [Field k] (G₀ : GraphSystem k) {X : SmoothScheme k}

include G₀ in
/- Projecting an identity graph back to its source shows that each irreducible
component is already a whole connected component. -/
theorem component_eq_connected (z : irreducibleComponents X.scheme.left)
    {x : X.scheme.left} (hx : x ∈ (z : Set X.scheme.left)) :
    (z : Set X.scheme.left) = connectedComponent x := by
  let D := G₀.geometry X X (𝟙 X)
  let p : productScheme X X ⟶ X.scheme.left := pullback.fst _ _
  let g := graphMap (𝟙 X)
  have hgp : g ≫ p = 𝟙 _ := pullback.lift_fst _ _ _
  have hleft (y : X.scheme.left) : p (g y) = y := by rw [← Scheme.Hom.comp_apply, hgp]; rfl
  have hclosed := isClosed_of_mem_irreducibleComponents _ z.property
  have hgen := z.property.1.closure_genericPoint hclosed
  let L := (D.image z).presentation
  have hl : Set.range L.inclusion = closure {g z.property.1.genericPoint} :=
    L.support_eq.trans (D.image_eq z)
  obtain ⟨u, hu⟩ := L.component
  have he : (z : Set X.scheme.left) = connectedComponent u := by
    rw [← hu, Scheme.Hom.comp_base]
    change _ = Set.range (⇑p ∘ ⇑L.inclusion)
    rw [Set.range_comp, hl]
    apply Set.Subset.antisymm
    · intro y hy
      refine ⟨g y, ?_, hleft _⟩
      have h := image_closure_subset_closure_image g.continuous
        (s := {z.property.1.genericPoint})
      rw [Set.image_singleton, hgen] at h
      exact h ⟨y, hy, rfl⟩
    · have h := image_closure_subset_closure_image p.continuous
        (s := {g z.property.1.genericPoint})
      rwa [Set.image_singleton, hleft, hgen] at h
  rw [he] at hx ⊢
  exact connectedComponent_eq hx

include G₀ in
theorem component_open (z : irreducibleComponents X.scheme.left) :
    IsOpen (z : Set X.scheme.left) := by
  let _ := X.noetherian
  let R := irreducibleComponents X.scheme.left \ {z.val}
  have hr : IsClosed (⋃₀ R) := by
    rw [Set.sUnion_eq_biUnion]
    exact NoetherianSpace.finite_irreducibleComponents.sdiff.isClosed_biUnion
      fun W hW => isClosed_of_mem_irreducibleComponents _ hW.1
  have he : (z : Set X.scheme.left) = (⋃₀ R)ᶜ := by
    ext x
    constructor
    · intro hx
      rintro ⟨s, hs, hxs⟩
      exact hs.2 (show s = z.val from
        (component_eq_connected G₀ (X := X) ⟨s, hs.1⟩ hxs).trans
          (component_eq_connected G₀ (X := X) z hx).symm)
    · intro hx
      by_contra h
      exact hx ⟨irreducibleComponent x, ⟨irreducibleComponent_mem_irreducibleComponents x,
        fun he => h ((show irreducibleComponent x = z.val from he) ▸ mem_irreducibleComponent)⟩,
          mem_irreducibleComponent⟩
  exact he.symm ▸ hr.isOpen_compl

theorem generic_in_subopen (z : irreducibleComponents X.scheme.left)
    (U : X.scheme.left.Opens) (hU : (U : Set X.scheme.left) ⊆ z.val)
    (hn : U ≠ ⊥) : z.property.1.genericPoint ∈ U := by
  obtain ⟨x, hx⟩ : (U : Set X.scheme.left).Nonempty := by
    by_contra! h
    exact hn (SetLike.coe_injective h)
  have hgen := z.property.1.isGenericPoint_genericPoint
    (isClosed_of_mem_irreducibleComponents _ z.property)
  exact (hgen.specializes (hU hx)).mem_open U.isOpen hx

end MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal
