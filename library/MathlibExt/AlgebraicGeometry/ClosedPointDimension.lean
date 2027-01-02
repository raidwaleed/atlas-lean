/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.Topology.JacobsonSpace
public import Mathlib.Topology.KrullDimension
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Mathlib.AlgebraicGeometry.Properties

/-!
# The dimension of a scheme through its local rings at the closed points

* `ringKrullDim_stalk_eq_of_flat_of_locallyQuasiFinite`: a flat and locally quasi-finite morphism,
  for example an open immersion or a finite flat morphism, preserves the dimension of the local
  rings.

Let `X` be a scheme whose underlying space is a Jacobson space, for example a scheme locally of
finite type over a field, and suppose that the local rings of `X` at all closed points have the same
dimension `d`.

* `topologicalKrullDim_eq_of_forall_isClosed`: if `X` is not empty, its dimension is `d`.
* `topologicalKrullDim_opens_eq_of_forall_isClosed`: every nonempty open subset of `X` has dimension
  `d`.
* `topologicalKrullDim_irreducibleComponent_eq_of_forall_isClosed`: if `X` is locally Noetherian,
  every irreducible component of `X` has dimension `d`.

The dimension of the local ring at a point is the supremum of the lengths of the chains of its
generalizations. Every point of `X` specializes to a closed point, so the dimension of `X` is the
supremum over the closed points. The closed points of an open subset are closed in `X` and have the
same local rings. Finally, an irreducible component of a locally Noetherian scheme contains a
nonempty open subset of the scheme.
-/

@[expose] public section

open CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry

variable {X Y : Scheme.{u}}

/-- **Flat and locally quasi-finite morphisms preserve the dimension of the local rings.** Let
`φ : X ⟶ Y` be a flat and locally quasi-finite morphism of schemes and `x` a point of `X`. Then the
local ring of `X` at `x` and the local ring of `Y` at `φ x` have the same Krull dimension. -/
theorem ringKrullDim_stalk_eq_of_flat_of_locallyQuasiFinite (φ : X ⟶ Y) [Flat φ]
    [LocallyQuasiFinite φ] (x : X) :
    ringKrullDim (X.presheaf.stalk x) = ringKrullDim (Y.presheaf.stalk (φ x)) := by
  rw [ringKrullDim_stalk_eq_coheight, ringKrullDim_stalk_eq_coheight]
  congr 1
  refine Order.coheight_eq_of_strictMono φ (fun a b hab ↦ ?_) (fun a b hab ↦ ?_) x
  · have h₁ : b ⤳ a := hab.le
    refine lt_of_le_not_ge (h₁.map φ.continuous) fun h ↦ hab.not_ge ?_
    have h₂ : φ b = φ a := ((h₁.map φ.continuous).antisymm h).eq
    have := (φ.isDiscrete_preimage_singleton (φ a)).to_subtype
    have h₃ : (⟨b, h₂⟩ : φ ⁻¹' {φ a}) ⤳ ⟨a, rfl⟩ :=
      Topology.IsInducing.subtypeVal.specializes_iff.1 h₁
    exact (congrArg Subtype.val h₃.eq).le
  · obtain ⟨a', ha', rfl⟩ := Flat.generalizingMap φ hab.le
    exact ⟨a', lt_of_le_not_ge ha' fun h ↦ hab.not_ge (h.map φ.continuous), rfl⟩

variable [JacobsonSpace X] {d : WithBot ℕ∞}
  (h : ∀ x : X, IsClosed {x} → ringKrullDim (X.presheaf.stalk x) = d)

include h

/-- **The dimension of a scheme through its closed points.** Let `X` be a nonempty scheme whose
underlying space is a Jacobson space. If the local rings of `X` at all closed points have the same
Krull dimension `d`, then `X` has dimension `d`. -/
theorem topologicalKrullDim_eq_of_forall_isClosed [Nonempty X] : topologicalKrullDim X = d := by
  rw [topologicalKrullDim, Order.krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := X)),
    Order.krullDim_eq_iSup_coheight]
  refine le_antisymm (iSup_le fun y ↦ ?_) ?_
  · obtain ⟨x, hx, hxc⟩ := nonempty_inter_closedPoints (Z := closure {y})
      ⟨y, subset_closure rfl⟩ isClosed_closure.isLocallyClosed
    have hxy : x ≤ y := specializes_iff_mem_closure.2 hx
    rw [← h x hxc, ringKrullDim_stalk_eq_coheight]
    exact WithBot.coe_le_coe.2 (Order.coheight_anti hxy)
  · obtain ⟨x, -, hxc⟩ := nonempty_inter_closedPoints (Z := (Set.univ : Set X)) Set.univ_nonempty
      isClosed_univ.isLocallyClosed
    rw [← h x hxc, ringKrullDim_stalk_eq_coheight]
    exact le_iSup (fun a : X ↦ (Order.coheight a : WithBot ℕ∞)) x

/-- **The dimension of the open subsets through the closed points.** Let `X` be a scheme whose
underlying space is a Jacobson space. If the local rings of `X` at all closed points have the same
Krull dimension `d`, then every nonempty open subset of `X` has dimension `d`. -/
theorem topologicalKrullDim_opens_eq_of_forall_isClosed (U : X.Opens)
    (hU : (U : Set X).Nonempty) : topologicalKrullDim U = d := by
  have : JacobsonSpace U.toScheme := .of_isOpenEmbedding U.ι.isOpenEmbedding
  have : Nonempty U.toScheme := hU.to_subtype
  refine topologicalKrullDim_eq_of_forall_isClosed (X := U.toScheme) fun x hx ↦ ?_
  rw [ringKrullDim_stalk_eq_of_flat_of_locallyQuasiFinite U.ι]
  refine h _ ?_
  have h₁ : x ∈ U.ι ⁻¹' closedPoints X := by
    rw [U.ι.isOpenEmbedding.preimage_closedPoints]
    exact hx
  exact h₁

/-- **The dimension of the irreducible components through the closed points.** Let `X` be a locally
Noetherian scheme whose underlying space is a Jacobson space. If the local rings of `X` at all
closed points have the same Krull dimension `d`, then every irreducible component of `X` has
dimension `d`. -/
theorem topologicalKrullDim_irreducibleComponent_eq_of_forall_isClosed [IsLocallyNoetherian X]
    {Z : Set X} (hZ : Z ∈ irreducibleComponents X) : topologicalKrullDim Z = d := by
  obtain ⟨z, hz⟩ := hZ.1.nonempty
  have : Nonempty X := ⟨z⟩
  obtain ⟨V, hV, hzV, -⟩ := exists_isAffineOpen_mem_and_subset (Set.mem_univ z) (U := ⊤)
  have : IsNoetherianRing Γ(X, V) := IsLocallyNoetherian.component_noetherian ⟨V, hV⟩
  have : NoetherianSpace (V : Set X) := noetherianSpace_of_isAffineOpen V hV
  -- a nonempty open subset of `X` contained in the component
  obtain ⟨o, ho, hne, hsub⟩ := NoetherianSpace.exists_isOpen_nonempty_subset_irreducibleComponent
    (Subtype.val ⁻¹' Z : Set (V : Set X)) (preimage_mem_irreducibleComponents hZ
      V.isOpen.isOpenEmbedding_subtypeVal ⟨z, hz, ⟨z, hzV⟩, rfl⟩)
  let U : X.Opens := ⟨Subtype.val '' o, V.isOpen.isOpenMap_subtype_val o ho⟩
  have hUZ : (U : Set X) ⊆ Z := Set.image_subset_iff.2 hsub
  refine le_antisymm ?_ ?_
  · exact (topologicalKrullDim_subspace_le X Z).trans_eq
      (topologicalKrullDim_eq_of_forall_isClosed h)
  · rw [← topologicalKrullDim_opens_eq_of_forall_isClosed h U (hne.image _)]
    exact (Topology.IsEmbedding.inclusion hUZ).isInducing.topologicalKrullDim_le

end AlgebraicGeometry
