/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.ProperOrdinaryGeometricRealization.Internal.SheafCells
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products

/-!
# Inverse images of free representables

When the right adjoint acts on underlying sections by a functor of sites, the left adjoint
sends the free representable on `U` to the free representable on the image of `U`. The same
calculation gives preservation of complexes which are bounded above and degreewise small sums
of these objects.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
@[expose] public noncomputable section

namespace MathlibExt.CategoryTheory.OrdinaryRealization.Internal.SheafCells

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite

universe u v w

variable {C : Type v} [Category.{u} C] {J : GrothendieckTopology C} (R : Sheaf J RingCat.{u})
    [HasSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]

attribute [local instance high] has_sums

/- `M` is zero or a sum of free cells. -/
def FreeSum (M : SheafOfModules.{u} R) : Prop :=
  IsZero M ∨ ∃ (I : Type u) (W : I → C), Nonempty (M ≅ ∐ fun i => cell R (W i))

/- `K` is bounded above, with terms zero or sums of free cells. -/
def Cellular (K : CochainComplex (SheafOfModules.{u} R) ℤ) : Prop :=
  (∃ n : ℤ, K.IsStrictlyLE n) ∧ ∀ i : ℤ, FreeSum R (K.X i)

/- A sum of the cells at the `W i` is a sum of free cells. -/
theorem freeSum_of_sum {I : Type u} (W : I → C) {M : SheafOfModules.{u} R}
    (h : SumOfCells R W M) : FreeSum R M := by
  rcases h with h | ⟨A, i, e⟩
  · exact Or.inl h
  · exact Or.inr ⟨A, W ∘ i, e⟩

/- Objects with naturally equivalent maps out of them are isomorphic. -/
def isoOfEquiv {A : Type*} [Category* A] {X Y : A}
    (e : ∀ M : A, (X ⟶ M) ≃ (Y ⟶ M))
    (h : ∀ {M N : A} (f : X ⟶ M) (g : M ⟶ N), e N (f ≫ g) = e M f ≫ g) : X ≅ Y where
  hom := (e Y).symm (𝟙 _)
  inv := e X (𝟙 _)
  hom_inv_id := by
    apply (e X).injective
    rw [h, Equiv.apply_symm_apply, Category.id_comp]
  inv_hom_id := by rw [← h, Category.id_comp, Equiv.apply_symm_apply]

variable {R} {D : Type w} [Category.{u} D] {K : GrothendieckTopology D} {S : Sheaf K RingCat.{u}}
    [HasSheafify K AddCommGrpCat.{u}] [K.WEqualsLocallyBijective AddCommGrpCat.{u}]
    {G : C ⥤ D} [G.IsContinuous J K]
    (φ : R ⟶ (G.sheafPushforwardContinuous RingCat.{u} J K).obj S)
    {F : SheafOfModules.{u} R ⥤ SheafOfModules.{u} S} (h : F ⊣ SheafOfModules.pushforward φ)

/- Maps from the image of the cell at `U` are maps from the cell at `G.obj U`. -/
def homCell (U : C) (N : SheafOfModules.{u} S) :
    (F.obj (cell R U) ⟶ N) ≃ (cell S (G.obj U) ⟶ N) :=
  ((h.homEquiv _ N).trans (sections R U _)).trans (sections S (G.obj U) N).symm

/- The image of the cell at `U` is the cell at `G.obj U`. -/
def mapCell (U : C) : F.obj (cell R U) ≅ cell S (G.obj U) := by
  refine isoOfEquiv (homCell φ h U) ?_
  intro M N a b
  apply (sections S (G.obj U) N).injective
  rw [sections_post]
  simp only [homCell, Equiv.trans_apply, Adjunction.homEquiv_naturality_right, sections_post]
  erw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  rfl

include h in
private theorem map_sum [F.Additive] {M : SheafOfModules.{u} R} (hM : FreeSum R M) : FreeSum S
    (F.obj M) := by
  rcases hM with hz | ⟨I, W, ⟨e⟩⟩
  · exact Or.inl (F.map_isZero hz)
  have := h.isLeftAdjoint
  refine Or.inr ⟨I, G.obj ∘ W, ⟨F.mapIso e ≪≫ PreservesCoproduct.iso F _ ≪≫ ?_⟩⟩
  exact HasColimit.isoOfNatIso (Discrete.natIso fun i => mapCell φ h (W i.as))

include h in
/- A left adjoint of pushforward sends cellular complexes to cellular complexes. -/
theorem map_complex [F.Additive] {L : CochainComplex (SheafOfModules.{u} R) ℤ} (hL : Cellular R L) :
    Cellular S ((F.mapHomologicalComplex (.up ℤ)).obj L) := by
  obtain ⟨⟨n, hn⟩, ht⟩ := hL
  refine ⟨⟨n, (CochainComplex.isStrictlyLE_iff _ _).2 ?_⟩, fun i => map_sum φ h (ht i)⟩
  intro i hi
  exact F.map_isZero (L.isZero_of_isStrictlyLE n i hi)

end MathlibExt.CategoryTheory.OrdinaryRealization.Internal.SheafCells
