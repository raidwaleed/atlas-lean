/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.ProperOrdinaryGeometricRealization.Internal.CellDiagram
public import MathlibExt.AlgebraicGeometry.ProperOrdinaryGeometricRealization.Internal.ModulePointQuasiIso

/-!
# Exactness of the augmented complex of free cells

Exactness is detected after passing to a conservative family of points. There the chosen
sections of the maps of fibres furnish a contraction of the alternating complex.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
@[expose] public noncomputable section

namespace MathlibExt.CategoryTheory.OrdinaryRealization.Internal.CoveringComplex

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite
open MathlibExt.CategoryTheory.OrdinaryRealization.Internal.ModulePoint
  MathlibExt.CategoryTheory.OrdinaryRealization.Internal.SheafCells

universe u v w

variable {C : Type v} [Category.{u} C] {J : GrothendieckTopology C}
    (R : Sheaf J RingCat.{u}) [HasSheafify J AddCommGrpCat.{u}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    {P : ObjectProperty J.Point.{u}} (hP : P.IsConservativeFamilyOfPoints)

include hP in
private theorem reflect_exact (S : ShortComplex (SheafOfModules.{u} R))
    (h : ∀ x : P.FullSubcategory, (S.map (stalk R x.obj)).Exact) : S.Exact := by
  rw [ShortComplex.exact_iff_isZero_homology, IsZero.iff_id_eq_zero]
  have hi : IsIso (0 : S.homology ⟶ S.homology) := by
    apply reflect_iso R hP
    intro x
    have hz := ((ShortComplex.exact_iff_isZero_homology _).mp (h x)).of_iso
      (S.mapHomologyIso (stalk R x.obj)).symm
    rw [hz.eq_of_src ((stalk R x.obj).map (0 : S.homology ⟶ S.homology)) (𝟙 _)]
    infer_instance
  rw [← cancel_mono (0 : S.homology ⟶ S.homology), Category.id_comp, zero_comp]

include hP in
private theorem reflect_epi {M N : SheafOfModules.{u} R} (f : M ⟶ N)
    (h : ∀ x : P.FullSubcategory, Epi ((stalk R x.obj).map f)) : Epi f := by
  let S := ShortComplex.mk f (0 : N ⟶ N) (comp_zero)
  refine (ShortComplex.exact_iff_epi S rfl).mp (reflect_exact R hP S ?_)
  intro x
  exact (ShortComplex.exact_iff_epi _ ((stalk R x.obj).map_zero _ _)).mpr (h x)

section Change

variable {A B D : Type*} [Category* A] [Category* B] [Category* D]
    [Preadditive A] [Preadditive B] {T : D ⥤ D} (π : T ⟶ 𝟭 D)
    (X : D) (F : D ⥤ A) (G : A ⥤ B) [G.Additive]

/- Applying a functor to the short complex of a covering complex gives that of the composite. -/
def shortMap (n : ℕ) : (short π X F n).map G ≅ short π X (F ⋙ G) n :=
  ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (by rw [Iso.refl_hom, Iso.refl_hom, Category.id_comp, Category.comp_id]; exact
      (d_map π X F G _).symm)
    (by rw [Iso.refl_hom, Iso.refl_hom, Category.id_comp, Category.comp_id]; exact
      (d_map π X F G _).symm)

/- Isomorphic functors have isomorphic short complexes. -/
def shortIso {F F' : D ⥤ A} (e : F ≅ F') (n : ℕ) : short π X F n ≅ short π X F' n :=
  ShortComplex.isoMk (e.app _) (e.app _) (e.app _) (natural π X e.hom (n + 1)).symm
    (natural π X e.hom n).symm

end Change

variable {D : Type w} [Category* D] (F : D ⥤ C) {T : D ⥤ D} (π : T ⟶ 𝟭 D) (X : D)

/- On the fibre at `x`, the maps `π` have a natural section. -/
def FiberSplit (x : J.Point.{u}) : Prop :=
  ∃ s : F ⋙ x.fiber ⟶ T ⋙ F ⋙ x.fiber, ∀ U, s.app U ≫ (F ⋙ x.fiber).map (π.app U) = 𝟙 _

variable (h : ∀ x : P.FullSubcategory, FiberSplit F π x.obj)

include hP h in
/- If `π` splits on enough stalks, the covering complex of free cells is exact. -/
theorem exact_cells (n : ℕ) : (short π X (F ⋙ cells R) n).Exact := by
  apply reflect_exact R hP
  intro x
  obtain ⟨s, hs⟩ := h x
  rw [ShortComplex.exact_iff_of_iso (shortMap π X (F ⋙ cells R) (stalk R x.obj) n)]
  exact exact π X (cellDiagram R x.obj F) (splitSection R x.obj F s)
    (split_projection R x.obj F s π hs) n

include hP h in
/- If `π` splits on enough stalks, the last map of the covering complex is an epimorphism. -/
theorem epi_cells : Epi (d π X (F ⋙ cells R) 0) := by
  apply reflect_epi R hP
  intro x
  obtain ⟨s, hs⟩ := h x
  rw [d_map]
  exact epi π X (cellDiagram R x.obj F) (splitSection R x.obj F s)
    (split_projection R x.obj F s π hs)

end MathlibExt.CategoryTheory.OrdinaryRealization.Internal.CoveringComplex
