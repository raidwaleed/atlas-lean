/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.ProperOrdinaryGeometricRealization.Internal.DGCochainAdjunction
public import MathlibExt.AlgebraicGeometry.ProperOrdinaryGeometricRealization.Internal.DGWeightedAction

/-!
# Localising cochain mates out of a left-acyclic complex

A quasi-isomorphism into a complex where the derived comparison is invertible becomes a
split epimorphism after applying the ordinary left adjoint and localising. This permits
cancellation of the denominators on the right-adjoint side without assuming that the right
adjoint takes K-injectives to K-injectives.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
@[expose] public noncomputable section

namespace MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DGCochainAdjunction

open _root_.CategoryTheory _root_.CategoryTheory.Limits
open MathlibExt.DGSource
open MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DGHomCohomology
open MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DGWeightedEvaluation
open CochainComplex CochainComplex.HomComplex

universe u v w
attribute [local instance] HasDerivedCategory.standard

variable {C : Type v} {D : Type w} [Category.{u} C] [Category.{u} D]
    [Abelian C] [Abelian D]
    {F : C ⥤ D} {G : D ⥤ C} [F.Additive] [G.Additive] (h : F ⊣ G)
    {X X' : CochainComplex C ℤ} {Y : CochainComplex D ℤ}
    (k : Type u) [CommRing k] [Linear k C] [Linear k D]
    {L : DerivedCategory C ⥤ DerivedCategory D}
    (ε : DerivedCategory.Q ⋙ L ⟶ F.mapHomologicalComplex (.up ℤ) ⋙ DerivedCategory.Q)

private theorem cancel_denominator (hX : IsIso (ε.app X)) (s : X' ⟶ X) [hs : QuasiIso s]
    {Z : DerivedCategory D} (φ : DerivedCategory.Q.obj (applied F X) ⟶ Z)
    (he : DerivedCategory.Q.map ((F.mapHomologicalComplex (.up ℤ)).map s) ≫ φ = 0) : φ = 0 := by
  rw [← cancel_epi (ε.app X), ← cancel_epi (L.map (DerivedCategory.Q.map s)),
    comp_zero, comp_zero, ← Category.assoc]
  have hn := ε.naturality s
  simp only [Functor.comp_map] at hn
  rw [hn, Category.assoc, he, comp_zero]

private theorem onClasses_mk {n : ℤ} (a : DGHom k n (applied F X) Y)
    (ha : dgDifferential k n a = 0) : onClasses h k X Y n (DGExt.mk a ha) =
    DGExt.mk (mate h k X Y n a) (by rw [mate_d, ha, map_zero]) := rfl

private theorem classes_pre (s : X' ⟶ X) {n : ℤ} (z : DGExt k n (applied F X) Y) :
    onClasses h k X' Y n (pre k ((F.mapHomologicalComplex (.up ℤ)).map s) n Y z) =
      pre k s n (applied G Y) (onClasses h k X Y n z) := by
  obtain ⟨a, ha, rfl⟩ := z.exists_rep
  simp only [pre, DGExt.compLeft_apply, homClass, DGExt.mk_comp_mk, onClasses_mk]
  congr 1
  rw [dgComp_linearHomComplex, dgComp_linearHomComplex, zero_mul, Int.negOnePow_zero, one_smul,
    one_smul, ← Cochain.map_ofHom]
  exact equiv_pre h (Cochain.ofHom s) a (zero_add n)

include h ε in
/- If `ε.app X` is invertible, `derivedMap` is injective on maps from `X` to `applied G Y`. -/
theorem image_injective (hX : IsIso (ε.app X)) [Y.IsKInjective] (n : ℤ) :
    Function.Injective (derivedMap k X (applied G Y) n) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨z, rfl⟩ := (onClasses_bijective h k (X := X) (Y := Y) n).2 x
  obtain ⟨W, s, hs, h0⟩ := refine_zero _ hx
  rw [← classes_pre] at h0
  have he : pre k ((F.mapHomologicalComplex (.up ℤ)).map s) n Y z = 0 :=
    (onClasses_bijective h k (X := W) (Y := Y) n).1 (h0.trans (map_zero _).symm)
  have hz : asDerived z = 0 := by
    apply cancel_denominator ε hX s
    rw [← asDerived_pre]
    change derivedMap k _ _ n (pre k _ n Y z) = 0
    rw [he, map_zero]
  have hz' : z = 0 := (asDerived_surjective n).1 (hz.trans (map_zero (derivedMap k _ _ n)).symm)
  rw [hz', map_zero]

end MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DGCochainAdjunction
