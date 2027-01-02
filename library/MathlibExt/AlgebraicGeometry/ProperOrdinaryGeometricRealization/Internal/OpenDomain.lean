/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.ProperOrdinaryGeometricRealization.Internal.OpenCondition
public import MathlibExt.AlgebraicGeometry.ProperOrdinaryGeometricRealization.Internal.SliceModuleExtension
public import MathlibExt.Algebra.Homology.DerivedCategory.AdaptedClass

/-!
# Detecting extension by zero by restriction to a slice

For the condition of admitting a map to `U`, restriction to the slice makes the open
comparison invertible. An isomorphism on the slice yields an isomorphism after cutting
down to this open, since every test in the open occurs in the slice.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
@[expose] public noncomputable section

namespace MathlibExt.CategoryTheory.OrdinaryRealization.Internal.OpenCondition

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite
open MathlibExt.CategoryTheory.OrdinaryRealization.Internal.SliceModuleExtension (sheafRestrict)

universe u v w

variable {C : Type v} [Category.{u} C] {J : GrothendieckTopology C} (U : C)
    (R : Sheaf J RingCat.{u}) [HasSheafify J AddCommGrpCat.{u}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{u}]

/- The condition of having a map to `U`. -/
def domain : Open C where
  holds W := Nonempty (W ⟶ U)
  pre f h := h.map (f ≫ ·)

/- If `U` maps to `V`, the condition `domain U` implies `domain V`. -/
theorem domain_mono {U V : C} (a : U ⟶ V) (W : C) : (domain U).holds W → (domain V).holds W :=
  fun h => h.map (· ≫ a)

/- On the slice over `U`, cutting down to `domain U` changes nothing. -/
theorem slice_iso (M : SheafOfModules.{u} R) :
    IsIso ((sheafRestrict R U).map (into (domain U) R M)) := by
  let f := (sheafRestrict R U).map (into (domain U) R M)
  have h (W : (Over U)ᵒᵖ) : IsIso (f.val.app W) :=
    into_inside (domain U) R M (X := op W.unop.left) ⟨W.unop.hom⟩
  let e := PresheafOfModules.isoMk (fun W => asIso (f.val.app W))
    (fun ⦃_ _⦄ g => f.val.naturality g)
  have : IsIso ((SheafOfModules.forget _).map f) := inferInstanceAs (IsIso e.hom)
  exact isIso_of_reflects_iso f (SheafOfModules.forget _)

/- A map that is an isomorphism on the slice over `U` is one after cutting to `domain U`. -/
theorem of_slice {M N : SheafOfModules.{u} R} (f : M ⟶ N) (h : IsIso ((sheafRestrict R U).map f)) :
    IsIso ((extend (domain U) R).map f) := by
  apply iso_on_extension
  rintro W ⟨a⟩
  exact (SheafOfModules.evaluation (R.over U) (op (Over.mk a))).map_isIso
    ((sheafRestrict R U).map f)

section Detect

attribute [local instance] HasDerivedCategory.standard

variable {A B D : Type*} [Category* A] [Category* B] [Category* D] [Abelian A] [Abelian B]
    [Abelian D]
    (F : A ⥤ B) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (G : A ⥤ D) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    (h : ∀ {M N : A} (f : M ⟶ N), IsIso (F.map f) → IsIso (G.map f))

include h in
omit [Abelian B] [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G] in
/- If `F` kills `M`, so does `G`, when `G` inverts the maps that `F` inverts. -/
theorem lift_zero {M : A} (hm : IsZero (F.obj M)) : IsZero (G.obj M) := by
  have he : IsIso (F.map (0 : M ⟶ M)) := by
    rw [hm.eq_of_src (F.map (0 : M ⟶ M)) (𝟙 _)]
    infer_instance
  have hi := h _ he
  rw [G.map_zero] at hi
  rw [IsZero.iff_id_eq_zero, ← cancel_mono (0 : G.obj M ⟶ G.obj M), Category.id_comp, zero_comp]

variable (hz : ∀ {M : A}, IsZero (F.obj M) → IsZero (G.obj M))

include hz in
/- If `F` makes `S` exact, so does `G`, when `G` kills the objects that `F` kills. -/
theorem lift_exact (S : ShortComplex A) (hs : (S.map F).Exact) : (S.map G).Exact := by
  rw [ShortComplex.exact_iff_isZero_homology] at hs ⊢
  exact (hz (hs.of_iso (S.mapHomologyIso F).symm)).of_iso (S.mapHomologyIso G)

include hz in
private theorem lift_acyclic (K : CochainComplex A ℤ)
    (hk : HomologicalComplex.Acyclic ((F.mapHomologicalComplex (.up ℤ)).obj K)) :
    HomologicalComplex.Acyclic ((G.mapHomologicalComplex (.up ℤ)).obj K) :=
  fun i => lift_exact F G hz ((HomologicalComplex.shortComplexFunctor A (.up ℤ) i).obj K) (hk i)

private theorem derived_zero_iff (K : CochainComplex A ℤ) :
    IsZero (F.mapDerivedCategory.obj (DerivedCategory.Q.obj K)) ↔
      HomologicalComplex.Acyclic ((F.mapHomologicalComplex (.up ℤ)).obj K) := by
  rw [← MathlibExt.RightDerivedKInjective.isZero_Q_obj_iff]
  exact ⟨fun z => z.of_iso (F.mapDerivedCategoryFactors.app K).symm,
    fun z => z.of_iso (F.mapDerivedCategoryFactors.app K)⟩

include hz in
/- If `G` kills what `F` kills, the same holds for their derived functors. -/
theorem derived_vanishing (X : DerivedCategory A) (hx : IsZero (F.mapDerivedCategory.obj X)) :
    IsZero (G.mapDerivedCategory.obj X) := by
  let e := DerivedCategory.Q.objObjPreimageIso X
  refine IsZero.of_iso ?_ (G.mapDerivedCategory.mapIso e.symm)
  exact (derived_zero_iff G _).mpr (lift_acyclic F G hz _ ((derived_zero_iff F _).mp
    (hx.of_iso (F.mapDerivedCategory.mapIso e))))

include h in
/- If `G` inverts what `F` inverts, the derived functor of `G` kills what that of `F` kills. -/
theorem lift_derived_zero (X : DerivedCategory A) (hx : IsZero (F.mapDerivedCategory.obj X)) :
    IsZero (G.mapDerivedCategory.obj X) := derived_vanishing F G (lift_zero F G h) X hx

end Detect

end MathlibExt.CategoryTheory.OrdinaryRealization.Internal.OpenCondition
