/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.DerivedCategory.MapDerivedCategoryCompOfIso
public import MathlibExt.Algebra.Homology.DerivedCategory.MapDerivedCategoryShiftedHom

/-! # Cochain comparisons for the shifted étale reader -/

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry.Scheme.SmallEtaleDerivedSections.ShiftedReaderRestriction

universe w₁ w₂ w₃

variable {C D E : Type*} [Category* C] [Abelian C] [Category* D] [Abelian D]
  [Category* E] [Abelian E]
  (F : C ⥤ D) (G : D ⥤ E) (H : C ⥤ E)
  [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  [H.Additive] [PreservesFiniteLimits H] [PreservesFiniteColimits H]

attribute [local instance] CategoryTheory.Limits.comp_preservesFiniteLimits
  CategoryTheory.Limits.comp_preservesFiniteColimits

/-- Taking the inverse interchanges the order of the two exact-derived comparisons. -/
public theorem compositionComparison_inv_eq_hom
    [HasDerivedCategory.{w₁} C] [HasDerivedCategory.{w₂} D] [HasDerivedCategory.{w₃} E]
    (e : F ⋙ G ≅ H) :
    (Functor.mapDerivedCategoryCompIsoOfCompIso e).inv =
      (Functor.mapDerivedCategoryIsoComp F G H e).hom := by
  change (DerivedCategory.Comparisons.mapDerivedCategoryIsoOfNatIso (F ⋙ G) H e).inv ≫
      (DerivedCategory.Comparisons.mapDerivedCategoryCompIso F G).hom =
    (DerivedCategory.Comparisons.mapDerivedCategoryIsoOfNatIso H (F ⋙ G) e.symm).hom ≫
      (DerivedCategory.Comparisons.mapDerivedCategoryCompIso F G).hom
  rfl

/-- The comparison on the degree-zero single agrees with the inverse of the
cochain composition comparison. -/
public theorem singleCochainComparison_comp (e : F ⋙ G ≅ H) (Z : C) :
    ((HomologicalComplex.single E (.up ℤ) 0).map (e.inv.app Z) ≫
      (G.mapCochainComplexSingleFunctor 0).inv.app (F.obj Z)) ≫
        (G.mapHomologicalComplex (.up ℤ)).map ((F.mapCochainComplexSingleFunctor 0).inv.app Z) =
    (H.mapCochainComplexSingleFunctor 0).inv.app Z ≫
      (Functor.mapHomologicalComplexCompIso e (.up ℤ)).inv.app
        ((HomologicalComplex.single C (.up ℤ) 0).obj Z) := by
  let I := HomologicalComplex.singleMapHomologicalComplex H (.up ℤ) 0
  let J := HomologicalComplex.singleMapHomologicalComplex (F ⋙ G) (.up ℤ) 0
  let A := (HomologicalComplex.single C (.up ℤ) 0).obj Z
  let k := (HomologicalComplex.single E (.up ℤ) 0).map (e.inv.app Z)
  let b := (G.mapCochainComplexSingleFunctor 0).inv.app (F.obj Z)
  let g := (G.mapHomologicalComplex (.up ℤ)).map ((F.mapCochainComplexSingleFunctor 0).inv.app Z)
  let n := (NatTrans.mapHomologicalComplex e.inv (.up ℤ)).app A
  have hJ : J.inv.app Z = b ≫ g :=
    HomologicalComplex.singleMapHomologicalComplex_comp_inv_app F G (.up ℤ) 0 Z
  have hn : n = I.hom.app Z ≫ k ≫ J.inv.app Z :=
    HomologicalComplex.natTransMapHomologicalComplex_app_single_obj e.inv (.up ℤ) 0 Z
  have hl : (k ≫ b) ≫ g = k ≫ J.inv.app Z :=
    (Category.assoc k b g).trans (congrArg (fun m => k ≫ m) hJ.symm)
  have hr : I.inv.app Z ≫ n = k ≫ J.inv.app Z :=
    (congrArg (fun m => I.inv.app Z ≫ m) hn).trans
      (Iso.inv_hom_id_app_assoc I Z (k ≫ J.inv.app Z))
  exact hl.trans hr.symm

/-- Localization carries a compatible cochain source square to the
corresponding source square for the derived functors. -/
public theorem localizedSourceComparison
    [HasDerivedCategory.{w₁} C] [HasDerivedCategory.{w₂} D] [HasDerivedCategory.{w₃} E]
    (e : F ⋙ G ≅ H) (A : CochainComplex C ℤ) (U : CochainComplex D ℤ)
    (V : CochainComplex E ℤ) (q : V ⟶ (G.mapHomologicalComplex (.up ℤ)).obj U)
    (α : DerivedCategory.Q.obj U ⟶ F.mapDerivedCategory.obj (DerivedCategory.Q.obj A))
    (β : DerivedCategory.Q.obj V ⟶ H.mapDerivedCategory.obj (DerivedCategory.Q.obj A))
    (s : U ⟶ (F.mapHomologicalComplex (.up ℤ)).obj A)
    (t : V ⟶ (H.mapHomologicalComplex (.up ℤ)).obj A)
    (hα : α ≫ F.mapDerivedCategoryFactors.hom.app A = DerivedCategory.Q.map s)
    (hβ : β ≫ H.mapDerivedCategoryFactors.hom.app A = DerivedCategory.Q.map t)
    (hq : q ≫ (G.mapHomologicalComplex (.up ℤ)).map s =
      t ≫ (Functor.mapHomologicalComplexCompIso e (.up ℤ)).inv.app A) :
    β ≫ (Functor.mapDerivedCategoryIsoComp F G H e).hom.app (DerivedCategory.Q.obj A) =
      (DerivedCategory.Q.map q ≫ G.mapDerivedCategoryFactors.inv.app U) ≫
        G.mapDerivedCategory.map α := by
  let QD : CochainComplex D ℤ ⥤ DerivedCategory D := DerivedCategory.Q
  let QE : CochainComplex E ℤ ⥤ DerivedCategory E := DerivedCategory.Q
  let U' : CochainComplex D ℤ := (F.mapHomologicalComplex (.up ℤ)).obj A
  let Gc := G.mapHomologicalComplex (.up ℤ)
  let Gd := G.mapDerivedCategory
  let R := G.mapDerivedCategoryFactors
  let a := F.mapDerivedCategoryFactors.hom.app A
  let T := Gd.map a ≫ R.hom.app U'
  let d := (Functor.mapDerivedCategoryIsoComp F G H e).hom.app (DerivedCategory.Q.obj A)
  let η := (Functor.mapHomologicalComplexCompIso e (.up ℤ)).inv.app A
  have hd : d ≫ T = H.mapDerivedCategoryFactors.hom.app A ≫ QE.map η :=
    Functor.mapDerivedCategoryIsoComp_hom_app_Q F G H e A
  have hl : (β ≫ d) ≫ T = QE.map (t ≫ η) := by
    calc
      _ = β ≫ (d ≫ T) := Category.assoc _ _ _
      _ = (β ≫ H.mapDerivedCategoryFactors.hom.app A) ≫ QE.map η :=
        (congrArg (fun m => β ≫ m) hd).trans (Category.assoc _ _ _).symm
      _ = QE.map t ≫ QE.map η := congrArg (fun m => m ≫ QE.map η) hβ
      _ = _ := (QE.map_comp t η).symm
  have hnat : Gd.map (QD.map s) ≫ R.hom.app U' = R.hom.app U ≫ QE.map (Gc.map s) :=
    R.hom.naturality s
  have hg : Gd.map α ≫ T = R.hom.app U ≫ QE.map (Gc.map s) := by
    have hh : Gd.map α ≫ Gd.map a = Gd.map (QD.map s) :=
      (Gd.map_comp α a).symm.trans
        (congrArg (fun m : QD.obj U ⟶ QD.obj U' => Gd.map m) hα)
    exact (Category.assoc _ _ _).symm.trans ((congrArg (fun m => m ≫ R.hom.app U') hh).trans hnat)
  have hr : ((QE.map q ≫ R.inv.app U) ≫ Gd.map α) ≫ T = QE.map (q ≫ Gc.map s) := by
    calc
      _ = (QE.map q ≫ R.inv.app U) ≫ (Gd.map α ≫ T) := Category.assoc _ _ _
      _ = (QE.map q ≫ R.inv.app U) ≫ (R.hom.app U ≫ QE.map (Gc.map s)) :=
        congrArg (fun m => (QE.map q ≫ R.inv.app U) ≫ m) hg
      _ = QE.map q ≫ QE.map (Gc.map s) :=
        (Category.assoc _ _ _).trans
          (congrArg (fun m => QE.map q ≫ m) (Iso.inv_hom_id_app_assoc R U (QE.map (Gc.map s))))
      _ = _ := (QE.map_comp q (Gc.map s)).symm
  letI : IsIso T := inferInstanceAs (IsIso (G.mapDerivedCategory.map
    (F.mapDerivedCategoryFactors.hom.app A) ≫
      G.mapDerivedCategoryFactors.hom.app ((F.mapHomologicalComplex (.up ℤ)).obj A)))
  apply (cancel_mono T).mp
  exact hl.trans ((congrArg (fun m : V ⟶ Gc.obj U' => QE.map m) hq.symm).trans hr.symm)

end AlgebraicGeometry.Scheme.SmallEtaleDerivedSections.ShiftedReaderRestriction
