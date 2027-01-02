/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Algebra.Homology.DerivedCategory.RightDerivedCochainHomotopyComparison
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import Mathlib.Algebra.Homology.DerivedCategory.Linear
import Mathlib.Algebra.Homology.Linear
import Mathlib.Algebra.Homology.ShortComplex.Linear
import Mathlib.CategoryTheory.Functor.Derived.PointwiseRightDerived
meta import Mathlib.Tactic.NormNum

/-!
# Distinct cochain and homotopy units on an unbounded complex

The two models are the identity on the derived category of rational
modules. The cochain unit is the original transport of the identity
homotopy unit. The second unit uses the same homotopy localization followed
by multiplication by two. The chosen cochain complex has a copy of the
rational module, with zero differential, in every integer degree.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace MathlibExtTest.RightDerivedCochainHomotopyDistinctUnits

abbrev C := ModuleCat.{0} ℚ
local instance distinctUnitsHasDerivedCategory : HasDerivedCategory.{1} C :=
  HasDerivedCategory.standard C

abbrev rational : C := ModuleCat.of ℚ ℚ
private abbrev F : C ⥤ C := 𝟭 C
private abbrev R : DerivedCategory C ⥤ DerivedCategory C := 𝟭 (DerivedCategory C)
private abbrev Q : CochainComplex C ℤ ⥤ DerivedCategory C := DerivedCategory.Q
private abbrev Qh : HomotopyCategory C (.up ℤ) ⥤ DerivedCategory C := DerivedCategory.Qh
private abbrev q := HomotopyCategory.quotient C (.up ℤ)

private def homotopyIdentity : F.mapHomotopyCategory (.up ℤ) ≅ 𝟭 (HomotopyCategory C (.up ℤ)) :=
  Quotient.natIsoLift (homotopic C (.up ℤ))
    (F.mapHomotopyCategoryFactors (.up ℤ) ≪≫
      Functor.isoWhiskerRight (Functor.mapHomologicalComplexIdIso C (.up ℤ)) q ≪≫
      q.leftUnitor ≪≫ q.rightUnitor.symm)

private def identityHomotopyUnit : F.mapHomotopyCategory (.up ℤ) ⋙ Qh ≅ Qh ⋙ R :=
  Functor.isoWhiskerRight homotopyIdentity Qh ≪≫ Qh.leftUnitor ≪≫ Qh.rightUnitor.symm

private def scaleTwo : R ≅ R := by
  have scalarComp (X : DerivedCategory C) (a b : ℚ) (hab : a * b = 1) :
      (a • (𝟙 X : X ⟶ X)) ≫ (b • (𝟙 X : X ⟶ X)) = 𝟙 X := by
    let f : X ⟶ X := b • 𝟙 X
    calc
      (a • (𝟙 X : X ⟶ X)) ≫ f = a • (𝟙 X ≫ f) := Linear.smul_comp X X X a (𝟙 X) f
      _ = a • f := congrArg (fun g : X ⟶ X => a • g) (Category.id_comp f)
      _ = (a * b) • (𝟙 X : X ⟶ X) := smul_smul a b (𝟙 X : X ⟶ X)
      _ = 𝟙 X := by rw [hab, one_smul]
  exact NatIso.ofComponents
    (fun X =>
      { hom := (2 : ℚ) • 𝟙 X
        inv := (1 / 2 : ℚ) • 𝟙 X
        hom_inv_id := scalarComp X 2 (1 / 2) (by norm_num)
        inv_hom_id := scalarComp X (1 / 2) 2 (by norm_num) })
    (fun f => by
      change f ≫ ((2 : ℚ) • 𝟙 _) = ((2 : ℚ) • 𝟙 _) ≫ f
      simp only [Linear.comp_smul, Linear.smul_comp, Category.comp_id, Category.id_comp])

private def scaledHomotopyUnit : F.mapHomotopyCategory (.up ℤ) ⋙ Qh ≅ Qh ⋙ R :=
  identityHomotopyUnit ≪≫ Functor.isoWhiskerLeft Qh scaleTwo

private instance :
    R.IsRightDerivedFunctor identityHomotopyUnit.hom (HomotopyCategory.quasiIso C (.up ℤ)) :=
  Functor.isRightDerivedFunctor_of_inverts (HomotopyCategory.quasiIso C (.up ℤ))
    R identityHomotopyUnit.symm

private instance :
    R.IsRightDerivedFunctor scaledHomotopyUnit.hom (HomotopyCategory.quasiIso C (.up ℤ)) :=
  Functor.isRightDerivedFunctor_of_inverts (HomotopyCategory.quasiIso C (.up ℤ))
    R scaledHomotopyUnit.symm

private def originalCochainUnit : F.mapHomologicalComplex (.up ℤ) ⋙ Q ⟶ Q ⋙ R :=
  F.cochainUnitOfHomotopy R identityHomotopyUnit.hom

private instance :
    R.IsRightDerivedFunctor originalCochainUnit (HomologicalComplex.quasiIso C (.up ℤ)) :=
  F.isRightDerivedFunctor_cochainUnitOfHomotopy R identityHomotopyUnit.hom

private def comparison : R ≅ R :=
  F.rightDerivedCochainHomotopyIso R originalCochainUnit R scaledHomotopyUnit.hom

private def K : CochainComplex C ℤ where
  X _ := rational
  d _ _ := 0
  shape _ _ _ := rfl
  d_comp_d' _ _ _ _ _ := by simp

private abbrev H := DerivedCategory.homologyFunctor C 0
private abbrev hC := HomologicalComplex.homologyFunctor C (.up ℤ) 0

private instance : H.Linear ℚ := by
  let S := HomologicalComplex.shortComplexFunctor C (.up ℤ) 0
  let _ : S.Linear ℚ := ⟨by intros; ext <;> rfl⟩
  let _ : hC.Linear ℚ :=
    Functor.linear_of_iso ℚ (HomologicalComplex.homologyFunctorIso C (.up ℤ) 0).symm
  let _ : Localization.Lifting Q (HomologicalComplex.quasiIso C (.up ℤ)) hC H :=
    ⟨DerivedCategory.homologyFunctorFactors C 0⟩
  exact (Localization.functor_linear_iff Q (HomologicalComplex.quasiIso C (.up ℤ)) ℚ hC H).mp
    inferInstance

private def reader : H.obj (Q.obj K) ≅ rational :=
  (DerivedCategory.homologyFunctorFactors C 0).app K ≪≫
    (K.isoHomologyπ (-1) 0 ((ComplexShape.up ℤ).prev_eq' (by decide)) rfl).symm ≪≫
    K.iCyclesIso 0 1 ((ComplexShape.up ℤ).next_eq' (by decide)) rfl

private theorem comparison_hom : comparison.hom.app (Q.obj K) = scaleTwo.hom.app (Q.obj K) := by
  let A := Q.obj K
  let B := Qh.obj (q.obj K)
  let p := (DerivedCategory.quotientCompQhIso C).inv.app ((F.mapHomologicalComplex (.up ℤ)).obj K)
  let s := Qh.map ((F.mapHomotopyCategoryFactors (.up ℤ)).inv.app K)
  let b := identityHomotopyUnit.hom.app (q.obj K)
  let c : B ⟶ A := (DerivedCategory.quotientCompQhIso C).hom.app K
  let ε := originalCochainUnit.app K
  let u := comparison.hom.app A
  let v : A ⟶ A := scaleTwo.hom.app A
  have hε : ε = p ≫ s ≫ b ≫ c :=
    F.cochainUnitOfHomotopy_app R identityHomotopyUnit.hom K
  have hβ : (F.cochainUnitOfHomotopy R scaledHomotopyUnit.hom).app K =
      p ≫ s ≫ (b ≫ scaleTwo.hom.app B) ≫ c :=
    F.cochainUnitOfHomotopy_app R scaledHomotopyUnit.hom K
  have hn : scaleTwo.hom.app B ≫ c = c ≫ v := (scaleTwo.hom.naturality c).symm
  have h : ε ≫ u = (F.cochainUnitOfHomotopy R scaledHomotopyUnit.hom).app K :=
    NatTrans.congr_app (F.rightDerivedCochainHomotopyIso_unit
      R originalCochainUnit R scaledHomotopyUnit.hom) K
  let _ : IsIso ε := by
    rw [hε]
    infer_instance
  apply (cancel_epi ε).1
  calc
    ε ≫ u = _ := h
    _ = p ≫ s ≫ (b ≫ scaleTwo.hom.app B) ≫ c := hβ
    _ = p ≫ s ≫ b ≫ (scaleTwo.hom.app B ≫ c) :=
      congrArg (fun k => p ≫ s ≫ k) (Category.assoc _ _ _)
    _ = p ≫ s ≫ b ≫ (c ≫ v) := congrArg (fun k => p ≫ s ≫ b ≫ k) hn
    _ = (p ≫ s ≫ b ≫ c) ≫ v := by simp only [Category.assoc]
    _ = ε ≫ v := congrArg (fun k => k ≫ v) hε.symm

private theorem comparison_inv : comparison.inv.app (Q.obj K) = scaleTwo.inv.app (Q.obj K) :=
  (Iso.inv_eq_inv (comparison.app (Q.obj K)) (scaleTwo.app (Q.obj K))).2 comparison_hom

/-- Read the actual forward comparison in the native degree-zero coordinates. -/
def forwardReadout : rational ⟶ rational :=
  reader.inv ≫ H.map (comparison.hom.app (Q.obj K)) ≫ reader.hom

/-- Read the actual inverse comparison in the same coordinates. -/
def inverseReadout : rational ⟶ rational :=
  reader.inv ≫ H.map (comparison.inv.app (Q.obj K)) ≫ reader.hom

private theorem scalar_readout (f : Q.obj K ⟶ Q.obj K) (a : ℚ)
    (hf : f = a • 𝟙 (Q.obj K)) :
    (ModuleCat.Hom.hom (reader.inv ≫ H.map f ≫ reader.hom)) (1 : ℚ) = a := by
  have hMap : H.map f = a • 𝟙 (H.obj (Q.obj K)) := by
    rw [hf, Functor.map_smul, H.map_id]
  have hReader : reader.inv ≫ H.map f ≫ reader.hom = a • 𝟙 rational := by
    rw [hMap, Linear.smul_comp, Category.id_comp, Linear.comp_smul, reader.inv_hom_id]
  let eval (g : rational ⟶ rational) : ℚ := (ModuleCat.Hom.hom g) (1 : ℚ)
  have hEval : eval (a • 𝟙 rational) = a := by
    dsimp only [eval]
    rw [ModuleCat.hom_smul, LinearMap.smul_apply, ModuleCat.hom_id, LinearMap.id_apply]
    exact mul_one a
  exact Eq.trans (congrArg eval hReader) hEval

/-- The two units differ in the actual forward map on zeroth cohomology. -/
theorem forwardReadout_one :
    (ModuleCat.Hom.hom forwardReadout) (1 : ℚ) = (2 : ℚ) :=
  scalar_readout _ _ comparison_hom

/-- The inverse comparison has the reciprocal value on the same class. -/
theorem inverseReadout_one :
    (ModuleCat.Hom.hom inverseReadout) (1 : ℚ) = (1 / 2 : ℚ) :=
  scalar_readout _ _ comparison_inv

end MathlibExtTest.RightDerivedCochainHomotopyDistinctUnits
