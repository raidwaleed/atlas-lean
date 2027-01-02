/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.OrdinaryVertexCoefficientUnits
import MathlibExt.AlgebraicGeometry.TildeTestBaseChange
import MathlibExt.CategoryTheory.Iso

/-!
# The étale adjunction mate on all tests

Transport the maps of global sections along the test isomorphisms, first as maps of
abelian groups. Semilinearity along the first projection gives linearity in the
pushforward sheaf. Restriction and differential compatibility then give a cochain map
to which we apply the chosen étale adjunction.
-/

open CategoryTheory Opposite AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.ClassicalComplexesSourceModels
open MathlibExt.AlgebraicGeometry.EtaleComplexesPullbackCoherence
open MathlibExt.AlgebraicGeometry.ClassicalComplexCoefficientMaps
open MathlibExt.AlgebraicGeometry.OrdinaryVertexCoefficientUnits
open MathlibExt.AlgebraicGeometry.TildeTestBaseChange

public noncomputable section

namespace MathlibExt.AlgebraicGeometry.EtaleCoefficientTestMate

universe u

set_option backward.isDefEq.respectTransparency false

variable {O : ∀ X : Scheme.{u}, EtaleStructureSource X} (L : EtalePullbackSystem O)
  {A B : CommRingCat.{u}} {f : A ⟶ B} (J : AffineEtaleModuleSource O A)
  (J' : AffineEtaleModuleSource O B)
  {K : CochainComplex (ModuleCat.{u} A) ℤ} {K' : CochainComplex (ModuleCat.{u} B) ℤ}
  (a : ((Scheme.Modules.pullback (Spec.map f)).mapHomologicalComplex (.up ℤ)).obj
    (((tilde.functor A).mapHomologicalComplex (.up ℤ)).obj K) ⟶
      ((tilde.functor B).mapHomologicalComplex (.up ℤ)).obj K')

private def sections (M : ModuleCat.{u} A) (U : (Spec A).Etale) :
    (J.functor.obj M).val.presheaf.obj (op U) ≅
      Γ((Scheme.Modules.pullback U.hom).obj ((tilde.functor A).obj M), ⊤) :=
  (forget₂ (ModuleCat ((etaleStructurePresheaf (Spec A)).obj (op U))) AddCommGrpCat).mapIso
    ((J.testIso U).app M)

private theorem sections_map {M N : ModuleCat.{u} A} (x : M ⟶ N) (U : (Spec A).Etale) :
    (forget₂ _ AddCommGrpCat).map ((J.functor.map x).val.app (op U)) ≫ (sections J N U).hom =
      (sections J M U).hom ≫
        ((Scheme.Modules.pullback U.hom).map ((tilde.functor A).map x)).app ⊤ := by
  have h := (J.testIso U).hom.naturality x
  exact congrArg (fun b =>
    (forget₂ (ModuleCat ((etaleStructurePresheaf (Spec A)).obj (op U))) AddCommGrpCat).map b) h

private def onSections (n : ℤ) (U : (Spec A).Etale) :
    (J.functor.obj (K.X n)).val.presheaf.obj (op U) ⟶
      (J'.functor.obj (K'.X n)).val.presheaf.obj
        (op ((etaleBaseChange (Spec.map f)).obj U)) :=
  (sections J (K.X n) U).hom ≫ tildeCoefficientMapAtTest a n U ≫
    (sections J' (K'.X n) ((etaleBaseChange (Spec.map f)).obj U)).inv

/-- Transport `restriction` through the two test isomorphisms by
`Iso.conjugate_naturality`. -/
private theorem onSections_restrict (n : ℤ) {U V : (Spec A).Etale} (d : U ⟶ V) :
    (J.functor.obj (K.X n)).val.presheaf.map d.op ≫ onSections J J' a n U =
      onSections J J' a n V ≫ (J'.functor.obj (K'.X n)).val.presheaf.map
        ((etaleBaseChange (Spec.map f)).map d).op := by
  let F := etaleBaseChange (Spec.map f)
  refine (Iso.conjugate_naturality (sections J _ U) (sections J _ V)
    (sections J' _ (F.obj U)) (sections J' _ (F.obj V)) _ _ _ _ _ _
    (J.testRestriction _ d) ?_ (restriction a n d).symm).symm
  rw [Iso.comp_inv_eq, Category.assoc]
  exact ((Iso.inv_comp_eq _).mpr (J'.testRestriction _ (F.map d))).symm

/-- Transport `differential` through the test isomorphisms by `Iso.conjugate_naturality`. -/
private theorem onSections_differential (i j : ℤ) (U : (Spec A).Etale) :
    (forget₂ _ AddCommGrpCat).map ((J.functor.map (K.d i j)).val.app (op U)) ≫
        onSections J J' a j U =
      onSections J J' a i U ≫ (forget₂ _ AddCommGrpCat).map
        ((J'.functor.map (K'.d i j)).val.app (op ((etaleBaseChange (Spec.map f)).obj U))) := by
  let V := (etaleBaseChange (Spec.map f)).obj U
  refine (Iso.conjugate_naturality (sections J _ U) (sections J _ U)
    (sections J' _ V) (sections J' _ V) _ _ _ _ _ _
    (sections_map J (K.d i j) U) ?_ (differential a i j U).symm).symm
  rw [Iso.comp_inv_eq, Category.assoc]
  exact ((Iso.inv_comp_eq _).mpr (sections_map J' (K'.d i j) V)).symm

private theorem onSections_smul (n : ℤ) (U : (Spec A).Etale)
    (r : (etaleStructurePresheaf (Spec A)).obj (op U))
    (s : (J.functor.obj (K.X n)).val.obj (op U)) :
    let D := L.ringed (Spec.map f)
    onSections J J' a n U (r • s) =
      (D.ringMap.hom.app (op U)) r •
        (show (J'.functor.obj (K'.X n)).val.obj (op ((etaleBaseChange (Spec.map f)).obj U))
          from onSections J J' a n U s) := by
  let V := (etaleBaseChange (Spec.map f)).obj U
  let i := ((J.testIso U).hom.app (K.X n)).hom
  let j := ((J'.testIso V).inv.app (K'.X n)).hom
  let D := L.ringed (Spec.map f)
  change j (tildeCoefficientMapAtTest a n U (i (r • s))) =
    (D.ringMap.hom.app (op U)) r • j (tildeCoefficientMapAtTest a n U (i s))
  rw [D.ringMap_eq, i.map_smul]
  exact (congrArg j (TildeTestBaseChange.map_smul a n U r (i s))).trans (j.map_smul _ _)

private def component (n : ℤ) :
    J.functor.obj (K.X n) ⟶
      (etaleModulePushforward (L.ringed (Spec.map f))).obj (J'.functor.obj (K'.X n)) where
  val := PresheafOfModules.homMk
    { app := fun U => onSections J J' a n U.unop
      naturality := fun _ _ d => onSections_restrict J J' a n d.unop }
    (fun U r s => onSections_smul L J J' a n U.unop r s)

set_option maxHeartbeats 800000 in
-- Testwise equality unfolds both the pushforward and the comparison via global sections.
private def pushforwardMap :
    associatedEtaleComplex J K ⟶
      ((etaleModulePushforward (L.ringed (Spec.map f))).mapHomologicalComplex (.up ℤ)).obj
        (associatedEtaleComplex J' K') where
  f n := component L J J' a n
  comm' i j _ := by
    apply SheafOfModules.hom_ext
    apply (PresheafOfModules.toPresheaf _).map_injective
    apply NatTrans.ext
    funext U
    exact (onSections_differential J J' a i j U.unop).symm

/-- From a cochain map between the pulled back tilde complex over `A` and a tilde complex
over `B`, construct the étale map for the supplied affine module realizations and pullback
system. Its adjunction mate has the prescribed value on every test in every degree. -/
def etale : EtaleCoefficientMapSource L f J J' a where
  map := transpose (etalePullPushAdjunction (L.ringed (Spec.map f))) (pushforwardMap L J J' a)
  normalized n U s := by
    let adj := etalePullPushAdjunction (L.ringed (Spec.map f))
    let b := pushforwardMap L J J' a
    have h : (etaleCoefficientMate (L := L) f (transpose adj b)).f n = b.f n := by
      change 𝟙 _ ≫ adj.unit.app _ ≫ 𝟙 _ ≫ _ = _
      rw [Category.id_comp, Category.id_comp]
      exact transpose_apply adj b n
    rw [h]
    let V := (etaleBaseChange (Spec.map f)).obj U
    exact Iso.inv_hom_id_apply ((J'.testIso V).app (K'.X n))
      (tildeCoefficientMapAtTest a n U (((J.testIso U).hom.app (K.X n)).hom s))

end MathlibExt.AlgebraicGeometry.EtaleCoefficientTestMate
