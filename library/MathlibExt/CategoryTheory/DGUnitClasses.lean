/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.DGFrameFillers

/-!
# Unit classes in a DG category quasi-equivalent to the unit DG category

Let `ε : B ⟶ T` be a quasi-equivalence to a DG category with a unit structure. Between two objects
of `B` there is exactly one homotopy class of closed morphisms with augmentation one, the unit class
`DGUnitStructure.unitClass`. Unit classes are invertible, compose to unit classes, and are preserved
by DG functors over `T`. In particular a DG functor `F : B ⥤ D` provides canonical isomorphisms
`DGUnitStructure.valueIso` between its values in the homotopy category of `D`.
-/

set_option backward.isDefEq.respectTransparency false

@[expose] public noncomputable section

open CategoryTheory HomologicalComplex

namespace MathlibExt.DGSource.DGUnitStructure

open MathlibExt.CategoryTheory.DGModelContracts
open DGHomotopyCategory

universe u w

variable {k : Type u} [CommRing k] {B C T : DGCat k} (U : DGUnitStructure k T) (ε : B ⟶ T)
  (hε : EnrichedFunctor.IsQuasiEquivalence ε)

/-- The homotopy class of closed morphisms of augmentation one. -/
def unitClass (v w : B) : of k v ⟶ of k w :=
  homOf k (U.exists_closed_coord_eq_one ε hε v w).choose
    ((mem_dgCycles k).2 (U.exists_closed_coord_eq_one ε hε v w).choose_spec.1)

/-- The class of a closed morphism is the multiple of the unit class given by the augmentation. -/
theorem homOf_eq_smul_unitClass {v w : B} (b : DGHom k 0 v w) (hb : b ∈ dgCycles k v w) :
    homOf k b hb = U.coord (EnrichedFunctor.dgMap ε 0 b) • U.unitClass ε hε v w := by
  have hz := (U.exists_closed_coord_eq_one ε hε v w).choose_spec
  rw [unitClass, ← homOf_smul, homOf_eq_iff, mem_dgBoundaries]
  obtain ⟨a, -, ha⟩ := U.exists_primitive ε hε (n := 0) (m := -1) (by norm_num)
    (b - U.coord (EnrichedFunctor.dgMap ε 0 b) •
      (U.exists_closed_coord_eq_one ε hε v w).choose)
    (by rw [map_sub, map_smul, hz.1, (mem_dgCycles k).1 hb, smul_zero, sub_zero])
    (U.coord.injective (by
      rw [map_sub, map_smul, map_sub, map_smul, hz.2, smul_eq_mul, mul_one, sub_self, map_zero]))
  exact ⟨a, ha⟩

/-- Closed morphisms of augmentation one represent the unit class. -/
theorem homOf_eq_unitClass {v w : B} (b : DGHom k 0 v w) (hb : b ∈ dgCycles k v w)
    (hb' : U.coord (EnrichedFunctor.dgMap ε 0 b) = 1) :
    homOf k b hb = U.unitClass ε hε v w := by
  rw [U.homOf_eq_smul_unitClass ε hε b hb, hb', one_smul]

/-- The unit class from an object to itself is its identity in the homotopy category. -/
theorem unitClass_self (v : B) : U.unitClass ε hε v v = 𝟙 (of k v) := by
  rw [← homOf_dgId]
  refine (U.homOf_eq_unitClass ε hε _ _ ?_).symm
  rw [EnrichedFunctor.dgMap_dgId, U.coord_dgId]

/-- Two successive unit classes compose to the unit class between the outer objects. -/
@[reassoc (attr := simp)]
theorem unitClass_comp (v w z : B) :
    U.unitClass ε hε v w ≫ U.unitClass ε hε w z = U.unitClass ε hε v z := by
  have h₁ := (U.exists_closed_coord_eq_one ε hε v w).choose_spec
  have h₂ := (U.exists_closed_coord_eq_one ε hε w z).choose_spec
  rw [unitClass, unitClass, homOf_comp]
  refine U.homOf_eq_unitClass ε hε _ _ ?_
  rw [dgCompZero_def, EnrichedFunctor.dgMap_dgComp, U.coord_dgComp, h₁.2, h₂.2, one_mul]

/-- Let `p : C ⟶ B` be a DG functor such that `p ≫ ε` is a quasi-equivalence to the unit DG
category. Then `p` preserves unit classes. -/
theorem map_unitClass (p : C ⟶ B) (hp : EnrichedFunctor.IsQuasiEquivalence (p ≫ ε)) (v w : C) :
    (EnrichedFunctor.mapDGHomotopyCategory p).map (U.unitClass (p ≫ ε) hp v w) =
      U.unitClass ε hε (p.obj v) (p.obj w) := by
  have h := (U.exists_closed_coord_eq_one (p ≫ ε) hp v w).choose_spec
  rw [unitClass, EnrichedFunctor.mapDGHomotopyCategory_map_homOf]
  refine U.homOf_eq_unitClass ε hε _ _ (Eq.trans ?_ h.2)
  exact congrArg _ (EnrichedFunctor.comp_dgMap _ _ _).symm

variable {D : Type w} [DGCategory k D]
  (F : EnrichedFunctor (CochainComplex (ModuleCat.{u} k) ℤ) B D)

/-- The canonical isomorphism between two values of a DG functor on a DG category quasi-equivalent
to the unit DG category. -/
def valueIso (v w : B) : of k (F.obj v) ≅ of k (F.obj w) where
  hom := F.mapDGHomotopyCategory.map (U.unitClass ε hε v w)
  inv := F.mapDGHomotopyCategory.map (U.unitClass ε hε w v)
  hom_inv_id := by
    refine (F.mapDGHomotopyCategory.map_comp _ _).symm.trans ?_
    rw [unitClass_comp, unitClass_self]
    exact F.mapDGHomotopyCategory.map_id _
  inv_hom_id := by
    refine (F.mapDGHomotopyCategory.map_comp _ _).symm.trans ?_
    rw [unitClass_comp, unitClass_self]
    exact F.mapDGHomotopyCategory.map_id _

/-- The comparison isomorphism from a value to itself is the identity. -/
theorem valueIso_self (v : B) : U.valueIso ε hε F v v = Iso.refl _ := by
  ext
  refine (congrArg _ (U.unitClass_self ε hε v)).trans ?_
  exact F.mapDGHomotopyCategory.map_id _

/-- The forward comparison maps compose through any intermediate value. -/
@[reassoc]
theorem valueIso_hom_comp (v w z : B) :
    (U.valueIso ε hε F v w).hom ≫ (U.valueIso ε hε F w z).hom = (U.valueIso ε hε F v z).hom :=
  (F.mapDGHomotopyCategory.map_comp _ _).symm.trans (congrArg _ (U.unitClass_comp ε hε v w z))

/-- Composing two comparison isomorphisms gives the direct comparison of the outer values. -/
theorem valueIso_trans (v w z : B) :
    U.valueIso ε hε F v w ≪≫ U.valueIso ε hε F w z = U.valueIso ε hε F v z :=
  Iso.ext (U.valueIso_hom_comp ε hε F v w z)

/-- The canonical isomorphism is represented by closed morphisms of augmentation one. -/
theorem valueIso_hom_eq {v w : B} (b : DGHom k 0 v w) (hb : dgDifferential k 0 b = 0)
    (hb' : U.coord (EnrichedFunctor.dgMap ε 0 b) = 1) :
    (U.valueIso ε hε F v w).hom =
      homOf k (F.dgMap 0 b) ((mem_dgCycles k).2 (F.dgDifferential_dgMap_eq_zero hb)) := by
  refine (congrArg F.mapDGHomotopyCategory.map
    (U.homOf_eq_unitClass ε hε b ((mem_dgCycles k).2 hb) hb').symm).trans ?_
  exact F.mapDGHomotopyCategory_map_homOf b _

/-- The canonical isomorphisms of a DG functor form a natural family. -/
theorem valueIso_isNaturalFamily (v : B) :
    DGFrameFillers.IsNaturalFamily U ε F fun w ↦ (U.valueIso ε hε F v w).hom := by
  intro w w' b hb
  have h : homOf k (F.dgMap 0 b) ((mem_dgCycles k).2 (F.dgDifferential_dgMap_eq_zero hb)) =
      U.coord (EnrichedFunctor.dgMap ε 0 b) • (U.valueIso ε hε F w w').hom := by
    refine (F.mapDGHomotopyCategory_map_homOf b ((mem_dgCycles k).2 hb)).symm.trans ?_
    rw [U.homOf_eq_smul_unitClass ε hε b]
    exact F.mapDGHomotopyCategory.map_smul _ _
  rw [h, Linear.comp_smul, valueIso_hom_comp]

/-- Let `p : C ⟶ B` be a DG functor such that `p ≫ ε` is a quasi-equivalence to the unit DG
category. Then the isomorphism between the values of `F` after `p` at `v` and `w` is the one
between the values of `F` at `p v` and `p w`. -/
theorem valueIso_comp (p : C ⟶ B) (hp : EnrichedFunctor.IsQuasiEquivalence (p ≫ ε)) (v w : C) :
    U.valueIso (p ≫ ε) hp (EnrichedFunctor.comp _ p F) v w =
      U.valueIso ε hε F (p.obj v) (p.obj w) := by
  ext
  obtain ⟨b, hb, hb'⟩ := U.exists_closed_coord_eq_one (p ≫ ε) hp v w
  refine (U.valueIso_hom_eq (p ≫ ε) hp _ b hb hb').trans (Eq.trans ?_
    (U.valueIso_hom_eq ε hε F (EnrichedFunctor.dgMap p 0 b)
      (EnrichedFunctor.dgDifferential_dgMap_eq_zero p hb)
      ((congrArg _ (EnrichedFunctor.comp_dgMap _ _ _).symm).trans hb')).symm)
  congr 1
  exact EnrichedFunctor.comp_dgMap _ _ _

/-- Transport of the canonical isomorphisms along equalities of objects. -/
theorem valueIso_heq {v v' w w' : B} (hv : v = v') (hw : w = w') :
    U.valueIso ε hε F v w ≍ U.valueIso ε hε F v' w' := by
  subst hv hw
  rfl

/-- Change of the source of a canonical isomorphism along an equality of objects. -/
theorem valueIso_hom_eqToHom {v v' : B} (h : v = v') (w : B) :
    (U.valueIso ε hε F v w).hom =
      eqToHom (congrArg (fun z ↦ of k (F.obj z)) h) ≫ (U.valueIso ε hε F v' w).hom := by
  subst h
  exact (Category.id_comp _).symm

variable {ε F} in
/-- A natural family is compatible with the canonical isomorphisms. -/
theorem _root_.MathlibExt.DGSource.DGFrameFillers.IsNaturalFamily.comp_valueIso {x₀ : D}
    {κ : ∀ w : B, of k x₀ ⟶ of k (F.obj w)} (h : DGFrameFillers.IsNaturalFamily U ε F κ)
    (v w : B) : κ v ≫ (U.valueIso ε hε F v w).hom = κ w := by
  obtain ⟨b, hb, hb'⟩ := U.exists_closed_coord_eq_one ε hε v w
  rw [U.valueIso_hom_eq ε hε F b hb hb', h b hb, hb', one_smul]

end MathlibExt.DGSource.DGUnitStructure
