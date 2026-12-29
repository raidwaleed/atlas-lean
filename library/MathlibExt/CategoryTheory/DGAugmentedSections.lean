/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.DGPathSections

/-!
# DG categories quasi-equivalent to the unit DG category

A unit structure on a DG category `T` identifies all its Hom complexes with the unit complex. We
show that, if `T` has an object, a cofibrant DG category with a quasi-equivalence to `T` has a
section of every liftable projection
(`DGUnitStructure.exists_section_of_isQuasiEquivalence`). The proof contracts the DG category onto
one of its objects and lifts the contraction.
-/

set_option backward.isDefEq.respectTransparency false

@[expose] public noncomputable section

open CategoryTheory HomologicalComplex Limits

namespace MathlibExt.DGSource

open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.CosimplicialDGMappingModels
open MathlibExt.CategoryTheory.DGFibrations

universe u u' w

/-- A DG category all of whose Hom complexes are the unit complex: a coordinate in the base ring
on degree-zero morphisms, compatible with units and composition, and no other morphisms. -/
structure DGUnitStructure (k : Type u) [CommRing k] (T : Type u') [DGCategory k T] where
  /-- The coordinate of a degree-zero morphism. -/
  coord {s t : T} : DGHom k 0 s t ≃ₗ[k] k
  coord_dgId (t : T) : coord (dgId k t) = 1
  coord_dgComp {s t r : T} (f : DGHom k 0 s t) (g : DGHom k 0 t r) :
    coord (dgComp k f g (add_zero 0)) = coord f * coord g
  eq_zero {s t : T} {n : ℤ} (hn : n ≠ 0) (f : DGHom k n s t) : f = 0

namespace DGUnitStructure

section Point

variable {k : Type u} [CommRing k] {T : Type u'} [DGCategory k T] (U : DGUnitStructure k T)
  {E : Type w} [DGCategory k E]

/-- The action on homogeneous morphisms of the DG functor selecting an object. -/
def pointMap (x : E) {s t : T} (n : ℤ) : DGHom k n s t →ₗ[k] DGHom k n x x :=
  if h : n = 0 then
    (LinearMap.toSpanSingleton k (DGHom k n x x) (castDeg k h.symm (dgId k x))) ∘ₗ
      U.coord.toLinearMap ∘ₗ castDeg k h
  else 0

/-- In degree zero the point map multiplies the identity by the coordinate of the input. -/
theorem pointMap_zero (x : E) {s t : T} (f : DGHom k 0 s t) :
    U.pointMap x 0 f = U.coord f • dgId k x := by
  simp [pointMap]

private theorem pointMap_of_ne (x : E) {s t : T} {n : ℤ} (hn : n ≠ 0) (f : DGHom k n s t) :
    U.pointMap x n f = 0 := by
  rw [U.eq_zero hn f, map_zero]

/-- The point map commutes with the differential. -/
theorem pointMap_d (x : E) {s t : T} (n : ℤ) (f : DGHom k n s t) :
    U.pointMap x (n + 1) (dgDifferential k n f) = dgDifferential k n (U.pointMap x n f) := by
  by_cases hn : n = 0
  · subst hn
    rw [U.pointMap_of_ne x (by norm_num), pointMap_zero, map_smul, dgDifferential_dgId, smul_zero]
  · rw [U.eq_zero hn f, map_zero, map_zero, map_zero, map_zero]

/-- The point map preserves composition of homogeneous morphisms. -/
theorem pointMap_dgComp (x : E) {s t r : T} {p q n : ℤ} (f : DGHom k p s t) (g : DGHom k q t r)
    (e : p + q = n) : U.pointMap x n (dgComp k f g e) =
      dgComp k (U.pointMap x p f) (U.pointMap x q g) e := by
  by_cases hp : p = 0
  · by_cases hq : q = 0
    · subst hp hq
      obtain rfl : n = 0 := by omega
      rw [pointMap_zero, pointMap_zero, pointMap_zero, U.coord_dgComp, smul_dgComp, dgComp_smul,
        dgId_dgComp, smul_smul]
    · rw [U.eq_zero hq g, dgComp_zero, map_zero, map_zero, dgComp_zero]
  · rw [U.eq_zero hp f, zero_dgComp, map_zero, map_zero, zero_dgComp]

/-- The DG functor from the unit DG category selecting an object. -/
def point (x : E) : EnrichedFunctor (CochainComplex (ModuleCat.{u} k) ℤ) T E :=
  EnrichedFunctor.ofDGMap (fun _ ↦ x) (U.pointMap x) (U.pointMap_d x)
    (fun t ↦ by rw [pointMap_zero, U.coord_dgId, one_smul]) (U.pointMap_dgComp x)

@[simp]
private theorem point_obj (x : E) (t : T) : (U.point x).obj t = x := rfl

/-- The point functor acts on homogeneous morphisms by the point map. -/
theorem point_dgMap (x : E) {s t : T} {n : ℤ} (f : DGHom k n s t) :
    (U.point x).dgMap n f = U.pointMap x n f :=
  EnrichedFunctor.dgMap_ofDGMap (fun _ ↦ x) (U.pointMap x) (U.pointMap_d x)
    (fun t ↦ by rw [pointMap_zero, U.coord_dgId, one_smul]) (U.pointMap_dgComp x) n f

end Point

section Augmented

variable {k : Type u} [CommRing k] {E : Type w} [DGCategory k E]
  {B C : DGCat k} {T : DGCat k} (U : DGUnitStructure k T) (ε : B ⟶ T)

/-- The composite of the augmentation with the DG functor selecting an object. -/
theorem comp_point_dgMap (r : E) {x y : B} {n : ℤ} (b : DGHom k n x y) :
    EnrichedFunctor.dgMap (EnrichedFunctor.comp (CochainComplex (ModuleCat.{u} k) ℤ) ε (U.point r))
      n b = U.pointMap r n (EnrichedFunctor.dgMap ε n b) :=
  (EnrichedFunctor.comp_dgMap _ _ _).trans (U.point_dgMap r _)

/-- The augmentation kills the naturality defect of two arrows whose augmented coordinates
are both one. -/
theorem augmentation_defect {r x y : B} {ψ : DGHom k 0 r x} {ψ' : DGHom k 0 r y}
    (hψ : U.coord (EnrichedFunctor.dgMap ε 0 ψ) = 1)
    (hψ' : U.coord (EnrichedFunctor.dgMap ε 0 ψ') = 1) {n m : ℤ} (e : n + 0 = m) (e' : 0 + n = m)
    (b : DGHom k n x y) :
    EnrichedFunctor.dgMap ε m (dgComp k (U.pointMap r n (EnrichedFunctor.dgMap ε n b)) ψ' e -
      dgComp k ψ b e') = 0 := by
  by_cases hm : m = 0
  · subst hm
    obtain rfl : n = 0 := by omega
    apply U.coord.injective
    rw [map_sub, map_sub, EnrichedFunctor.dgMap_dgComp, EnrichedFunctor.dgMap_dgComp,
      U.coord_dgComp, U.coord_dgComp, hψ, hψ', pointMap_zero, map_smul, map_smul,
      EnrichedFunctor.dgMap_dgId, U.coord_dgId, map_zero]
    simp
  · exact U.eq_zero hm _

/-- The homotopies from the constant DG functor at `r` to the identity of an augmented DG
category, whose components have augmentation one. -/
def toPoint (r : B) : DGPathData k B B where
  F := EnrichedFunctor.comp _ ε (U.point r)
  G := EnrichedFunctor.id _ _
  sub _ y n := LinearMap.ker (EnrichedFunctor.dgMap ε (X := r) (Y := y) n)
  sub_d {x y} i j h hh := by
    refine (EnrichedFunctor.dgMap_d ε (X := r) (Y := y) i j h).trans ?_
    rw [show EnrichedFunctor.dgMap ε (X := r) (Y := y) i h = 0 from hh, map_zero]
  sub_left {x y z p q n} e b h hh :=
    (EnrichedFunctor.dgMap_dgComp ε (X := r) (Y := r) (Z := z) _ h e).trans
      ((congrArg (fun t ↦ dgComp k _ t e) hh).trans (dgComp_zero k _ e))
  sub_right {x y z p q n} e h hh b :=
    (EnrichedFunctor.dgMap_dgComp ε (X := r) (Y := y) (Z := z) h _ e).trans
      ((congrArg (fun t ↦ dgComp k t _ e) hh).trans (zero_dgComp k _ e))
  Good x ψ := dgDifferential k 0 ψ = 0 ∧
    U.coord (EnrichedFunctor.dgMap ε (X := r) (Y := x) 0 ψ) = 1
  closed h := h.1
  defect {x y ψ ψ'} hψ hψ' n m e e' b := by
    rw [comp_point_dgMap, EnrichedFunctor.id_dgMap]
    exact U.augmentation_defect ε hψ.2 hψ'.2 e e' b

private theorem toPoint_F_dgMap (r : B) {x y : B} {n : ℤ} (b : DGHom k n x y) :
    (U.toPoint ε r).F.dgMap n b = U.pointMap r n (EnrichedFunctor.dgMap ε n b) :=
  U.comp_point_dgMap ε r b

private theorem toPoint_G_dgMap (r : B) {x y : B} {n : ℤ} (b : DGHom k n x y) :
    (U.toPoint ε r).G.dgMap n b = b := EnrichedFunctor.id_dgMap _

end Augmented

section Contraction

variable {k : Type u} [CommRing k] {B C : DGCat k} {T : DGCat k} (U : DGUnitStructure k T)
  (ε : B ⟶ T) (p : C ⟶ B)

/-- A DG functor over the unit DG category acts on homotopies out of a constant DG functor. -/
def toPointMapObj (r : C) (X : (U.toPoint (p ≫ ε) r).Obj) : (U.toPoint ε (p.obj r)).Obj where
  base := p.obj X.base
  path := EnrichedFunctor.dgMap p (X := r) (Y := X.base) 0 X.path
  good := ⟨EnrichedFunctor.dgDifferential_dgMap_eq_zero p X.good.1,
    (congrArg _ (EnrichedFunctor.comp_dgMap _ _ _)).symm.trans X.good.2⟩

/-- The action on homogeneous morphisms. -/
def toPointMapHom (r : C) {X Y : (U.toPoint (p ≫ ε) r).Obj} (n : ℤ) :
    DGHom k n X Y →ₗ[k] DGHom k n (U.toPointMapObj ε p r X) (U.toPointMapObj ε p r Y) where
  toFun f := DGPathData.homMk _ _ (EnrichedFunctor.dgMap p n (DGPathData.fst f))
    (EnrichedFunctor.dgMap p (X := r) (Y := Y.base) (n - 1) (DGPathData.snd f))
    ((EnrichedFunctor.comp_dgMap _ _ _).symm.trans (DGPathData.snd_mem f))
  map_add' f g := DGPathData.hom_ext
    (by simp only [map_add, DGPathData.fst_homMk]) (by simp only [map_add, DGPathData.snd_homMk])
  map_smul' c f := DGPathData.hom_ext
    (by simp only [map_smul, DGPathData.fst_homMk, RingHom.id_apply])
    (by simp only [map_smul, DGPathData.snd_homMk, RingHom.id_apply])

@[simp]
private theorem fst_toPointMapHom (r : C) {X Y : (U.toPoint (p ≫ ε) r).Obj}
    {n : ℤ} (f : DGHom k n X Y) :
    DGPathData.fst (U.toPointMapHom ε p r n f) =
      EnrichedFunctor.dgMap p n (DGPathData.fst f) := rfl

@[simp]
private theorem snd_toPointMapHom (r : C) {X Y : (U.toPoint (p ≫ ε) r).Obj}
    {n : ℤ} (f : DGHom k n X Y) :
    DGPathData.snd (U.toPointMapHom ε p r n f) =
      EnrichedFunctor.dgMap p (X := r) (Y := Y.base) (n - 1) (DGPathData.snd f) := rfl

private theorem dgMap_pointMap (r : C) {x y : C} {n : ℤ} (b : DGHom k n x y) :
    EnrichedFunctor.dgMap p n (U.pointMap r n (EnrichedFunctor.dgMap (p ≫ ε) n b)) =
      U.pointMap (p.obj r) n (EnrichedFunctor.dgMap ε n (EnrichedFunctor.dgMap p n b)) := by
  rw [show EnrichedFunctor.dgMap (p ≫ ε) n b =
    EnrichedFunctor.dgMap ε n (EnrichedFunctor.dgMap p n b) from EnrichedFunctor.comp_dgMap _ _ _]
  by_cases hn : n = 0
  · subst hn
    rw [pointMap_zero, pointMap_zero, map_smul, EnrichedFunctor.dgMap_dgId]
    rfl
  · rw [U.pointMap_of_ne _ hn, U.pointMap_of_ne _ hn, map_zero]

/-- The induced map on morphisms of paths from a point commutes with the differential. -/
theorem toPointMapHom_d (r : C) {X Y : (U.toPoint (p ≫ ε) r).Obj} (n : ℤ) (f : DGHom k n X Y) :
    U.toPointMapHom ε p r (n + 1) (dgDifferential k n f) =
      dgDifferential k n (U.toPointMapHom ε p r n f) := by
  refine DGPathData.hom_ext ?_ ?_
  · rw [fst_toPointMapHom, DGPathData.fst_d, DGPathData.fst_d, fst_toPointMapHom,
      EnrichedFunctor.dgMap_dgDifferential]
    rfl
  · rw [snd_toPointMapHom, DGPathData.snd_d, DGPathData.snd_d, snd_toPointMapHom,
      fst_toPointMapHom, toPoint_F_dgMap, toPoint_F_dgMap, toPoint_G_dgMap, toPoint_G_dgMap]
    exact (map_sub (EnrichedFunctor.dgMap p (X := r) (Y := Y.base) (n + 1 - 1)) _ _).trans
      (congrArg₂ (· - ·) ((map_sub _ _ _).trans (congrArg₂ (· - ·)
        ((EnrichedFunctor.dgMap_dgComp p _ _ _).trans
          (congrArg (fun t ↦ dgComp k t _ _) (U.dgMap_pointMap ε p r _)))
        (EnrichedFunctor.dgMap_dgComp p _ _ _))) (EnrichedFunctor.dgMap_d p _ _ _))

/-- The induced map on morphisms of paths from a point preserves identities. -/
theorem toPointMapHom_dgId (r : C) (X : (U.toPoint (p ≫ ε) r).Obj) :
    U.toPointMapHom ε p r 0 (dgId k X) = dgId k (U.toPointMapObj ε p r X) := by
  refine DGPathData.hom_ext ?_ ?_
  · rw [fst_toPointMapHom, DGPathData.fst_dgId, DGPathData.fst_dgId, EnrichedFunctor.dgMap_dgId]
    rfl
  · rw [snd_toPointMapHom, DGPathData.snd_dgId, DGPathData.snd_dgId]
    exact map_zero _

/-- The induced map on morphisms of paths from a point preserves composition. -/
theorem toPointMapHom_dgComp (r : C) {X Y Z : (U.toPoint (p ≫ ε) r).Obj} {m q n : ℤ}
    (f : DGHom k m X Y) (g : DGHom k q Y Z) (e : m + q = n) :
    U.toPointMapHom ε p r n (dgComp k f g e) =
      dgComp k (U.toPointMapHom ε p r m f) (U.toPointMapHom ε p r q g) e := by
  refine DGPathData.hom_ext ?_ ?_
  · rw [fst_toPointMapHom, DGPathData.fst_comp, DGPathData.fst_comp, fst_toPointMapHom,
      fst_toPointMapHom, EnrichedFunctor.dgMap_dgComp]
  · rw [snd_toPointMapHom, DGPathData.snd_comp, DGPathData.snd_comp, snd_toPointMapHom,
      snd_toPointMapHom, fst_toPointMapHom, fst_toPointMapHom, toPoint_F_dgMap, toPoint_F_dgMap,
      toPoint_G_dgMap, toPoint_G_dgMap]
    exact (map_add (EnrichedFunctor.dgMap p (X := r) (Y := Z.base) (n - 1)) _ _).trans
      (congrArg₂ (· + ·) ((map_zsmul_unit _ _ _).trans (congrArg (m.negOnePow • ·)
        ((EnrichedFunctor.dgMap_dgComp p _ _ _).trans
          (congrArg (fun t ↦ dgComp k t _ _) (U.dgMap_pointMap ε p r _)))))
        (EnrichedFunctor.dgMap_dgComp p _ _ _))

/-- The DG functor induced on homotopies out of constant DG functors. -/
def toPointMap (r : C) : (U.toPoint (p ≫ ε) r).total ⟶ (U.toPoint ε (p.obj r)).total :=
  EnrichedFunctor.ofDGMap (U.toPointMapObj ε p r) (U.toPointMapHom ε p r)
    (U.toPointMapHom_d ε p r) (U.toPointMapHom_dgId ε p r) (U.toPointMapHom_dgComp ε p r)

private theorem toPointMap_dgMap (r : C) {X Y : (U.toPoint (p ≫ ε) r).Obj}
    {n : ℤ} (f : DGHom k n X Y) :
    EnrichedFunctor.dgMap (U.toPointMap ε p r) n f = U.toPointMapHom ε p r n f :=
  EnrichedFunctor.dgMap_ofDGMap (U.toPointMapObj ε p r) (U.toPointMapHom ε p r)
    (U.toPointMapHom_d ε p r) (U.toPointMapHom_dgId ε p r) (U.toPointMapHom_dgComp ε p r) n f

private theorem toPointMap_π (r : C) :
    U.toPointMap ε p r ≫ (U.toPoint ε (p.obj r)).π = (U.toPoint (p ≫ ε) r).π ≫ p := by
  refine dgFunctor_ext (fun _ ↦ rfl) fun X Y n f ↦ heq_of_eq ?_
  refine (DGPathData.comp_π_dgMap _ (U.toPointMap ε p r) f).trans ?_
  refine (congrArg _ (U.toPointMap_dgMap ε p r f)).trans ?_
  exact ((congrArg _ ((U.toPoint (p ≫ ε) r).proj_dgMap f)).symm).trans
    (EnrichedFunctor.comp_dgMap (U.toPoint (p ≫ ε) r).π p f).symm

end Contraction

section QuasiEquivalence

variable {k : Type u} [CommRing k] {B : DGCat k} {T : DGCat k} (U : DGUnitStructure k T) (ε : B ⟶ T)
  (hε : EnrichedFunctor.IsQuasiEquivalence ε)

include hε in
/-- Between any two objects of a DG category quasi-equivalent to the unit DG category there is a
closed morphism of augmentation one. -/
theorem exists_closed_coord_eq_one (x y : B) : ∃ z : DGHom k 0 x y, dgDifferential k 0 z = 0 ∧
    U.coord (EnrichedFunctor.dgMap ε 0 z) = 1 := by
  have h0 : QuasiIsoAt (ε.map x y) 0 := (quasiIsoAt_iff_isIso_homologyMap _ _).2
    (hε.isQuasiFullyFaithful.isIso_homologyMap x y 0)
  obtain ⟨z, hz, hz'⟩ := exists_cocycle_lift_of_quasiIsoAt_zero (ε.map x y)
    (fun b ↦ ⟨0, (map_zero _).trans (U.eq_zero (by norm_num) (show DGHom k (-1) _ _ from b)).symm⟩)
    (U.coord.symm 1) (U.eq_zero (n := 1) (by norm_num) _)
  exact ⟨z, hz, by rw [EnrichedFunctor.dgMap_apply]; exact (congrArg _ hz').trans (by simp)⟩

include U hε in
private theorem dgMap_surjective (x y : B) (n : ℤ) (b : DGHom k n (ε.obj x) (ε.obj y)) :
    ∃ a : DGHom k n x y, EnrichedFunctor.dgMap ε n a = b := by
  by_cases hn : n = 0
  · subst hn
    obtain ⟨z, -, hz⟩ := U.exists_closed_coord_eq_one ε hε x y
    refine ⟨U.coord b • z, U.coord.injective ?_⟩
    rw [map_smul, map_smul, hz, smul_eq_mul, mul_one]
  · exact ⟨0, (map_zero _).trans (U.eq_zero hn b).symm⟩

include U hε in
/-- A closed morphism of augmentation zero is a coboundary of a morphism of augmentation zero. -/
theorem exists_primitive {x y : B} {n m : ℤ} (e : m + 1 = n) (a : DGHom k n x y)
    (ha : dgDifferential k n a = 0) (ha' : EnrichedFunctor.dgMap ε n a = 0) :
    ∃ a' : DGHom k m x y, EnrichedFunctor.dgMap ε m a' = 0 ∧
      ((dgHomComplex k x y).d m n).hom a' = a := by
  obtain rfl : m = n - 1 := by omega
  exact exists_primitive_of_isQuasiEquivalence ε hε (U.dgMap_surjective ε hε) a ha ha'

include hε in
/-- A closed morphism of augmentation one is a homotopy equivalence. -/
theorem isHomotopyEquiv_of_coord_eq_one {x y : B} {z : DGHom k 0 x y}
    (hz : dgDifferential k 0 z = 0) (hz' : U.coord (EnrichedFunctor.dgMap ε 0 z) = 1) :
    IsHomotopyEquiv z := by
  obtain ⟨w, hw, hw'⟩ := U.exists_closed_coord_eq_one ε hε y x
  have key {t : B} (a : DGHom k 0 t t) (ha : dgDifferential k 0 a = 0)
      (ha' : U.coord (EnrichedFunctor.dgMap ε 0 a) = 1) :
      ∃ c : DGHom k (-1) t t, a = dgId k t + ((dgHomComplex k t t).d (-1) 0).hom c := by
    obtain ⟨c, -, hc⟩ := U.exists_primitive ε hε (m := -1) (by norm_num) (a - dgId k t)
      (by rw [map_sub, ha, dgDifferential_dgId, sub_zero]) (U.coord.injective (by
        rw [map_sub, map_sub, ha', EnrichedFunctor.dgMap_dgId, U.coord_dgId, sub_self, map_zero]))
    exact ⟨c, eq_add_of_sub_eq' hc.symm⟩
  exact isHomotopyEquiv_iff.2 ⟨hz, w, hw,
    key _ (by rw [dgDifferential_dgComp, hz, hw]; simp)
      (by rw [EnrichedFunctor.dgMap_dgComp, U.coord_dgComp, hz', hw', mul_one]),
    key _ (by rw [dgDifferential_dgComp, hz, hw]; simp)
      (by rw [EnrichedFunctor.dgMap_dgComp, U.coord_dgComp, hz', hw', mul_one])⟩

include hε in
/-- The contraction of a DG category quasi-equivalent to the unit DG category onto one of its
objects is a trivial fibration. -/
theorem toPoint_isTrivialFibration (r : B) : IsTrivialFibration (U.toPoint ε r).π := by
  refine isTrivialFibration_of_acyclic_kernel _ (fun x ↦ ?_) (fun X Y n b ↦ ?_)
    fun X Y n a ha ha' ↦ ?_
  · obtain ⟨z, hz⟩ := U.exists_closed_coord_eq_one ε hε r x
    exact ⟨⟨x, z, hz⟩, rfl⟩
  · obtain ⟨a, ha⟩ := DGPathData.exists_fst_eq (P := U.toPoint ε r) X Y b
    exact ⟨a, ((U.toPoint ε r).proj_dgMap a).trans ha⟩
  · have hb : DGPathData.fst (P := U.toPoint ε r) a = 0 :=
      ((U.toPoint ε r).proj_dgMap a).symm.trans ha'
    have h := DGPathData.snd_of_closed ha
    rw [toPoint_F_dgMap, toPoint_G_dgMap, hb, map_zero, map_zero, zero_dgComp, dgComp_zero,
      sub_zero, zero_sub, neg_eq_zero] at h
    obtain ⟨c, hc, hc'⟩ := U.exists_primitive ε hε (x := r) (y := Y.base) (n := n - 1)
      (m := n - 1 - 1) (by omega) (DGPathData.snd a)
      ((dgDifferential_eq_zero_iff (by omega) _).2 h) (DGPathData.snd_mem a)
    refine ⟨DGPathData.homMk (P := U.toPoint ε r) X Y 0 (-c) (neg_mem hc), ?_,
      DGPathData.hom_ext ?_ ?_⟩
    · exact ((U.toPoint ε r).proj_dgMap _).trans rfl
    · rw [DGPathData.fst_d' (by omega), DGPathData.fst_homMk, map_zero, hb]
    · rw [DGPathData.snd_d' (by omega), DGPathData.fst_homMk, DGPathData.snd_homMk, map_zero,
        map_zero, zero_dgComp, dgComp_zero, sub_zero, zero_sub, map_neg, neg_neg]
      exact hc'

variable {E : Type w} [DGCategory k E] {P : DGPathData k B E}

include hε in
private theorem toPointMap_exists_primitive (hP : P.IsLiftable) (r : P.total)
    {X Y : (U.toPoint (P.π ≫ ε) r).Obj} {n : ℤ} (a : DGHom k n X Y)
    (ha : dgDifferential k n a = 0) (hβ : DGPathData.fst (P := P) (DGPathData.fst a) = 0)
    (hη : DGPathData.fst (P := P) (X := r) (Y := Y.base) (DGPathData.snd a) = 0) :
    ∃ a' : DGHom k (n - 1) X Y, DGPathData.fst (P := P) (DGPathData.fst a') = 0 ∧
      DGPathData.fst (P := P) (X := r) (Y := Y.base) (DGPathData.snd a') = 0 ∧
        ((dgHomComplex k X Y).d (n - 1) n).hom a' = a := by
  have h := DGPathData.snd_of_closed ha
  rw [toPoint_F_dgMap, toPoint_G_dgMap, DGPathData.comp_dgMap_π, hβ, map_zero, map_zero,
    zero_dgComp] at h
  have he := U.isHomotopyEquiv_of_coord_eq_one ε hε
    (z := DGPathData.fst (P := P) (X := r) X.path)
    ((DGPathData.fst_d (P := P) (X := r) (Y := X.base) X.path).symm.trans
      ((congrArg _ X.closed).trans (map_zero _)))
    ((congrArg _ (DGPathData.comp_dgMap_π (P := P) (x := r) ε X.path)).symm.trans X.good.2)
  obtain ⟨β', η', hβ', hη', h₁, h₂⟩ := hP.exists_cone_primitive (x := r) (y := X.base)
    (z := Y.base) X.closed he (β := DGPathData.fst a) (η := DGPathData.snd a) hβ hη
    ((DGPathData.fst_d a).symm.trans ((congrArg _ ha).trans (map_zero _)))
    (add_eq_zero_of_sub_sub rfl h)
  refine ⟨DGPathData.homMk X Y β' η' ?_, hβ', hη',
    DGPathData.hom_ext ((DGPathData.fst_d' (by omega) _).trans h₁) ?_⟩
  · refine (DGPathData.comp_dgMap_π (P := P) (x := r) ε η').trans ?_
    rw [hη', map_zero]
  · refine (DGPathData.snd_d' (by omega) _).trans ?_
    rw [DGPathData.fst_homMk, DGPathData.snd_homMk, toPoint_F_dgMap, toPoint_G_dgMap,
      DGPathData.comp_dgMap_π, hβ', map_zero, map_zero, zero_dgComp]
    exact sub_sub_eq_of_add_eq_neg rfl h₂

include hε in
/-- The contraction of the homotopies onto an object lies over the contraction of the base through
a trivial fibration. -/
theorem toPointMap_isTrivialFibration (hP : P.IsLiftable) (r : P.total) :
    IsTrivialFibration (U.toPointMap ε P.π r) := by
  refine isTrivialFibration_of_acyclic_kernel _ (fun x ↦ ?_) (fun X Y n b ↦ ?_)
    fun X Y n a ha ha' ↦ ?_
  · obtain ⟨w, ψ, hψ, hψ'⟩ := x
    obtain ⟨φ, hφ⟩ := hP.exists_path w
    obtain ⟨f, hf, rfl⟩ := hP.exists_closed_lift r ⟨w, φ, hφ⟩ ψ hψ
    refine ⟨⟨⟨w, φ, hφ⟩, f, hf, ?_⟩, ?_⟩
    · exact (congrArg _ (DGPathData.comp_dgMap_π ε f)).trans hψ'
    · refine DGPathData.obj_ext rfl (heq_of_eq ?_)
      exact P.proj_dgMap f
  · let b' : DGHom k n (U.toPointMapObj ε P.π r X) (U.toPointMapObj ε P.π r Y) := b
    obtain ⟨β, hβ⟩ := DGPathData.exists_fst_eq (P := P) X.base Y.base
      (DGPathData.fst (P := U.toPoint ε (P.π.obj r)) b')
    obtain ⟨η, hη⟩ := DGPathData.exists_fst_eq (P := P) r Y.base
      (DGPathData.snd (P := U.toPoint ε (P.π.obj r)) b')
    refine ⟨DGPathData.homMk (P := U.toPoint (P.π ≫ ε) r) X Y β η ?_, ?_⟩
    · refine (DGPathData.comp_dgMap_π ε η).trans ?_
      rw [hη]
      exact DGPathData.snd_mem (P := U.toPoint ε (P.π.obj r)) b'
    · refine (U.toPointMap_dgMap ε P.π r _).trans (DGPathData.hom_ext ?_ ?_)
      · exact (P.proj_dgMap _).trans hβ
      · exact (P.proj_dgMap _).trans hη
  · have ha'' := (U.toPointMap_dgMap ε P.π r a).symm.trans ha'
    have hβ : DGPathData.fst (P := P) (DGPathData.fst a) = 0 :=
      (P.proj_dgMap _).symm.trans (congrArg DGPathData.fst ha'')
    have hη : DGPathData.fst (P := P) (X := r) (Y := Y.base) (DGPathData.snd a) = 0 :=
      (P.proj_dgMap _).symm.trans (congrArg DGPathData.snd ha'')
    obtain ⟨a', h₁, h₂, h₃⟩ := U.toPointMap_exists_primitive ε hε hP r a ha hβ hη
    refine ⟨a', (U.toPointMap_dgMap ε P.π r a').trans (DGPathData.hom_ext ?_ ?_), h₃⟩
    · exact (P.proj_dgMap _).trans h₁
    · exact (P.proj_dgMap _).trans h₂

include U hε in
/-- **Sections over a contractible DG category.** Let `T` be a DG category with a unit
structure and at least one object. A cofibrant DG category with a quasi-equivalence to `T` has a
section of every liftable projection. -/
theorem exists_section_of_isQuasiEquivalence [Nonempty T] (hB : IsCofibrant B)
    (hP : P.IsLiftable) : ∃ s : B ⟶ P.total, s ≫ P.π = 𝟙 B := by
  obtain ⟨r₀, -⟩ := hε.essentiallySurjective (Classical.arbitrary T)
  obtain ⟨ψ, hψ⟩ := hP.exists_path r₀
  obtain ⟨r⟩ : Nonempty P.total := ⟨(⟨r₀, ψ, hψ⟩ : P.Obj)⟩
  obtain ⟨h, hh⟩ := hB _ _ (U.toPoint ε (P.π.obj r)).π
    (U.toPoint_isTrivialFibration ε hε (P.π.obj r)) (𝟙 B)
  obtain ⟨g, hg⟩ := hB _ _ (U.toPointMap ε P.π r) (U.toPointMap_isTrivialFibration ε hε hP r) h
  refine ⟨g ≫ (U.toPoint (P.π ≫ ε) r).π, ?_⟩
  rw [Category.assoc, ← U.toPointMap_π ε P.π r, ← Category.assoc, hg, hh]

end QuasiEquivalence

end DGUnitStructure

end MathlibExt.DGSource
