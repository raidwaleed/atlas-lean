/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.DGAugmentedSections
public import MathlibExt.CategoryTheory.LatchingLifting

/-!
# Sections over a frame of the unit DG category

Let `R` be a Reedy cofibrant cosimplicial resolution of the unit DG category. By induction on the
dimension, the latching objects of `R` have sections of all liftable projections
(`DGFrameSections.hasSections_latching`). More generally, homotopy data over a latching object have
a section as soon as their restrictions to the faces are liftable
(`DGFrameSections.exists_section_of_faces`).
-/

set_option backward.isDefEq.respectTransparency false

@[expose] public noncomputable section

open CategoryTheory HomologicalComplex Limits

namespace MathlibExt.DGSource

open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.CosimplicialDGMappingModels
open MathlibExt.CategoryTheory.DGFibrations

universe u u' w

namespace DGPathData

variable {k : Type u} [CommRing k] {A A' B : DGCat k} {E : Type w} [DGCategory k E]
  (P : DGPathData k B E)

section SelfSection

variable (u : A ⟶ P.total)

/-- The object of the base change underlying the value of a DG functor to the homotopies. -/
def selfSectionObj (x : A) : (P.comap (u ≫ P.π)).Obj := ⟨x, (u.obj x).path, (u.obj x).good⟩

/-- The components of a DG functor to the homotopies, as morphisms over its projection. -/
def selfSectionMap {x y : A} (n : ℤ) :
    DGHom k n x y →ₗ[k] DGHom k n (P.selfSectionObj u x) (P.selfSectionObj u y) where
  toFun b := homMk _ _ b (snd (P := P) (X := u.obj x) (Y := u.obj y) (EnrichedFunctor.dgMap u n b))
    (snd_mem (P := P) (X := u.obj x) (Y := u.obj y) (EnrichedFunctor.dgMap u n b))
  map_add' b b' := hom_ext rfl ((congrArg (snd (P := P) (X := u.obj x) (Y := u.obj y))
    (map_add (EnrichedFunctor.dgMap u n) b b')).trans (map_add _ _ _))
  map_smul' r b := by
    rw [RingHom.id_apply]
    exact hom_ext rfl ((congrArg (snd (P := P) (X := u.obj x) (Y := u.obj y))
      (map_smul (EnrichedFunctor.dgMap u n) r b)).trans (map_smul _ _ _))

private theorem fst_selfSectionMap {x y : A} {n : ℤ} (b : DGHom k n x y) :
    fst (P.selfSectionMap u n b) = b := rfl

private theorem snd_selfSectionMap {x y : A} {n : ℤ} (b : DGHom k n x y) :
    snd (P.selfSectionMap u n b) =
      snd (P := P) (X := u.obj x) (Y := u.obj y) (EnrichedFunctor.dgMap u n b) := rfl

/-- The map on morphisms of the canonical section commutes with the differential. -/
theorem selfSectionMap_d {x y : A} (n : ℤ) (b : DGHom k n x y) :
    P.selfSectionMap u (n + 1) (dgDifferential k n b) =
      dgDifferential k n (P.selfSectionMap u n b) := by
  refine hom_ext (by rw [fst_selfSectionMap, fst_d, fst_selfSectionMap]; rfl) ?_
  rw [snd_selfSectionMap, snd_d, snd_selfSectionMap, fst_selfSectionMap]
  simp only [comap, EnrichedFunctor.comp_dgMap, comp_π_dgMap]
  exact (congrArg _ (EnrichedFunctor.dgMap_dgDifferential u b)).trans
    (snd_d (P := P) (X := u.obj x) (Y := u.obj y) _)

/-- The map on morphisms of the canonical section preserves identities. -/
theorem selfSectionMap_dgId (x : A) :
    P.selfSectionMap u 0 (dgId k x) = dgId k (P.selfSectionObj u x) := by
  refine hom_ext (by rw [fst_selfSectionMap, fst_dgId]; rfl) ?_
  rw [snd_selfSectionMap, snd_dgId]
  exact (congrArg _ (EnrichedFunctor.dgMap_dgId u x)).trans (snd_dgId (P := P) (u.obj x))

/-- The map on morphisms of the canonical section preserves composition. -/
theorem selfSectionMap_dgComp {x y z : A} {p q n : ℤ} (f : DGHom k p x y) (g : DGHom k q y z)
    (e : p + q = n) : P.selfSectionMap u n (dgComp k f g e) =
      dgComp k (P.selfSectionMap u p f) (P.selfSectionMap u q g) e := by
  refine hom_ext (by rw [fst_selfSectionMap, fst_comp, fst_selfSectionMap, fst_selfSectionMap]) ?_
  rw [snd_selfSectionMap, snd_comp, snd_selfSectionMap, snd_selfSectionMap, fst_selfSectionMap,
    fst_selfSectionMap]
  simp only [comap, EnrichedFunctor.comp_dgMap, comp_π_dgMap]
  exact (congrArg _ (EnrichedFunctor.dgMap_dgComp u f g e)).trans
    (snd_comp (P := P) (X := u.obj x) (Y := u.obj y) (Z := u.obj z) _ _ e)

/-- A DG functor to the homotopies is a section of the base change along its projection. -/
def selfSection : A ⟶ (P.comap (u ≫ P.π)).total :=
  EnrichedFunctor.ofDGMap (P.selfSectionObj u) (P.selfSectionMap u) (P.selfSectionMap_d u)
    (P.selfSectionMap_dgId u) (P.selfSectionMap_dgComp u)

private theorem selfSection_dgMap {x y : A} {n : ℤ} (b : DGHom k n x y) :
    EnrichedFunctor.dgMap (P.selfSection u) n b = P.selfSectionMap u n b :=
  EnrichedFunctor.dgMap_ofDGMap (P.selfSectionObj u) (P.selfSectionMap u) (P.selfSectionMap_d u)
    (P.selfSectionMap_dgId u) (P.selfSectionMap_dgComp u) n b

private theorem selfSection_π : P.selfSection u ≫ (P.comap (u ≫ P.π)).π = 𝟙 A := by
  refine dgFunctor_ext (fun _ ↦ rfl) fun x y n b ↦ heq_of_eq ?_
  refine (comp_π_dgMap _ (P.selfSection u) b).trans
    ((congrArg (fst (P := P.comap (u ≫ P.π))) (P.selfSection_dgMap u b)).trans ?_)
  exact (P.fst_selfSectionMap u b).trans (EnrichedFunctor.id_dgMap b).symm

private theorem selfSection_comapHom : P.selfSection u ≫ P.comapHom (u ≫ P.π) = u := by
  refine dgFunctor_ext (fun _ ↦ rfl) fun x y n b ↦ heq_of_eq ?_
  refine (EnrichedFunctor.comp_dgMap (P.selfSection u) (P.comapFunctor (u ≫ P.π)) b).trans ?_
  refine (congrArg _ (P.selfSection_dgMap u b)).trans ((P.comapFunctor_dgMap (u ≫ P.π) _).trans ?_)
  exact hom_ext (P := P) (X := u.obj x) (Y := u.obj y) (comp_π_dgMap P u b) rfl

end SelfSection

section CompComap

variable (c : A' ⟶ B) (j : A ⟶ A')

/-- The object of a base change underlying an object of a further base change. -/
def compComapObj (X : (P.comap (j ≫ c)).Obj) : (P.comap c).Obj := ⟨j.obj X.base, X.path, X.good⟩

/-- The comparison of successive base changes on homogeneous morphisms. -/
def compComapMap {X Y : (P.comap (j ≫ c)).Obj} (n : ℤ) :
    DGHom k n X Y →ₗ[k] DGHom k n (P.compComapObj c j X) (P.compComapObj c j Y) where
  toFun b := homMk _ _ (EnrichedFunctor.dgMap j n (fst b)) (snd (P := P.comap (j ≫ c)) b)
    (snd_mem (P := P.comap (j ≫ c)) b)
  map_add' b b' := hom_ext (map_add (EnrichedFunctor.dgMap j n ∘ₗ fst) b b') rfl
  map_smul' r b := hom_ext ((map_smul (EnrichedFunctor.dgMap j n ∘ₗ fst) r b)) rfl

private theorem fst_compComapMap {X Y : (P.comap (j ≫ c)).Obj} {n : ℤ} (b : DGHom k n X Y) :
    fst (P.compComapMap c j n b) = EnrichedFunctor.dgMap j n (fst b) := rfl

private theorem snd_compComapMap {X Y : (P.comap (j ≫ c)).Obj} {n : ℤ} (b : DGHom k n X Y) :
    snd (P.compComapMap c j n b) = snd (P := P.comap (j ≫ c)) b := rfl

private theorem dgMap_comp {x y : A} {n : ℤ} (b : DGHom k n x y) :
    EnrichedFunctor.dgMap (j ≫ c) n b = EnrichedFunctor.dgMap c n (EnrichedFunctor.dgMap j n b) :=
  EnrichedFunctor.comp_dgMap _ _ _

/-- The comparison for successive base changes commutes with the differential on morphisms. -/
theorem compComapMap_d {X Y : (P.comap (j ≫ c)).Obj} (n : ℤ) (b : DGHom k n X Y) :
    P.compComapMap c j (n + 1) (dgDifferential k n b) =
      dgDifferential k n (P.compComapMap c j n b) := by
  refine hom_ext ?_ ?_
  · rw [fst_compComapMap, fst_d, fst_d, fst_compComapMap]
    exact EnrichedFunctor.dgMap_dgDifferential j _
  · rw [snd_compComapMap, snd_d, snd_d, snd_compComapMap, fst_compComapMap]
    simp only [comap, EnrichedFunctor.comp_dgMap, dgMap_comp]
    rfl

/-- The comparison for successive base changes preserves identities. -/
theorem compComapMap_dgId (X : (P.comap (j ≫ c)).Obj) :
    P.compComapMap c j 0 (dgId k X) = dgId k (P.compComapObj c j X) := by
  refine hom_ext ?_ ?_
  · rw [fst_compComapMap, fst_dgId, fst_dgId]
    exact EnrichedFunctor.dgMap_dgId j _
  · rw [snd_compComapMap, snd_dgId, snd_dgId]

/-- The comparison for successive base changes preserves composition of homogeneous morphisms. -/
theorem compComapMap_dgComp {X Y Z : (P.comap (j ≫ c)).Obj} {p q n : ℤ} (f : DGHom k p X Y)
    (g : DGHom k q Y Z) (e : p + q = n) : P.compComapMap c j n (dgComp k f g e) =
      dgComp k (P.compComapMap c j p f) (P.compComapMap c j q g) e := by
  refine hom_ext ?_ ?_
  · rw [fst_compComapMap, fst_comp, fst_comp, fst_compComapMap, fst_compComapMap]
    exact EnrichedFunctor.dgMap_dgComp j _ _ _
  · rw [snd_compComapMap, snd_comp, snd_comp, snd_compComapMap, snd_compComapMap,
      fst_compComapMap, fst_compComapMap]
    simp only [comap, EnrichedFunctor.comp_dgMap, dgMap_comp]
    rfl

/-- The comparison of successive base changes. -/
def compComap : (P.comap (j ≫ c)).total ⟶ (P.comap c).total :=
  EnrichedFunctor.ofDGMap (P.compComapObj c j) (P.compComapMap c j) (P.compComapMap_d c j)
    (P.compComapMap_dgId c j) (P.compComapMap_dgComp c j)

private theorem compComap_dgMap {X Y : (P.comap (j ≫ c)).Obj} {n : ℤ} (b : DGHom k n X Y) :
    EnrichedFunctor.dgMap (P.compComap c j) n b = P.compComapMap c j n b :=
  EnrichedFunctor.dgMap_ofDGMap (P.compComapObj c j) (P.compComapMap c j) (P.compComapMap_d c j)
    (P.compComapMap_dgId c j) (P.compComapMap_dgComp c j) n b

private theorem compComap_π : P.compComap c j ≫ (P.comap c).π = (P.comap (j ≫ c)).π ≫ j := by
  refine dgFunctor_ext (fun _ ↦ rfl) fun x y n b ↦ heq_of_eq ?_
  refine (comp_π_dgMap _ (P.compComap c j) b).trans
    ((congrArg _ (P.compComap_dgMap c j b)).trans ?_)
  exact (comp_dgMap_π (P := P.comap (j ≫ c)) j b).symm

private theorem compComap_comapHom : P.compComap c j ≫ P.comapHom c = P.comapHom (j ≫ c) := by
  refine dgFunctor_ext (fun _ ↦ rfl) fun x y n b ↦ heq_of_eq ?_
  refine (EnrichedFunctor.comp_dgMap (P.compComap c j) (P.comapFunctor c) b).trans ?_
  refine (congrArg _ (P.compComap_dgMap c j b)).trans ((P.comapFunctor_dgMap c _).trans ?_)
  refine Eq.trans ?_ (P.comapFunctor_dgMap (j ≫ c) b).symm
  exact hom_ext (P := P) (dgMap_comp c j (fst b)).symm rfl

/-- **Lifts to the base change.** A DG functor to the homotopies whose projection
factors through `c` lifts to the base change along `c`. -/
theorem exists_lift_comap (u : A ⟶ P.total) (hu : u ≫ P.π = j ≫ c) :
    ∃ u' : A ⟶ (P.comap c).total, u' ≫ (P.comap c).π = j ∧ u' ≫ P.comapHom c = u := by
  obtain ⟨s, hs, hs'⟩ : ∃ s : A ⟶ (P.comap (j ≫ c)).total,
      s ≫ (P.comap (j ≫ c)).π = 𝟙 A ∧ s ≫ P.comapHom (j ≫ c) = u := by
    rw [← hu]
    exact ⟨P.selfSection u, P.selfSection_π u, P.selfSection_comapHom u⟩
  refine ⟨s ≫ P.compComap c j, ?_, ?_⟩
  · rw [Category.assoc, compComap_π, ← Category.assoc, hs, Category.id_comp]
  · rw [Category.assoc, compComap_comapHom, hs']

end CompComap

end DGPathData

namespace DGFrameSections

variable {k : Type u} [CommRing k] {T : DGCat k} (U : DGUnitStructure k T) [Nonempty T]
  (R : DGFrame k T)

/-- The latching map of a frame. -/
abbrev boundaryMap (n : SimplexCategory) : (R.latching n).cocone.pt ⟶ R.diagram.obj n :=
  latchingMap R.diagram R.latching n

omit [Nonempty T] in
/-- The terms of a Reedy cofibrant resolution are cofibrant. -/
theorem isCofibrant_obj (n : SimplexCategory) : IsCofibrant (R.diagram.obj n) := by
  intro D E p hp f
  obtain ⟨g, hg⟩ := exists_lift_of_latching R.diagram R.latching p (boundaryMap R n ≫ f)
    fun a u hu ↦ R.reedy_cofibrant a.obj.left _ _ p hp u _ hu
  obtain ⟨l, -, hl⟩ := R.reedy_cofibrant n _ _ p hp g f hg
  exact ⟨l, hl⟩

variable {E : Type w} [DGCategory k E]

include U in
/-- Liftable projections over the terms of the frame have sections. -/
theorem exists_section_obj (n : SimplexCategory) {P : DGPathData k (R.diagram.obj n) E}
    (hP : P.IsLiftable) : ∃ s : R.diagram.obj n ⟶ P.total, s ≫ P.π = 𝟙 _ :=
  U.exists_section_of_isQuasiEquivalence (R.augmentation.app n) (R.augmentation_weak n)
    (isCofibrant_obj R n) hP

include U in
private theorem exists_section_of_faces_aux (n : SimplexCategory)
    (hR : ∀ a : LatchingIndex n, DGPathData.HasSections (R.latching a.obj.left).cocone.pt)
    (P : DGPathData k (R.latching n).cocone.pt E)
    (hP : ∀ a : LatchingIndex n, (P.comap ((R.latching n).cocone.ι.app a)).IsLiftable) :
    ∃ s : (R.latching n).cocone.pt ⟶ P.total, s ≫ P.π = 𝟙 _ := by
  refine exists_lift_of_latching R.diagram R.latching P.π (𝟙 _) fun a u hu ↦ ?_
  let c : R.diagram.obj a.obj.left ⟶ (R.latching n).cocone.pt := (R.latching n).cocone.ι.app a
  have hP' : (P.comap c).IsLiftable := hP a
  obtain ⟨u', hu', hu''⟩ := P.exists_lift_comap c (boundaryMap R a.obj.left) u
    (hu.trans (congrArg (boundaryMap R a.obj.left ≫ ·) (Category.comp_id _)))
  obtain ⟨s₀, hs₀⟩ := exists_section_obj U R a.obj.left hP'
  obtain ⟨s, hs, hs'⟩ := DGPathData.exists_section_extending s₀ hs₀ (boundaryMap R a.obj.left)
    (R.reedy_cofibrant a.obj.left) (hR a) hP' u' hu'
  refine ⟨s ≫ P.comapHom c, ?_, ?_⟩
  · rw [← Category.assoc, hs, hu'']
  · rw [Category.assoc, DGPathData.comapHom_π, ← Category.assoc, hs', Category.id_comp]
    exact (Category.comp_id _).symm

include U in
/-- **The latching objects of a frame of the unit DG category have sections of all liftable
projections.** -/
theorem hasSections_latching (n : SimplexCategory) :
    DGPathData.HasSections (R.latching n).cocone.pt := by
  induction hN : n.len using Nat.strong_induction_on generalizing n with
  | _ N ih =>
    intro E' P hP
    exact exists_section_of_faces_aux U R n
      (fun a ↦ ih a.obj.left.len (hN ▸ a.property.1) a.obj.left rfl) P fun a ↦ hP.comap _

include U in
/-- Homotopy data over a latching object whose restrictions to the faces are liftable have a
section. -/
theorem exists_section_of_faces (n : SimplexCategory) (P : DGPathData k (R.latching n).cocone.pt E)
    (hP : ∀ a : LatchingIndex n, (P.comap ((R.latching n).cocone.ι.app a)).IsLiftable) :
    ∃ s : (R.latching n).cocone.pt ⟶ P.total, s ≫ P.π = 𝟙 _ :=
  exists_section_of_faces_aux U R n (fun a ↦ hasSections_latching U R a.obj.left) P hP

end DGFrameSections

end MathlibExt.DGSource
