/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.DerivedDGModuli
public import MathlibExt.CategoryTheory.DGUnitClasses

/-!
# The classifying map of a mapping space of DG functors

Let `R` be a frame of the unit DG category, `r` an object of its term in degree zero, and `D` a
large DG category with a property `P` of objects. The DG functors `x : R_n ⥤ D` whose vertices
satisfy `P` form a simplicial set `DGMappingNerve.space`. Such an `x` determines a functor from
`Fin (n + 1)` to the groupoid `DGMappingNerve.EquivGroupoid` of homotopy equivalences between
objects satisfying `P`: it sends `i` to the value of `x` at the `i`-th vertex of `r`, and `i ≤ j`
to the canonical isomorphism between these values. This gives a map of simplicial sets
`DGMappingNerve.toNerve` to the nerve of the groupoid.
-/

@[expose] public noncomputable section

open CategoryTheory HomologicalComplex Opposite
open scoped Simplicial

namespace MathlibExt.DGSource.DGMappingNerve

open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.CosimplicialDGMappingModels
open MathlibExt.AlgebraicGeometry.DerivedDGModuli
open DGHomotopyCategory

universe u

variable {k : Type u} [CommRing k]

/-! ### The groupoid of homotopy equivalences -/

/-- The groupoid of homotopy equivalences between the objects of a DG category with a given
property. -/
structure EquivGroupoid (k : Type u) [CommRing k] (D : Type (u + 1)) [DGCategory k D]
    (P : D → Prop) where
  /-- The underlying object. -/
  obj : D
  property : P obj

section EquivGroupoid

variable {D : Type (u + 1)} [DGCategory k D] {P : D → Prop}

/-- Morphisms are the isomorphisms in the homotopy category. -/
instance EquivGroupoid.instGroupoid : Groupoid.{u + 1} (EquivGroupoid k D P) where
  Hom x y := ULift.{u + 1} (of k x.obj ≅ of k y.obj)
  id _ := ⟨Iso.refl _⟩
  comp f g := ⟨f.down ≪≫ g.down⟩
  inv f := ⟨f.down.symm⟩
  id_comp f := congrArg ULift.up (Iso.refl_trans f.down)
  comp_id f := congrArg ULift.up (Iso.trans_refl f.down)
  assoc f g h := congrArg ULift.up (Iso.trans_assoc f.down g.down h.down)
  inv_comp f := congrArg ULift.up f.down.symm_self_id
  comp_inv f := congrArg ULift.up f.down.self_symm_id

/-- Objects of the equivalence groupoid are determined by their underlying objects. -/
theorem EquivGroupoid.ext {x y : EquivGroupoid k D P} (h : x.obj = y.obj) : x = y := by
  cases x
  cases y
  cases h
  rfl

private theorem EquivGroupoid.hom_heq {x y x' y' : EquivGroupoid k D P} (hx : x.obj = x'.obj)
    (hy : y.obj = y'.obj) {f : x ⟶ y} {g : x' ⟶ y'} (h : f.down ≍ g.down) : f ≍ g := by
  obtain rfl := EquivGroupoid.ext hx
  obtain rfl := EquivGroupoid.ext hy
  obtain ⟨f⟩ := f
  obtain ⟨g⟩ := g
  obtain rfl : f = g := eq_of_heq h
  rfl

/-- Morphisms in the equivalence groupoid are determined by their underlying forward maps. -/
theorem EquivGroupoid.hom_ext {x y : EquivGroupoid k D P} {f g : x ⟶ y}
    (h : f.down.hom = g.down.hom) : f = g :=
  congrArg ULift.up (Iso.ext h)

/-- Taking the underlying forward map preserves composition in the equivalence groupoid. -/
theorem EquivGroupoid.comp_down_hom {x y z : EquivGroupoid k D P} (f : x ⟶ y) (g : y ⟶ z) :
    (f ≫ g).down.hom = f.down.hom ≫ g.down.hom := rfl

/-- The forward map of an equality morphism is induced by equality in the homotopy category. -/
theorem EquivGroupoid.eqToHom_down_hom {x y : EquivGroupoid k D P} (h : x = y) :
    (eqToHom h).down.hom = eqToHom (congrArg (fun z ↦ of k z.obj) h) := by
  subst h
  rfl

end EquivGroupoid

/-! ### The mapping space and its classifying map -/

variable {T : DGCat k} (U : DGUnitStructure k T) (R : DGFrame k T) (r : R.diagram.obj ⦋0⦌)
  (D : Type (u + 1)) [DGCategory k D] (P : D → Prop)

/-- The simplicial set of DG functors from the terms of a frame to `D` whose vertices have the
property `P`. -/
abbrev space : SSet.{u + 1} :=
  ((dgMapping R D).fullEnhancedSubcategory fun x ↦ P (EnrichedFunctor.obj x r)).toSSet

/-- The `i`-th vertex of `r` in the `n`-th term of the frame. -/
def vertex (n : SimplexCategory) (i : Fin (n.len + 1)) : R.diagram.obj n :=
  (R.diagram.map (SimplexCategory.const ⦋0⦌ n i)).obj r

/-- A frame map sends each chosen vertex to the vertex indexed by its image. -/
theorem map_vertex {m n : SimplexCategory} (a : m ⟶ n) (i : Fin (m.len + 1)) :
    (R.diagram.map a).obj (vertex R r m i) = vertex R r n (a.toOrderHom i) :=
  congrArg (fun F ↦ EnrichedFunctor.obj F r) (R.diagram.map_comp _ _).symm

variable {R r D P}

/-- The functor to the groupoid of homotopy equivalences given by a simplex of the mapping
space. -/
def simplexFunctor {n : SimplexCategory} (x : EnrichedFunctor (Cochains k) (R.diagram.obj n) D)
    (hx : ∀ i, P (x.obj (vertex R r n i))) : Fin (n.len + 1) ⥤ EquivGroupoid k D P where
  obj i := ⟨x.obj (vertex R r n i), hx i⟩
  map {i j} _ := ⟨U.valueIso (R.augmentation.app n) (R.augmentation_weak n) x
    (vertex R r n i) (vertex R r n j)⟩
  map_id _ := congrArg ULift.up (U.valueIso_self _ _ x _)
  map_comp _ _ := congrArg ULift.up (U.valueIso_trans _ _ x _ _ _).symm

/-- Precomposition by a frame map compares values by the isomorphism at the image objects. -/
theorem valueIso_map {m n : SimplexCategory} (a : m ⟶ n)
    (x : EnrichedFunctor (Cochains k) (R.diagram.obj n) D) (v w : R.diagram.obj m) :
    U.valueIso (R.augmentation.app m) (R.augmentation_weak m)
        (EnrichedFunctor.comp (Cochains k) (R.diagram.map a) x) v w =
      U.valueIso (R.augmentation.app n) (R.augmentation_weak n) x
        ((R.diagram.map a).obj v) ((R.diagram.map a).obj w) := by
  have h : R.diagram.map a ≫ R.augmentation.app n = R.augmentation.app m :=
    (R.augmentation.naturality a).trans (Category.comp_id _)
  have key : ∀ (ε : R.diagram.obj m ⟶ T) (hε : EnrichedFunctor.IsQuasiEquivalence ε),
      R.diagram.map a ≫ R.augmentation.app n = ε →
      U.valueIso ε hε (EnrichedFunctor.comp (Cochains k) (R.diagram.map a) x) v w =
        U.valueIso (R.augmentation.app n) (R.augmentation_weak n) x
          ((R.diagram.map a).obj v) ((R.diagram.map a).obj w) := by
    rintro _ hε rfl
    exact U.valueIso_comp _ _ x _ hε v w
  exact key _ _ h

private theorem simplexFunctor_map {m n : SimplexCategory} (a : m ⟶ n)
    (x : EnrichedFunctor (Cochains k) (R.diagram.obj n) D)
    (hx : ∀ i, P (x.obj (vertex R r n i)))
    (hx' : ∀ i, P ((EnrichedFunctor.comp (Cochains k) (R.diagram.map a) x).obj (vertex R r m i))) :
    simplexFunctor U (EnrichedFunctor.comp (Cochains k) (R.diagram.map a) x) hx' =
      a.toOrderHom.monotone.functor ⋙ simplexFunctor U x hx := by
  refine CategoryTheory.Functor.hext (fun i ↦ EquivGroupoid.ext ?_) fun i j f ↦
    EquivGroupoid.hom_heq ?_ ?_ ?_
  · exact congrArg x.obj (map_vertex R r a i)
  · exact congrArg x.obj (map_vertex R r a i)
  · exact congrArg x.obj (map_vertex R r a j)
  · exact (heq_of_eq (valueIso_map U a x _ _)).trans
      (U.valueIso_heq _ _ x (map_vertex R r a i) (map_vertex R r a j))

variable (R r D P)

/-- The classifying map of the mapping space. -/
def toNerve : space R r D P ⟶ nerve (EquivGroupoid k D P) where
  app n := ↾fun x ↦ simplexFunctor U x.val fun i ↦
    (SSet.mem_fullEnhancedSubcategory_obj_iff _ x.val).1 x.property
      (SimplexCategory.const ⦋0⦌ n.unop i)
  naturality m n a := by
    ext x
    exact simplexFunctor_map U a.unop x.val _ _

end MathlibExt.DGSource.DGMappingNerve
