/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.CategoricalSource.EnrichedCat
public import MathlibExt.CategoryTheory.DGFrameFillers

/-!
# Gluing DG functors along the faces of a frame

Let `R` be a frame of the unit DG category and let `D` be a DG category in an arbitrary universe.
For `n ≥ 1`, consider a compatible family of DG functors to `D` on the proper faces of the `n`-th
term of `R`, with compatible invertible homotopy classes from a fixed object `x₀` to their values.
Suppose these classes are natural on each face and each Hom complex from `x₀` to a value of a face
functor has zero cohomology in negative degrees. Then the functors and classes extend to a DG
functor with a natural family of classes on the `n`-th term
(`DGFrameFillers.exists_extension_of_faces`). The family factors through a small full DG
subcategory, where the universal property of the latching object applies.
-/

set_option backward.isDefEq.respectTransparency false

@[expose] public noncomputable section

open CategoryTheory HomologicalComplex Limits

namespace MathlibExt.DGSource.DGFrameFillers

open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.CosimplicialDGMappingModels
open DGHomotopyCategory DGFrameSections

universe u w

variable {k : Type u} [CommRing k] {T : DGCat k} (U : DGUnitStructure k T) {B : DGCat k}
  {D : Type w} [DGCategory k D] {x₀ : D}

/-- Naturality of a family of classes only depends on the values of the family. -/
theorem IsNaturalFamily.congr {ε ε' : B ⟶ T} (hε : ε = ε')
    {g g' : EnrichedFunctor (CochainComplex (ModuleCat.{u} k) ℤ) B D} (hg : g = g')
    {κ : ∀ w : B, of k x₀ ⟶ of k (g.obj w)} {κ' : ∀ w : B, of k x₀ ⟶ of k (g'.obj w)}
    (hκ : ∀ w, κ w ≍ κ' w) (h : IsNaturalFamily U ε g κ) : IsNaturalFamily U ε' g' κ' := by
  subst hε hg
  obtain rfl : κ = κ' := funext fun w ↦ eq_of_heq (hκ w)
  exact h

variable (R : DGFrame k T) (n : SimplexCategory)

/-- A compatible family of DG functors on the proper faces of the `n`-th term of a frame, with
compatible homotopy classes from a fixed object. -/
structure FaceFamily (x₀ : D) where
  /-- The DG functors. -/
  functor (a : LatchingIndex n) :
    EnrichedFunctor (CochainComplex (ModuleCat.{u} k) ℤ) (R.diagram.obj a.obj.left) D
  /-- The homotopy classes. -/
  cls (a : LatchingIndex n) (w : R.diagram.obj a.obj.left) :
    of k x₀ ⟶ of k ((functor a).obj w)
  functor_comp {a a' : LatchingIndex n} (f : a ⟶ a') :
    EnrichedFunctor.comp _ (R.diagram.map f.hom.left) (functor a') = functor a
  cls_comp {a a' : LatchingIndex n} (f : a ⟶ a') (w : R.diagram.obj a.obj.left) :
    cls a' ((R.diagram.map f.hom.left).obj w) ≍ cls a w

namespace FaceFamily

variable {R n} (Φ : FaceFamily R n x₀)

/-- The values of a family on objects. -/
def value (s : Σ a : LatchingIndex n, R.diagram.obj a.obj.left) : Σ d : D, of k x₀ ⟶ of k d :=
  ⟨(Φ.functor s.1).obj s.2, Φ.cls s.1 s.2⟩

/-- A small type of values of a family. -/
def Values : Type u := Shrink.{u} (Set.range Φ.value)

/-- The value of an element of the small type of values. -/
def Values.toValue (s : Φ.Values) : Σ d : D, of k x₀ ⟶ of k d := ((equivShrink _).symm s).1

private theorem Values.toValue_mem (s : Φ.Values) : s.toValue ∈ Set.range Φ.value :=
  ((equivShrink _).symm s).2

private theorem Values.toValue_injective : Function.Injective (Values.toValue Φ) :=
  Subtype.val_injective.comp (equivShrink _).symm.injective

/-- The element of the small type of values given by an object of a face. -/
def Values.mk (a : LatchingIndex n) (w : R.diagram.obj a.obj.left) : Φ.Values :=
  equivShrink _ ⟨Φ.value ⟨a, w⟩, ⟨a, w⟩, rfl⟩

private theorem Values.toValue_mk (a : LatchingIndex n) (w : R.diagram.obj a.obj.left) :
    (Values.mk Φ a w).toValue = Φ.value ⟨a, w⟩ :=
  congrArg Subtype.val ((equivShrink _).symm_apply_apply _)

/-- The object of `D` underlying an element of the small type of values. -/
def Values.obj (s : Φ.Values) : D := (s.toValue).1

/-- The small full DG subcategory on the values. -/
abbrev small : DGCat k := DGCat.of k (DGInduced (Values.obj Φ))

private theorem value_comp {a a' : LatchingIndex n} (f : a ⟶ a') (w : R.diagram.obj a.obj.left) :
    Φ.value ⟨a', (R.diagram.map f.hom.left).obj w⟩ = Φ.value ⟨a, w⟩ :=
  Sigma.ext (congrArg (fun F ↦ F.obj w) (Φ.functor_comp f)) (Φ.cls_comp f w)

/-- Each face functor lifts to the small induced category with the prescribed objects. -/
theorem exists_lift (a : LatchingIndex n) : ∃ G : R.diagram.obj a.obj.left ⟶ Φ.small,
    EnrichedFunctor.comp _ G (DGInduced.ι (Values.obj Φ)) = Φ.functor a ∧
      ∀ w, G.obj w = Values.mk Φ a w :=
  DGInduced.exists_lift (Values.obj Φ) (Φ.functor a) (Values.mk Φ a) fun w ↦
    congrArg Sigma.fst (Values.toValue_mk Φ a w)

/-- The DG functors of the family, with values in the small DG subcategory. -/
def lift (a : LatchingIndex n) : R.diagram.obj a.obj.left ⟶ Φ.small := (Φ.exists_lift a).choose

private theorem lift_comp_ι (a : LatchingIndex n) :
    EnrichedFunctor.comp _ (Φ.lift a) (DGInduced.ι (Values.obj Φ)) = Φ.functor a :=
  (Φ.exists_lift a).choose_spec.1

private theorem lift_obj (a : LatchingIndex n) (w : R.diagram.obj a.obj.left) :
    (Φ.lift a).obj w = Values.mk Φ a w :=
  (Φ.exists_lift a).choose_spec.2 w

/-- The lifted face functors agree along morphisms of the latching diagram. -/
theorem map_lift {a a' : LatchingIndex n} (f : a ⟶ a') :
    R.diagram.map f.hom.left ≫ Φ.lift a' = Φ.lift a := by
  refine DGInduced.functor_ext (Values.obj Φ) (fun w ↦ ?_) ?_
  · refine (Φ.lift_obj a' ((R.diagram.map f.hom.left).obj w)).trans
      (Eq.trans (Values.toValue_injective Φ ?_) (Φ.lift_obj a w).symm)
    rw [Values.toValue_mk, Values.toValue_mk, value_comp]
  · refine (EnrichedFunctor.comp_assoc (R.diagram.map f.hom.left) (Φ.lift a')
      (DGInduced.ι (Values.obj Φ))).trans ?_
    rw [lift_comp_ι, lift_comp_ι, functor_comp]

/-- The DG functor on the latching object glued from the family, with values in the small DG
subcategory. -/
def glueSmall : (R.latching n).cocone.pt ⟶ Φ.small :=
  (R.latching n).isColimit.desc
    { pt := Φ.small
      ι :=
        { app a := Φ.lift a
          naturality _ _ f := (Φ.map_lift f).trans (Category.comp_id _).symm } }

private theorem face_glueSmall (a : LatchingIndex n) : face R n a ≫ Φ.glueSmall = Φ.lift a :=
  (R.latching n).isColimit.fac _ a

/-- The DG functor on the latching object glued from the family. -/
def glue : EnrichedFunctor (CochainComplex (ModuleCat.{u} k) ℤ) (R.latching n).cocone.pt D :=
  EnrichedFunctor.comp _ Φ.glueSmall (DGInduced.ι (Values.obj Φ))

private theorem face_glue (a : LatchingIndex n) :
    EnrichedFunctor.comp _ (face R n a) Φ.glue = Φ.functor a := by
  rw [← Φ.lift_comp_ι a, ← Φ.face_glueSmall a]
  exact (EnrichedFunctor.comp_assoc (face R n a) Φ.glueSmall (DGInduced.ι (Values.obj Φ))).symm

/-- The homotopy classes glued from the family. -/
def glueCls (w : (R.latching n).cocone.pt) : of k x₀ ⟶ of k (Φ.glue.obj w) :=
  (Values.toValue Φ (Φ.glueSmall.obj w)).2

private theorem toValue_glueSmall (a : LatchingIndex n) (w : R.diagram.obj a.obj.left) :
    Values.toValue Φ (Φ.glueSmall.obj ((face R n a).obj w)) = Φ.value ⟨a, w⟩ := by
  have h : Φ.glueSmall.obj ((face R n a).obj w) = Values.mk Φ a w :=
    (congrArg (fun F ↦ F.obj w) (Φ.face_glueSmall a)).trans (Φ.lift_obj a w)
  rw [h, Values.toValue_mk]

private theorem glueCls_face (a : LatchingIndex n) (w : R.diagram.obj a.obj.left) :
    Φ.glueCls ((face R n a).obj w) ≍ Φ.cls a w :=
  (Sigma.ext_iff.1 (Φ.toValue_glueSmall a w)).2

end FaceFamily

variable [Subsingleton T] [Nonempty T] {R n}

/-- **Extension from the faces.** Let `n ≥ 1` and let `Φ` be a compatible family of DG functors on
the proper faces of the `n`-th term of a frame of the unit DG category, with natural invertible
homotopy classes from `x₀`. If the morphisms from `x₀` to the values of `Φ` have no cohomology in
negative degrees, then `Φ` extends to the `n`-th term of the frame. -/
theorem exists_extension_of_faces (hn : 0 < n.len) (Φ : FaceFamily R n x₀)
    (h₀ : ∀ a w, IsIso (Φ.cls a w))
    (h₁ : ∀ a : LatchingIndex n,
      IsNaturalFamily U (R.augmentation.app a.obj.left) (Φ.functor a) (Φ.cls a))
    (h₂ : ∀ a w (m : ℤ), m < 0 → (dgHomComplex k x₀ ((Φ.functor a).obj w)).ExactAt m) :
    ∃ (y : EnrichedFunctor (CochainComplex (ModuleCat.{u} k) ℤ) (R.diagram.obj n) D)
      (κ : ∀ v : R.diagram.obj n, of k x₀ ⟶ of k (y.obj v)),
      (∀ a : LatchingIndex n, EnrichedFunctor.comp _ (R.diagram.map a.obj.hom) y = Φ.functor a) ∧
        (∀ (a : LatchingIndex n) (w : R.diagram.obj a.obj.left),
          κ ((R.diagram.map a.obj.hom).obj w) ≍ Φ.cls a w) ∧
        IsNaturalFamily U (R.augmentation.app n) y κ := by
  have hiso (w) : IsIso (Φ.glueCls w) := by
    obtain ⟨⟨a, w'⟩, h⟩ := FaceFamily.Values.toValue_mem Φ (Φ.glueSmall.obj w)
    have key : ∀ t : Σ d : D, of k x₀ ⟶ of k d, Φ.value ⟨a, w'⟩ = t → IsIso t.2 := by
      rintro _ rfl
      exact h₀ a w'
    exact key _ h
  have hexact (w) (m : ℤ) (hm : m < 0) : (dgHomComplex k x₀ (Φ.glue.obj w)).ExactAt m := by
    obtain ⟨⟨a, w'⟩, h⟩ := FaceFamily.Values.toValue_mem Φ (Φ.glueSmall.obj w)
    have key : ∀ t : Σ d : D, of k x₀ ⟶ of k d, Φ.value ⟨a, w'⟩ = t →
        (dgHomComplex k x₀ t.1).ExactAt m := by
      rintro _ rfl
      exact h₂ a w' m hm
    exact key _ h
  obtain ⟨y, κ, hy, hκ, hκ'⟩ := exists_extension U Φ.glue Φ.glueCls hn
    (fun a ↦ (h₁ a).congr U (face_augmentation R n a).symm (Φ.face_glue a).symm
      fun w ↦ (Φ.glueCls_face a w).symm) hexact
  refine ⟨y, κ, fun a ↦ ?_, fun a w ↦ ?_, hκ'⟩
  · rw [← Φ.face_glue a, ← hy, ← face_boundaryMap R n a]
    exact EnrichedFunctor.comp_assoc (face R n a) (boundaryMap R n) y
  · refine HEq.trans ?_ ((hκ ((face R n a).obj w)).trans (Φ.glueCls_face a w))
    exact congr_arg_heq κ (congrArg (fun F ↦ F.obj w) (face_boundaryMap R n a)).symm

end MathlibExt.DGSource.DGFrameFillers
