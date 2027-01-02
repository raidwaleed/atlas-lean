/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.MixedComplex.Basic
public import Mathlib.Algebra.Homology.Functor

/-!
# Mixed complexes with a categorical parameter

A mixed complex of parameter functors determines a functor of mixed complexes.
The forward construction uses the native complex-of-functors conversion. The
assembly in the other direction gives the original degree objects, differentials and
mixed operators as natural transformations.
-/

@[expose] public noncomputable section

universe uJ vJ uC vC

namespace MixedComplex

open CategoryTheory HomologicalComplex

variable {J : Type uJ} [Category.{vJ} J]
  {C : Type uC} [Category.{vC} C] [Preadditive C]

/-- Evaluate the original mixed complex of functors at its parameter. -/
def asFunctor (M : MixedComplex (J ⥤ C)) : J ⥤ MixedComplex C where
  obj j :=
    { underlying := M.underlying.asFunctor.obj j
      B n := (M.B n).app j
      B_sq n := congrArg (fun α => α.app j) (M.B_comp_B n)
      B_b_zero := congrArg (fun α => α.app j) M.B_zero_comp_d
      anticomm n := congrArg (fun α => α.app j) (M.B_comp_d_add_d_comp_B n) }
  map f :=
    { underlying := M.underlying.asFunctor.map f
      comm_B' n := (M.B n).naturality f }
  map_id j := by
    apply hom_ext
    exact M.underlying.asFunctor.map_id j
  map_comp f g := by
    apply hom_ext
    exact M.underlying.asFunctor.map_comp f g

/-- Evaluation retains the original degree object. -/
@[simp]
lemma asFunctor_obj_X (M : MixedComplex (J ⥤ C)) (j : J) (n : ℕ) :
    (M.asFunctor.obj j).underlying.X n = (M.underlying.X n).obj j := rfl

/-- Evaluation retains the original mixed-operator component. -/
@[simp]
lemma asFunctor_obj_B (M : MixedComplex (J ⥤ C)) (j : J) (n : ℕ) :
    (M.asFunctor.obj j).B n = (M.B n).app j := rfl

/-- Parameter arrows retain the original degree-functor maps. -/
@[simp]
lemma asFunctor_map_f (M : MixedComplex (J ⥤ C)) {j k : J} (f : j ⟶ k) (n : ℕ) :
    (M.asFunctor.map f).underlying.f n = (M.underlying.X n).map f := rfl

/-- A mixed morphism gives the natural transformation of its evaluated complexes. -/
def asFunctorHom {M N : MixedComplex (J ⥤ C)} (f : M ⟶ N) :
    M.asFunctor ⟶ N.asFunctor where
  app j :=
    { underlying :=
        (HomologicalComplex.complexOfFunctorsToFunctorToComplex.map f.underlying).app j
      comm_B' n := congrArg (fun α => α.app j) (f.comm_B n) }
  naturality := fun {j k} (g : j ⟶ k) => by
    apply hom_ext
    exact (HomologicalComplex.complexOfFunctorsToFunctorToComplex.map f.underlying).naturality g

/-- Evaluated transformations retain the original natural-transformation component. -/
@[simp]
lemma asFunctorHom_app_f {M N : MixedComplex (J ⥤ C)} (f : M ⟶ N) (j : J) (n : ℕ) :
    ((asFunctorHom f).app j).underlying.f n = (f.underlying.f n).app j := rfl

/-- The native forward conversion extends to the actual mixed-complex category. -/
def functorCategoryForward : MixedComplex (J ⥤ C) ⥤ (J ⥤ MixedComplex C) where
  obj := asFunctor
  map := asFunctorHom
  map_id M := by
    apply NatTrans.ext
    funext j
    apply hom_ext
    apply HomologicalComplex.hom_ext
    intro n
    rfl
  map_comp f g := by
    apply NatTrans.ext
    funext j
    apply hom_ext
    apply HomologicalComplex.hom_ext
    intro n
    rfl

/-- Assemble a parameter functor using its original differential and mixed maps. -/
def ofFunctor (D : J ⥤ MixedComplex C) : MixedComplex (J ⥤ C) where
  underlying :=
    { X n := D ⋙ underlyingFunctor C ⋙ HomologicalComplex.eval C (ComplexShape.down ℕ) n
      d n m :=
        { app j := (D.obj j).underlying.d n m
          naturality := fun {j k} (f : j ⟶ k) => (D.map f).underlying.comm n m }
      shape n m h := by
        apply NatTrans.ext
        funext j
        exact (D.obj j).underlying.shape n m h
      d_comp_d' n m k _ _ := by
        apply NatTrans.ext
        funext j
        exact (D.obj j).underlying.d_comp_d n m k }
  B n :=
    { app j := (D.obj j).B n
      naturality := fun {j k} (f : j ⟶ k) => (D.map f).comm_B n }
  B_sq n := by
    apply NatTrans.ext
    funext j
    exact (D.obj j).B_comp_B n
  B_b_zero := by
    apply NatTrans.ext
    funext j
    exact (D.obj j).B_zero_comp_d
  anticomm n := by
    apply NatTrans.ext
    funext j
    exact (D.obj j).B_comp_d_add_d_comp_B n

/-- Assembly retains the original degree object at every parameter. -/
@[simp]
lemma ofFunctor_X_obj (D : J ⥤ MixedComplex C) (n : ℕ) (j : J) :
    ((ofFunctor D).underlying.X n).obj j = (D.obj j).underlying.X n := rfl

/-- Assembly retains the original mixed operator at every parameter. -/
@[simp]
lemma ofFunctor_B_app (D : J ⥤ MixedComplex C) (n : ℕ) (j : J) :
    ((ofFunctor D).B n).app j = (D.obj j).B n := rfl

/-- Assemble the original components of a parameter transformation. -/
def ofFunctorHom {D E : J ⥤ MixedComplex C} (α : D ⟶ E) :
    ofFunctor D ⟶ ofFunctor E where
  underlying :=
    { f n :=
        { app j := (α.app j).underlying.f n
          naturality := fun {j k} (f : j ⟶ k) => by
            change (D.map f).underlying.f n ≫ (α.app k).underlying.f n =
              (α.app j).underlying.f n ≫ (E.map f).underlying.f n
            exact congrArg (fun g : D.obj j ⟶ E.obj k => g.underlying.f n)
              (α.naturality f) }
      comm' n m _ := by
        apply NatTrans.ext
        funext j
        exact (α.app j).underlying.comm n m }
  comm_B' n := by
    apply NatTrans.ext
    funext j
    exact (α.app j).comm_B n

/-- Assembled transformations retain the original mixed-map component. -/
@[simp]
lemma ofFunctorHom_f_app {D E : J ⥤ MixedComplex C} (α : D ⟶ E) (n : ℕ) (j : J) :
    ((ofFunctorHom α).underlying.f n).app j = (α.app j).underlying.f n := rfl

/-- Parameter assembly is functorial on the original mixed transformations. -/
def functorCategoryInverse : (J ⥤ MixedComplex C) ⥤ MixedComplex (J ⥤ C) where
  obj := ofFunctor
  map := ofFunctorHom
  map_id D := by
    apply hom_ext
    apply HomologicalComplex.hom_ext
    intro n
    apply NatTrans.ext
    funext j
    rfl
  map_comp α β := by
    apply hom_ext
    apply HomologicalComplex.hom_ext
    intro n
    apply NatTrans.ext
    funext j
    rfl

/-- Evaluating mixed complexes of functors at the parameter preserves addition of morphisms. -/
instance functorCategoryForward_additive : (functorCategoryForward (J := J) (C := C)).Additive where
  map_add := fun {M N} {f g : M ⟶ N} => by
    apply NatTrans.ext
    funext j
    apply hom_ext
    apply HomologicalComplex.hom_ext
    intro n
    rfl

/-- Assembling parameter functors into mixed complexes preserves addition of morphisms. -/
instance functorCategoryInverse_additive : (functorCategoryInverse (J := J) (C := C)).Additive where
  map_add := fun {D E} {α β : D ⟶ E} => by
    apply hom_ext
    apply HomologicalComplex.hom_ext
    intro n
    apply NatTrans.ext
    funext j
    rfl

end MixedComplex
