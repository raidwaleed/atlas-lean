/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal.HomologicalAlgebra.PresheafCylinder
public import MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal.HomologicalAlgebra.CylinderTest
public import MathlibExt.Algebra.Homology.HomologicalComplex.SplitExactFunctor
public import Mathlib.CategoryTheory.Abelian.Exact
public import Mathlib.CategoryTheory.Adjunction.Restrict
public import Mathlib.CategoryTheory.Adjunction.Additive
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.Sites.Localization

/-!
# Cylinders of sheaves of modules

The sheafified cylinder is an endofunctor of sheaves of modules with a right adjoint. It preserves
homology, so it keeps acyclic complexes acyclic, and it agrees with the cylinder of presheaves
before sheafification.
-/

set_option autoImplicit false
@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal.Cylinder
open CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex

universe w

variable {C : Type*} [Category.{0} C] {T : C} {R : Type*} [Ring R]

instance cylinder_additive : (cylinder (R := R) T : (Cᵒᵖ ⥤ ModuleCat.{w} R) ⥤ _).Additive where
  map_add {M N φ ψ} := by
    apply NatTrans.ext
    funext U
    apply cylinder_ext
    intro f m
    change ((cylinder T).map (φ + ψ)).app U (cyl M f m) =
      ((cylinder T).map φ).app U (cyl M f m) + ((cylinder T).map ψ).app U (cyl M f m)
    rw [cylinder_app_cyl, cylinder_app_cyl, cylinder_app_cyl]
    exact Finsupp.single_add f _ _

variable (J : GrothendieckTopology C) [HasSheafify J (ModuleCat.{w} R)]

variable (T R) in
/- The cylinder of a sheaf of modules. -/
def sheafCylinder : Sheaf J (ModuleCat.{w} R) ⥤ Sheaf J (ModuleCat.{w} R) :=
  sheafToPresheaf J _ ⋙ cylinder T ⋙ presheafToSheaf J _

instance sheafCylinder_additive : (sheafCylinder.{w} T R J).Additive := by
  unfold sheafCylinder
  infer_instance

instance sheafCylinder_mono : (sheafCylinder.{w} T R J).PreservesMonomorphisms where
  preserves {F F'} f _ := by
    have h₁ : Mono ((sheafToPresheaf J (ModuleCat.{w} R)).map f) := inferInstance
    have h₂ : Mono ((cylinder T).map ((sheafToPresheaf J (ModuleCat.{w} R)).map f)) :=
      cylinder_mono _
    exact (inferInstance : Mono ((presheafToSheaf J (ModuleCat.{w} R)).map
      ((cylinder T).map ((sheafToPresheaf J (ModuleCat.{w} R)).map f))))

variable (T R) in
/- The projection of the cylinder of a sheaf. -/
def sheafProj : sheafCylinder.{w} T R J ⟶ 𝟭 _ :=
  Functor.whiskerLeft (sheafToPresheaf J _) (Functor.whiskerRight (cylinderProj T)
    (presheafToSheaf J _)) ≫ (sheafificationAdjunction J (ModuleCat.{w} R)).counit

lemma sheafProj_app (F : Sheaf J (ModuleCat.{w} R)) :
    (sheafProj T R J).app F = (presheafToSheaf J _).map ((cylinderProj T).app F.obj) ≫
      (sheafificationAdjunction J (ModuleCat.{w} R)).counit.app F := rfl

variable (t : ProductWith T)

/- The right adjoint of the cylinder: precomposition with the product functor. -/
def sheafPath : Sheaf J (ModuleCat.{w} R) ⥤ Sheaf J (ModuleCat.{w} R) :=
  have := t.isContinuous J
  t.functor.sheafPushforwardContinuous (ModuleCat.{w} R) J J

/- **The cylinder of sheaves has a right adjoint.** -/
def sheafCylinderAdj : sheafCylinder.{w} T R J ⊣ sheafPath J t :=
  ((cylinderAdj t).comp (sheafificationAdjunction J (ModuleCat.{w} R))).restrictFullyFaithful
    (fullyFaithfulSheafToPresheaf J _) (Functor.FullyFaithful.id _)
    (Iso.refl _) (Iso.refl _)

instance sheafPath_additive : (sheafPath.{w} (R := R) J t).Additive :=
  (sheafCylinderAdj J t).right_adjoint_additive

include t in
/- The cylinder of sheaves keeps acyclic complexes acyclic. -/
theorem sheafCylinder_acyclic (K : CochainComplex (Sheaf J (ModuleCat.{w} R)) ℤ) (hK : K.Acyclic) :
    (((sheafCylinder.{w} T R J).mapHomologicalComplex (ComplexShape.up ℤ)).obj K).Acyclic := by
  have h₁ : PreservesColimitsOfSize.{0, 0} (sheafCylinder.{w} T R J) :=
    (sheafCylinderAdj J t).leftAdjoint_preservesColimits
  have h₂ : (sheafCylinder.{w} T R J).PreservesHomology :=
    Functor.preservesHomology_of_preservesMonos_and_cokernels _
  exact acyclic_map_of_preservesHomologyOf hK _

variable (T) in
/- The comparison of the cylinder before and after sheafification. -/
def cylinderSheafify : cylinder T ⋙ presheafToSheaf J (ModuleCat.{w} R) ⟶
    presheafToSheaf J _ ⋙ sheafCylinder.{w} T R J where
  app M := (presheafToSheaf J _).map ((cylinder T).map
    ((sheafificationAdjunction J (ModuleCat.{w} R)).unit.app M))
  naturality M N φ := by
    have e := (sheafificationAdjunction J (ModuleCat.{w} R)).unit.naturality φ
    have e' := congrArg (fun a => (presheafToSheaf J _).map ((cylinder T).map a)) e
    simp only [Functor.map_comp] at e'
    exact e'

include t in
/- **Cylinders commute with sheafification.** -/
theorem cylinderSheafify_isIso (M : Cᵒᵖ ⥤ ModuleCat.{w} R) :
    IsIso ((cylinderSheafify T J).app M) := by
  have := t.isContinuous J
  have h := t.functor.W_map_of_adjunction_of_isContinuous J J (cylinder T) (cylinderAdj t)
    (toSheafify J M) (J.W_toSheafify M)
  exact (J.W_iff _).1 h

/- The comparison is compatible with the projections. -/
lemma cylinderSheafify_proj (M : Cᵒᵖ ⥤ ModuleCat.{w} R) :
    (cylinderSheafify T J).app M ≫ (sheafProj T R J).app ((presheafToSheaf J _).obj M) =
      (presheafToSheaf J _).map ((cylinderProj T).app M) := by
  have e := (cylinderProj T).naturality ((sheafificationAdjunction J (ModuleCat.{w} R)).unit.app M)
  have e' := (sheafificationAdjunction J (ModuleCat.{w} R)).left_triangle_components M
  rw [sheafProj_app]
  change (presheafToSheaf J _).map ((cylinder T).map _) ≫ (presheafToSheaf J _).map _ ≫ _ = _
  rw [← Category.assoc, ← Functor.map_comp]
  refine (congrArg (fun a => (presheafToSheaf J _).map a ≫ _) e).trans ?_
  rw [Functor.map_comp, Category.assoc]
  exact (congrArg _ e').trans (Category.comp_id _)

end MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal.Cylinder
