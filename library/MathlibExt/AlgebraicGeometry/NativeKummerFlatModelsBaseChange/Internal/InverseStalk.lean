/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.NativeKummerFlatModelsBaseChange.Internal.SheafCharts
public import MathlibExt.AlgebraicGeometry.DFEtaleLifts
public import MathlibExt.AlgebraicGeometry.GeometricLogGhosts
import MathlibExt.CategoryTheory.Sites.Point.SkyscraperUnit

/-!
# Geometric stalks of inverse images of sheaves of monoids

The stalk of the inverse image of a sheaf of monoids at a geometric point is the stalk of the
sheaf at the image point. Both functors are left adjoint to the skyscraper functor of the image
point.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option linter.concreteInstances false

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open MathlibExt.AlgebraicGeometry
open EtaleLogDiagrams SmallEtaleGeometry GeometricLogGhosts
open EtaleMonoidInverseImage (liftEquiv liftEquiv_map projectLift)

namespace MathlibExt.AlgebraicGeometry.NativeKummerFlatModelsBaseChange.Internal

variable {Ω : Type} [Field Ω] [IsSepClosed Ω] {X Y : Scheme.{0}} (f : X ⟶ Y)
  (x : Spec (.of Ω) ⟶ X)

private theorem geometricLift_projectLift (U : Y.Etale)
    (b : (point x).fiber.obj ((etaleBaseChange f).obj U)) :
    geometricLift f x U (projectLift x f U b) = b :=
  (liftEquiv x f U).apply_symm_apply b

private theorem map_projectLift {U V : Y.Etale} (i : U ⟶ V)
    (b : (point x).fiber.obj ((etaleBaseChange f).obj U)) :
    (point (x ≫ f)).fiber.map i (projectLift x f U b) =
      projectLift x f V ((point x).fiber.map ((etaleBaseChange f).map i) b) := by
  apply (liftEquiv x f V).injective
  rw [← liftEquiv_map]
  exact (congrArg ((point x).fiber.map ((etaleBaseChange f).map i))
    ((liftEquiv x f U).apply_symm_apply b)).trans ((liftEquiv x f V).apply_symm_apply _).symm

variable [InverseImageTheory.{0}] (F : Sheaf Y.smallEtaleTopology CommMonCat.{1})

/- The stalk of `F` at the image point maps to the stalk of its inverse image. -/
def inverseStalk : stalk (point (x ≫ f)) F ⟶ stalk (point x) ((largePullback f).obj F) :=
  (point (x ≫ f)).presheafFiberDesc (fun U a ↦
    ((largeAdjunction f).unit.app F).hom.app (op U) ≫ germ (point x) _ (geometricLift f x U a)) (by
      intro U V i a
      refine (Category.assoc _ _ _).symm.trans ?_
      refine (congrArg (· ≫ germ (point x) _ (geometricLift f x U a))
        (((largeAdjunction f).unit.app F).hom.naturality i.op)).trans ?_
      refine (Category.assoc _ _ _).trans ?_
      have h : (point x).fiber.map ((etaleBaseChange f).map i) (geometricLift f x U a) =
          geometricLift f x V ((point (x ≫ f)).fiber.map i a) := liftEquiv_map x f i a
      rw [← h]
      exact congrArg (((largeAdjunction f).unit.app F).hom.app (op V) ≫ ·)
        ((point x).toPresheafFiber_w ((etaleBaseChange f).map i) _ _))

theorem germ_inverseStalk (U : Y.Etale) (a : (point (x ≫ f)).fiber.obj U) :
    germ (point (x ≫ f)) F a ≫ inverseStalk f x F =
      ((largeAdjunction f).unit.app F).hom.app (op U) ≫
        germ (point x) _ (geometricLift f x U a) :=
  (point (x ≫ f)).toPresheafFiber_presheafFiberDesc _ _ U a

private def toDirectImage {A : CommMonCat.{1}} (φ : stalk (point x) ((largePullback f).obj F) ⟶ A) :
    F ⟶ ((etaleBaseChange f).sheafPushforwardContinuous CommMonCat.{1} Y.smallEtaleTopology
      X.smallEtaleTopology).obj ((point x).skyscraperSheaf A) :=
  (largeAdjunction f).homEquiv _ _ ((point x).skyscraperSheafAdjunction.homEquiv _ _ φ)

private theorem toDirectImage_app_π {A : CommMonCat.{1}}
    (φ : stalk (point x) ((largePullback f).obj F) ⟶ A) (U : Y.Etale)
    (b : (point x).fiber.obj ((etaleBaseChange f).obj U)) :
    (toDirectImage f x F φ).hom.app (op U) ≫ Pi.π (fun _ ↦ A) b =
      ((largeAdjunction f).unit.app F).hom.app (op U) ≫ germ (point x) _ b ≫ φ := by
  rw [toDirectImage, Adjunction.homEquiv_unit]
  refine (Category.assoc _ _ _).trans ?_
  congr 1
  exact (point x).skyscraperSheafAdjunction_homEquiv_app_π φ _ b

omit [InverseImageTheory.{0}] in
private theorem lift_π {ι : Type} {A B : CommMonCat.{1}} (p : ι → (B ⟶ A)) (b : ι) :
    Pi.lift p ≫ Pi.π (fun _ : ι ↦ A) b = p b := by
  simp

instance isIso_inverseStalk : IsIso (inverseStalk f x F) := by
  rw [isIso_iff_coyoneda_map_bijective]
  intro A
  constructor
  · intro φ φ' h
    apply ((point x).skyscraperSheafAdjunction.homEquiv _ _).injective
    apply ((largeAdjunction f).homEquiv _ _).injective
    change toDirectImage f x F φ = toDirectImage f x F φ'
    apply ObjectProperty.hom_ext
    ext U : 2
    apply Pi.hom_ext
    intro b
    refine (toDirectImage_app_π f x F φ U.unop b).trans
      (Eq.trans ?_ (toDirectImage_app_π f x F φ' U.unop b).symm)
    rw [← geometricLift_projectLift f x U.unop b, ← Category.assoc, ← Category.assoc,
      ← germ_inverseStalk, Category.assoc, Category.assoc]
    exact congrArg _ h
  · intro ψ
    let n : F ⟶ ((etaleBaseChange f).sheafPushforwardContinuous CommMonCat.{1}
        Y.smallEtaleTopology X.smallEtaleTopology).obj ((point x).skyscraperSheaf A) :=
      { hom :=
          { app U := Pi.lift fun b ↦ germ (point (x ≫ f)) F (projectLift x f U.unop b) ≫ ψ
            naturality U V i := by
              apply Pi.hom_ext
              intro b
              refine (Category.assoc _ _ _).trans ?_
              refine (congrArg (F.obj.map i ≫ ·) (lift_π _ b)).trans ?_
              refine (Category.assoc _ _ _).symm.trans ?_
              refine (congrArg (· ≫ ψ) ((point (x ≫ f)).toPresheafFiber_w i.unop _ _)).trans ?_
              rw [map_projectLift]
              refine Eq.trans ?_ (Category.assoc _ _ _).symm
              have h : ((point x).skyscraperPresheaf A).map ((etaleBaseChange f).map i.unop).op ≫
                  Pi.π (fun _ ↦ A) b = Pi.π (fun _ ↦ A)
                    ((point x).fiber.map ((etaleBaseChange f).map i.unop) b) := by
                simp
              refine Eq.trans ?_ (congrArg (Pi.lift _ ≫ ·) h).symm
              exact (lift_π (fun b ↦ germ (point (x ≫ f)) F (projectLift x f U.unop b) ≫ ψ)
                ((point x).fiber.map ((etaleBaseChange f).map i.unop) b)).symm } }
    let φ := ((point x).skyscraperSheafAdjunction.homEquiv _ _).symm
      (((largeAdjunction f).homEquiv _ _).symm n)
    have hφ : toDirectImage f x F φ = n := by
      rw [toDirectImage, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    refine ⟨φ, ?_⟩
    apply (point (x ≫ f)).presheafFiber_hom_ext
    intro U a
    refine (Category.assoc _ _ _).symm.trans ?_
    refine (congrArg (· ≫ φ) (germ_inverseStalk f x F U a)).trans ?_
    refine (Category.assoc _ _ _).trans ?_
    refine (toDirectImage_app_π f x F φ U (geometricLift f x U a)).symm.trans ?_
    rw [hφ]
    refine (lift_π _ _).trans ?_
    exact congrArg (fun b ↦ germ (point (x ≫ f)) F b ≫ ψ) ((liftEquiv x f U).symm_apply_apply a)

end MathlibExt.AlgebraicGeometry.NativeKummerFlatModelsBaseChange.Internal
