/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.ProperOrdinaryGeometricRealization.Internal.HomotopySum

/-!
# Strict models for the triangulated closure of a family

We consider complexes with terms in a prescribed class, and require that maps from every
shift to every complex with terms in that class are computed up to homotopy. The comparison
lifts a derived arrow between models to a genuine chain map, so its usual cone gives a model
of the derived cone.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
@[expose] public noncomputable section

namespace MathlibExt.CategoryTheory.OrdinaryRealization.Internal.StrictModels

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.CategoryTheory.Pretriangulated
open MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DerivedSum
  MathlibExt.CategoryTheory.OrdinaryRealization.Internal.FixedComparison
open _root_.CochainComplex HomologicalComplex
open scoped ZeroObject

universe u v t
attribute [local instance] HasDerivedCategory.standard

variable {A : Type u} [Category.{v} A] [Abelian A] (P : ObjectProperty A)

local notation "H" => HomotopyCategory.quotient A (ComplexShape.up ℤ)

/- All terms of `X` are in `P`. -/
def Terms (X : CochainComplex A ℤ) : Prop := ∀ n, P (X.X n)

/- Terms in `P`, and derived maps to complexes with terms in `P` come from homotopy classes. -/
structure Model (X : CochainComplex A ℤ) : Prop where
  /- The terms lie in `P`. -/
  terms : Terms P X
  /- Homotopy classes to complexes with terms in `P` agree with derived maps. -/
  computes : ∀ Y, Terms P Y → Out DerivedCategory.Qh ((H).obj Y) ((H).obj X)

/- The derived objects represented by a complex with `Model P`. -/
def represented : ObjectProperty (DerivedCategory A) := fun E =>
  ∃ X, Model P X ∧ Nonempty (DerivedCategory.Q.obj X ≅ E)

/- The class `represented P` is closed under isomorphisms. -/
instance representedIso : (represented P).IsClosedUnderIsomorphisms where
  of_iso e h := by
    obtain ⟨X, hx, ⟨a⟩⟩ := h
    exact ⟨X, hx, ⟨a ≪≫ e⟩⟩

variable {P} {X Y : CochainComplex A ℤ}

/- The property `Model P` is closed under shifts. -/
theorem Model.shift (hx : Model P X) (m : ℤ) : Model P (X⟦m⟧) where
  terms i := hx.terms (i + m)
  computes Z hz n := by
    let e := (H).commShiftIso m
    exact out_iso DerivedCategory.Qh ((H).obj Z) ((CategoryTheory.shiftFunctor _ n).mapIso
      (e.app X))
      (out_shift _ _ (hx.computes Z hz) m n)

private instance representedShift (P : ObjectProperty A) :
    (represented P).IsStableUnderShift ℤ where
  isStableUnderShiftBy m := ⟨by
    rintro E ⟨X, hx, ⟨e⟩⟩
    exact ⟨_, hx.shift m,
      ⟨(DerivedCategory.Q.commShiftIso m).app X ≪≫ (CategoryTheory.shiftFunctor _ m).mapIso e⟩⟩⟩

/- A derived map from a model to a complex with terms in `P` comes from a chain map. -/
theorem Model.lift (hx : Model P X) (hy : Terms P Y)
    (a : DerivedCategory.Q.obj X ⟶ DerivedCategory.Q.obj Y) :
    ∃ f : X ⟶ Y, DerivedCategory.Q.map f = a := by
  let e := DerivedCategory.quotientCompQhIso A
  obtain ⟨b, hb⟩ := (hx.computes Y hy).at_zero.2 (e.hom.app X ≫ a ≫ e.inv.app Y)
  obtain ⟨f, rfl⟩ := (H).map_surjective b
  refine ⟨f, ?_⟩
  rw [← cancel_epi (e.hom.app X), ← DerivedCategory.quotientCompQhIso_hom_naturality, hb,
    Category.assoc, Category.assoc, Iso.inv_hom_id_app, Category.comp_id]

/- The property `Model P` is closed under exact coproducts. -/
theorem Model.sum {J : Type t} [HasColimitsOfShape (Discrete J) A] (sums : ExactSums A J)
    [P.IsClosedUnderColimitsOfShape (Discrete J)]
    (V : J → CochainComplex A ℤ) (hv : ∀ j, Model P (V j)) : Model P (∐ V) where
  terms i := P.prop_of_isColimit
    (isColimitOfPreserves (eval A (.up ℤ) i) (colimit.isColimit (Discrete.functor V)))
    (fun j => (hv j.as).terms i)
  computes Y hy := by
    have := preserves_Qh sums
    exact out_coproduct DerivedCategory.Qh ((H).obj Y) (fun j => (H).obj (V j))
      (fun j => (H).map (Sigma.ι V j)) (quotientColimit V) (fun j => (hv j).computes Y hy)

variable [P.IsClosedUnderIsomorphisms] [P.IsClosedUnderBinaryCoproducts]

/- The property `Model P` is closed under mapping cones. -/
theorem Model.cone (hx : Model P X) (hy : Model P Y) (f : X ⟶ Y) : Model P (mappingCone f) where
  terms i := by
    let e := homotopyCofiber.XIsoBiprod f i (i + 1) rfl
    exact P.prop_of_iso ((biprod.isoCoprod _ _).symm ≪≫ e.symm)
      (P.prop_coprod _ _ (hx.terms (i + 1)) (hy.terms i))
  computes Z hz := out_third _ _ _ (HomotopyCategory.mappingCone_triangleh_distinguished f)
    (hx.computes Z hz) (hy.computes Z hz)

private instance representedCone (P : ObjectProperty A) [P.IsClosedUnderIsomorphisms]
    [P.IsClosedUnderBinaryCoproducts] :
    (represented P).IsTriangulatedClosed₃ := by
  apply ObjectProperty.IsTriangulatedClosed₃.mk'
  rintro T hT ⟨X, hx, ⟨e⟩⟩ ⟨Y, hy, ⟨a⟩⟩
  obtain ⟨f, hf⟩ := hx.lift hy.terms (e.hom ≫ T.mor₁ ≫ a.inv)
  let b := isoTriangleOfIso₁₂ _ T (DerivedCategory.mappingCone_triangle_distinguished f) hT e a
    (show DerivedCategory.Q.map f ≫ a.hom = _ by rw [hf, Category.assoc, Category.assoc,
      Iso.inv_hom_id, Category.comp_id])
  exact ⟨_, hx.cone hy f, ⟨Triangle.π₃.mapIso b⟩⟩

/- The class `represented P` is triangulated. -/
instance representedTriangles (P : ObjectProperty A) [P.IsClosedUnderIsomorphisms]
    [P.IsClosedUnderBinaryCoproducts]
    [P.ContainsZero] : (represented P).IsTriangulated where
  exists_zero := by
    let X : CochainComplex A ℤ := 0
    have h : IsZero X := isZero_zero _
    have hm : Model P X := by
      refine ⟨fun i => P.prop_of_isZero ((eval A (.up ℤ) i).map_isZero h), fun Y _ n => ?_⟩
      have hz := (CategoryTheory.shiftFunctor _ n).map_isZero ((H).map_isZero h)
      exact ⟨fun _ _ _ => hz.eq_of_src _ _, fun _ => ⟨0,
        (DerivedCategory.Qh.map_isZero hz).eq_of_src _ _⟩⟩
    exact ⟨_, DerivedCategory.Q.map_isZero h, X, hm, ⟨Iso.refl _⟩⟩
  toIsTriangulatedClosed₂ := ObjectProperty.IsTriangulatedClosed₂.of_isTriangulatedClosed₃

end MathlibExt.CategoryTheory.OrdinaryRealization.Internal.StrictModels
