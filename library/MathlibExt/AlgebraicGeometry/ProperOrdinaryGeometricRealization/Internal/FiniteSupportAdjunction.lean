/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.ProperOrdinaryGeometricRealization.Internal.DerivedSumTransport
public import MathlibExt.AlgebraicGeometry.ProperOrdinaryGeometricRealization.Internal.FiniteSupportDiagram
public import Mathlib.CategoryTheory.Shift.Adjunction

/-!
# Passing a finite-support test through chart adjunctions

The local hypothesis only concerns summands in the localizing subcategory of one object. If
the restrictions preserve coproducts and take the given tests into that subcategory, it suffices
that the global tests lie in the thick closure of the left adjoints of these local objects.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
@[expose] public noncomputable section

namespace MathlibExt.CategoryTheory.OrdinaryRealization.Internal.FiniteSupport

open _root_.CategoryTheory _root_.CategoryTheory.Limits
open MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DGWeightedEvaluation

universe v u t w s
attribute [local instance] HasDerivedCategory.standard

section Local

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ]
    [Preadditive C] [∀ n : ℤ, (CategoryTheory.shiftFunctor C n).Additive] [Pretriangulated C]

/- `X` is built from `E`, in the sense of `TestBuilt`. -/
def Generated (E X : C) : Prop := TestBuilt (fun _ : PUnit.{t+1} => E) X

/- Maps from `E` to coproducts of objects built from `B` have finite support. -/
def CompactRelative (B E : C) : Prop :=
  ∀ {J : Type t} (V : J → C) (U : C) (ι : ∀ j, V j ⟶ U), IsColimit (Cofan.mk U ι) →
    (∀ j, Generated.{v, u, t} B (V j)) → allShifts ι E

/- Maps from `E` to coproducts of objects built from `E` have finite support. -/
abbrev SelfCompact (E : C) : Prop := CompactRelative.{v, u, t} E E

/- The objects built from `E` are closed under shifts. -/
theorem generated_shift {E X : C} (h : Generated.{v, u, t} E X) (n : ℤ) :
    Generated.{v, u, t} E (X⟦n⟧) := by
  intro P _ _ _ _ hP
  exact P.le_shift n _ (h P hP)

end Local

section Adjunction

variable {C D : Type*} [Category* C] [Category* D] [HasZeroObject C] [HasZeroObject D]
    [HasShift C ℤ] [HasShift D ℤ] [Preadditive C] [Preadditive D]
    [∀ n : ℤ, (CategoryTheory.shiftFunctor C n).Additive]
    [∀ n : ℤ, (CategoryTheory.shiftFunctor D n).Additive] [Pretriangulated C] [Pretriangulated D]
    {F : D ⥤ C} {G : C ⥤ D} [G.CommShift ℤ] [G.IsTriangulated]
    [∀ J : Type t, PreservesColimitsOfShape (Discrete J) G]
    (a : F ⊣ G) {E : D} {I : Type t} {T : I → C}

include a in
private theorem left_support (he : SelfCompact.{_, _, t} E)
    (ht : ∀ i, Generated.{_, _, t} E (G.obj (T i)))
    {J : Type t} (V : J → C) {U : C} (ι : ∀ j, V j ⟶ U) (hc : IsColimit (Cofan.mk _ ι))
    (hv : ∀ j, TestBuilt T (V j)) : allShifts ι (F.obj E) := by
  let := a.leftAdjointCommShift ℤ
  intro n x
  let e := (F.commShiftIso n).app E
  have h := he (fun j => G.obj (V j)) (G.obj U) (fun j => G.map (ι j))
    (isColimitCofanMkObjOfIsColimit G V ι hc) (fun j => DerivedSum.transport G (hv j) ht)
  have hx := (support_of_mate a ι (e.hom ≫ x) (h n _)).pre e.inv
  rwa [Iso.inv_hom_id_assoc] at hx

end Adjunction

section Diagram

variable {A : Type u} [Category.{v} A] [Abelian A] {I : Type t} (T : I → CochainComplex A ℤ)
    [HasColimitsOfSize.{t, t} A] (sums : ∀ J : Type t, DerivedSum.ExactSums A J)
    {L : Type w} {B : L → Type s} [∀ l, Category.{v} (B l)] [∀ l, Abelian (B l)]
    (G : ∀ l, DerivedCategory A ⥤ DerivedCategory (B l)) [∀ l, (G l).CommShift ℤ]
    [∀ l, (G l).IsTriangulated] [∀ l, (G l).IsRightAdjoint]
    [∀ l, ∀ J : Type t, PreservesColimitsOfShape (Discrete J) (G l)]
    (E : ∀ l, DerivedCategory (B l))

include sums in
/- Compactness on built objects can be tested through functors `G l` with left adjoints. -/
theorem compact_via (he : ∀ l, SelfCompact.{_, _, t} (E l))
    (ht : ∀ l i, Generated.{_, _, t} (E l) ((G l).obj (DerivedCategory.Q.obj (T i))))
    (hb : ∀ i, Thick (fun l => (G l).leftAdjoint.obj (E l)) (DerivedCategory.Q.obj (T i))) :
    CompactOnBuilt T := by
  refine compact_on T _ sums hb ?_
  intro J V _ hv n l
  let W (j : J) := DerivedCategory.Q.obj (V j)
  let ι (j : J) := DerivedCategory.Q.map (Sigma.ι V j)
  let H := CategoryTheory.shiftFunctor (DerivedCategory A) n
  have h : IsColimit (Cofan.mk _ ι) := DerivedSum.isColimit (sums J) V
  refine left_support (Adjunction.ofIsRightAdjoint (G l)) (he l) (ht l)
    (fun j => H.obj (W j)) (fun j => H.map (ι j)) (isColimitCofanMkObjOfIsColimit H W ι h) ?_
  intro j P _ _ _ _ hP
  exact P.le_shift n _ (hv j P hP)

end Diagram

end MathlibExt.CategoryTheory.OrdinaryRealization.Internal.FiniteSupport
