/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.ProperOrdinaryGeometricRealization.Internal.FiniteSupportAdjunction

/-!
# Compactness from a triangulated class of models

A class of models can be closed under cones, shifts and coproducts without being closed under
retracts. Taking the retract closure preserves these properties, and the finite support condition
on maps into sums of models passes to their retracts as well.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
@[expose] public noncomputable section

namespace MathlibExt.CategoryTheory.OrdinaryRealization.Internal.FiniteSupport

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.CategoryTheory.Pretriangulated
open MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DGWeightedEvaluation
open scoped ZeroObject

universe v u t

variable {C : Type u} [Category.{v} C] [Preadditive C]

section Sums

variable {J : Type t} {V W : J → C} {X Y : C} (r : ∀ j, Retract (V j) (W j))
    (ι : ∀ j, V j ⟶ X) (κ : ∀ j, W j ⟶ Y)
    (h : IsColimit (Cofan.mk X ι)) (k : IsColimit (Cofan.mk Y κ))

include r h k in
omit [Preadditive C] in
private theorem sum_retract : ∃ p : Retract X Y, ∀ j, κ j ≫ p.r = (r j).r ≫ ι j := by
  let a := Cofan.IsColimit.desc h fun j => (r j).i ≫ κ j
  let b := Cofan.IsColimit.desc k fun j => (r j).r ≫ ι j
  have ha (j : J) : ι j ≫ a = (r j).i ≫ κ j := Cofan.IsColimit.fac h _ j
  have hb (j : J) : κ j ≫ b = (r j).r ≫ ι j := Cofan.IsColimit.fac k _ j
  refine ⟨⟨a, b, Cofan.IsColimit.hom_ext h _ _ fun j => ?_⟩, hb⟩
  change ι j ≫ a ≫ b = ι j ≫ 𝟙 X
  rw [← Category.assoc, ha, Category.assoc, hb, ← Category.assoc, (r j).retract,
    Category.id_comp, Category.comp_id]

private theorem support_retract (p : Retract X Y) (hp : ∀ j, κ j ≫ p.r = (r j).r ≫ ι j)
    {E : C} (x : E ⟶ X) (hx : Supported κ (x ≫ p.i)) : Supported ι x := by
  obtain ⟨s, hs⟩ := hx
  refine ⟨s, fun a ha => ?_⟩
  have hz := hs (p.r ≫ a ≫ p.i) fun j hj => by
    rw [← Category.assoc, hp, Category.assoc, ← Category.assoc (ι j), ha j hj, zero_comp, comp_zero]
  rw [Category.assoc, ← Category.assoc p.i, p.retract, Category.id_comp,
    ← Category.assoc] at hz
  exact (cancel_mono p.i).1 (hz.trans zero_comp.symm)

/- A colimit over a discrete category, as a coproduct. -/
def asCofan {F : Discrete J ⥤ C} {c : Cocone F} (hc : IsColimit c) :
    IsColimit (Cofan.mk c.pt (fun j : J => c.ι.app ⟨j⟩)) := by
  let e : Discrete.functor (fun j : J => F.obj ⟨j⟩) ≅ F := Discrete.natIso fun _ => Iso.refl _
  refine IsColimit.ofIsoColimit ((IsColimit.precomposeHomEquiv e c).symm hc)
    (Cocone.ext (Iso.refl _) ?_)
  rintro ⟨j⟩
  simp [e]

end Sums

variable [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
    [Pretriangulated C] (P : ObjectProperty C) [P.IsTriangulated] [P.IsClosedUnderIsomorphisms]
    (E : C)

/- Families of objects of `P` have coproducts in `P` for which `E` has finite support. -/
def ModelSums : Prop :=
  ∀ {J : Type t} (V : J → C), (∀ j, P (V j)) → ∃ (X : C) (ι : ∀ j, V j ⟶ X),
    P X ∧ Nonempty (IsColimit (Cofan.mk X ι)) ∧ allShifts ι E

/- The retracts of objects of `P` form a triangulated subcategory. -/
theorem retract_triangles : P.retractClosure.IsTriangulated where
  exists_zero := ⟨0, isZero_zero _, P.le_retractClosure _ P.prop_zero⟩
  isStableUnderShiftBy n := ⟨by
    rintro X ⟨Y, hy, ⟨r⟩⟩
    exact ⟨Y⟦n⟧, P.le_shift n _ hy, ⟨r.map (shiftFunctor C n)⟩⟩⟩
  ext₂' T hT h₁ h₃ := by
    have h : (P.extensionProduct P).retractClosure T.obj₂ :=
      ObjectProperty.extensionProduct_retractClosure_retractClosure_le P P _
        ⟨_, _, T.mor₁, T.mor₂, T.mor₃, hT, h₁, h₃⟩
    apply P.retractClosure.le_isoClosure
    exact ObjectProperty.monotone_retractClosure
      (ObjectProperty.extensionProduct_le_of_isTriangulatedClosed₂ le_rfl le_rfl) _ h

variable {P E}

omit [HasZeroObject C] [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C]
  [P.IsTriangulated] [P.IsClosedUnderIsomorphisms] in
private theorem ModelSums.closure (hs : ModelSums.{v, u, t} P E) (J : Type t) :
    P.retractClosure.IsClosedUnderColimitsOfShape (Discrete J) where
  colimitsOfShape_le := by
    rintro X ⟨d⟩
    let V (j : J) := d.diag.obj ⟨j⟩
    have hv (j : J) : P.retractClosure (V j) := d.prop_diag_obj ⟨j⟩
    choose W hw r using hv
    obtain ⟨Y, κ, hy, ⟨k⟩, -⟩ := hs W hw
    obtain ⟨p, -⟩ := sum_retract (fun j => (r j).some) (fun j => d.ι.app ⟨j⟩) κ
      (asCofan d.isColimit) k
    exact ⟨Y, hy, ⟨p⟩⟩

/- If `P` contains `B`, `ModelSums P E` makes `E` compact relative to `B`. -/
theorem ModelSums.relative {B : C} (hs : ModelSums.{v, u, t} P E) (he : P B) :
    CompactRelative.{v, u, t} B E := by
  have h₁ := retract_triangles P
  have h₂ : P.retractClosure.IsClosedUnderIsomorphisms :=
    ⟨fun e => P.retractClosure.prop_of_retract (Retract.ofIso e.symm)⟩
  have h₃ := hs.closure
  intro J V X ι h hv
  have hr (j : J) : P.retractClosure (V j) := hv j P.retractClosure
    (fun _ => P.le_retractClosure _ he)
  choose W hw r using hr
  obtain ⟨Y, κ, -, ⟨k⟩, hk⟩ := hs W hw
  obtain ⟨p, hp⟩ := sum_retract (fun j => (r j).some) ι κ h k
  exact fun n x => support_retract (fun j => (r j).some) ι κ p hp x (hk n _)

end MathlibExt.CategoryTheory.OrdinaryRealization.Internal.FiniteSupport
