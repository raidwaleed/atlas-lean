/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal.HomologicalAlgebra.ShiftNatural

/-!
# Shifting the first factor of a total complex once more

The shift isomorphism of a total complex in both variables, followed by a map to a fixed complex,
is compatible with one more shift of the first variable.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal.TensorCone
open CategoryTheory CategoryTheory.Limits HomologicalComplex

variable {C₁ C₂ D : Type*} [Category* C₁] [Category* C₂] [Category* D]
  [Abelian C₁] [Abelian C₂] [Abelian D] [∀ J : Type, HasColimitsOfShape (Discrete J) D]
  (F : C₁ ⥤ C₂ ⥤ D) [F.Additive] [∀ X, (F.obj X).Additive]

/- The total complex at two shifted complexes maps to the shifted target. -/
def totTail {P : CochainComplex C₁ ℤ} {L : CochainComplex C₂ ℤ} {R : CochainComplex D ℤ}
    (μ : tot F P L ⟶ R) (p r : ℤ) : tot F (P⟦p⟧) (L⟦r⟧) ⟶ R⟦p + r⟧ :=
  (CochainComplex.mapBifunctorShift₁Iso P (L⟦r⟧) F p).hom ≫
    ((CochainComplex.mapBifunctorShift₂Iso P L F r).hom)⟦p⟧' ≫
      (shiftFunctorAdd' (CochainComplex D ℤ) r p (p + r) (by omega)).inv.app (tot F P L) ≫
        μ⟦p + r⟧'

/- Shifting the first factor once more shifts this map. -/
theorem totTail_shift {P : CochainComplex C₁ ℤ} {L : CochainComplex C₂ ℤ} {R : CochainComplex D ℤ}
    (μ : tot F P L ⟶ R) {m n : ℤ} (r : ℤ) (h : m + 1 = n) (h' : m + r + 1 = n + r) :
    totMap F ((shiftFunctorAdd' (CochainComplex C₁ ℤ) m 1 n h).inv.app P) (𝟙 (L⟦r⟧)) ≫
        totTail F μ n r =
      (shiftIso F (L⟦r⟧) (P⟦m⟧)).hom ≫ (totTail F μ m r)⟦(1 : ℤ)⟧' ≫
        (shiftFunctorAdd' (CochainComplex D ℤ) (m + r) 1 (n + r) h').inv.app R := by
  let G := F.map₂CochainComplex.flip.obj (L⟦r⟧)
  have c : (CochainComplex.mapBifunctorShift₁Iso P (L⟦r⟧) F n).hom =
      totMap F ((shiftFunctorAdd' (CochainComplex C₁ ℤ) m 1 n h).hom.app P) (𝟙 (L⟦r⟧)) ≫
        (CochainComplex.mapBifunctorShift₁Iso (P⟦m⟧) (L⟦r⟧) F 1).hom ≫
        ((CochainComplex.mapBifunctorShift₁Iso P (L⟦r⟧) F m).hom)⟦(1 : ℤ)⟧' ≫
          (shiftFunctorAdd' (CochainComplex D ℤ) m 1 n h).inv.app (tot F P (L⟦r⟧)) := by
    have e := congrArg (fun i => i.hom.app P) (Functor.commShiftIso_add' G h)
    exact e.trans (Functor.CommShift.isoAdd'_hom_app _ _ _ _)
  have i : totMap F ((shiftFunctorAdd' (CochainComplex C₁ ℤ) m 1 n h).inv.app P) (𝟙 (L⟦r⟧)) ≫
      totMap F ((shiftFunctorAdd' (CochainComplex C₁ ℤ) m 1 n h).hom.app P) (𝟙 (L⟦r⟧)) = 𝟙 _ := by
    have e := (G.map_comp ((shiftFunctorAdd' (CochainComplex C₁ ℤ) m 1 n h).inv.app P)
      ((shiftFunctorAdd' (CochainComplex C₁ ℤ) m 1 n h).hom.app P)).symm
    rw [Iso.inv_hom_id_app, G.map_id] at e
    exact e
  have n₁ := (shiftFunctorAdd' (CochainComplex D ℤ) m 1 n h).inv.naturality
    (CochainComplex.mapBifunctorShift₂Iso P L F r).hom
  have n₂ := (shiftFunctorAdd' (CochainComplex D ℤ) (m + r) 1 (n + r) h').inv.naturality μ
  have a := shiftFunctorAdd'_assoc_inv_app (C := CochainComplex D ℤ) r m 1 (m + r) n (n + r)
    (add_comm r m) h (by omega) (tot F P L)
  dsimp only [Functor.comp_map, Functor.comp_obj] at n₁ n₂ a
  simp only [totTail, Functor.map_comp, Category.assoc]
  rw [c]
  simp only [Category.assoc]
  rw [reassoc_of% i, ← reassoc_of% n₁, ← reassoc_of% a, ← n₂]

end MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal.TensorCone
