/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import Mathlib.CategoryTheory.Adjunction.Additive
public import Mathlib.CategoryTheory.Shift.CommShift

/-!
# Shifted Hom for an additive adjunction

When the right adjoint commutes with the integer shift, its shift comparison
and the adjunction give an additive equivalence on shifted Hom. The forward
map postcomposes with the inverse shift comparison before applying the
inverse adjunction equivalence.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace CategoryTheory.Adjunction

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
  [HasShift C ℤ] [HasShift D ℤ] {L : C ⥤ D} {R : D ⥤ C}
  (adj : L ⊣ R) [L.Additive] [R.CommShift ℤ]

/-- The shift comparison of the right adjoint transports its additive Hom equivalence. -/
def shiftedHomAddEquiv (X : C) (Y : D) (degree : ℤ) :
    (X ⟶ (R.obj Y)⟦degree⟧) ≃+ (L.obj X ⟶ Y⟦degree⟧) := by
  let comparison := (R.commShiftIso degree).app Y
  let transport : (X ⟶ (R.obj Y)⟦degree⟧) ≃+ (X ⟶ R.obj (Y⟦degree⟧)) :=
    { toEquiv := Iso.homCongr (Iso.refl X) comparison.symm
      map_add' := by
        intro f g
        simp [Iso.homCongr, Preadditive.add_comp] }
  exact transport.trans (adj.homAddEquiv X (Y⟦degree⟧)).symm

/-- The forward map uses the inverse of the right adjoint's shift comparison. -/
theorem shiftedHomAddEquiv_apply (X : C) (Y : D) (degree : ℤ)
    (f : X ⟶ (R.obj Y)⟦degree⟧) :
    adj.shiftedHomAddEquiv X Y degree f =
      (adj.homEquiv X (Y⟦degree⟧)).symm (f ≫ (R.commShiftIso degree).inv.app Y) := by
  simp [shiftedHomAddEquiv, Iso.homCongr]

/-- The shifted equivalence commutes with precomposition in its source object. -/
theorem shiftedHomAddEquiv_natural_source {X X' : C} (a : X' ⟶ X)
    (Y : D) (degree : ℤ) (f : X ⟶ (R.obj Y)⟦degree⟧) :
    adj.shiftedHomAddEquiv X' Y degree (a ≫ f) =
      L.map a ≫ adj.shiftedHomAddEquiv X Y degree f := by
  rw [shiftedHomAddEquiv_apply, shiftedHomAddEquiv_apply, Category.assoc]
  exact adj.homEquiv_naturality_left_symm a _

end CategoryTheory.Adjunction
