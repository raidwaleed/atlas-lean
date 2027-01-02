/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal.HomologicalAlgebra.TensorFlip

/-!
# Naturality of the shift of a total complex

The shift isomorphism of the first variable is natural in both variables.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal.TensorCone
open CategoryTheory CategoryTheory.Limits HomologicalComplex CochainComplex

variable {C₁ C₂ D : Type*} [Category* C₁] [Category* C₂] [Category* D]
  [Abelian C₁] [Abelian C₂] [Abelian D] [∀ J : Type, HasColimitsOfShape (Discrete J) D]
  (F : C₁ ⥤ C₂ ⥤ D) [F.Additive] [∀ X, (F.obj X).Additive]

/- The shift isomorphism is natural in both variables. -/
theorem shiftIso_natural {X X' : CochainComplex C₁ ℤ} {Y Y' : CochainComplex C₂ ℤ} (g : X ⟶ X')
    (h : Y ⟶ Y') : totMap F (g⟦(1 : ℤ)⟧') h ≫ (shiftIso F Y' X').hom =
      (shiftIso F Y X).hom ≫ (totMap F g h)⟦(1 : ℤ)⟧' := by
  ext n p q e
  have e : p + q = n := e
  simp [ι_mapBifunctorShift₁Iso_hom_f _ _ _ _ _ _ _ _ (p + 1) (n + 1) rfl rfl,
    ι_mapBifunctorShift₁Iso_hom_f_assoc _ _ _ _ _ _ _ _ (p + 1) (n + 1) rfl rfl]

end MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal.TensorCone
