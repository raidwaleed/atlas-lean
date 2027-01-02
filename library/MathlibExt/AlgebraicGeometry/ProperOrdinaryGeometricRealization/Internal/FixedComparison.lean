/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.ProperOrdinaryGeometricRealization.Internal.BoundedFiltration
public import Mathlib.Algebra.Homology.HomotopyCategory.DegreewiseSplit
public import Mathlib.Algebra.Homology.DerivedCategory.KInjective
public import MathlibExt.CategoryTheory.Triangulated.HomBijective

/-!
# Comparison on maps from a fixed object

For a triangulated functor, bijectivity on maps from a fixed object to all shifts of a
target is preserved by extensions and retracts of the target. For the localization of the
homotopy category this yields a criterion adapted to finite filtrations of complexes.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
@[expose] public noncomputable section

namespace MathlibExt.CategoryTheory.OrdinaryRealization.Internal.FixedComparison

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.CategoryTheory.Pretriangulated
open MathlibExt.CategoryTheory.OrdinaryRealization.Internal.BoundedFiltration
open MathlibExt.CategoryTheory.Triangulated (homBijective homBijective_iff)
open scoped ZeroObject

section Maps

variable {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D) (X : C)

/- `F` is bijective on maps from `X` to `Y`. -/
def At (Y : C) : Prop := Function.Bijective (F.map : (X ⟶ Y) → _)

/- Bijectivity on maps from `X` passes to retracts of the target. -/
theorem retract {Y Z : C} (e : Retract Y Z) (h : At F X Z) : At F X Y := by
  constructor
  · intro a b hab
    change F.map a = F.map b at hab
    rw [← cancel_mono e.i]
    apply h.1
    simp only [F.map_comp, hab]
  · intro f
    obtain ⟨a, ha⟩ := h.2 (f ≫ F.map e.i)
    refine ⟨a ≫ e.r, ?_⟩
    rw [F.map_comp, ha, Category.assoc, ← F.map_comp, e.retract, F.map_id, Category.comp_id]

end Maps

section Complexes

variable {A : Type*} [Category* A] [Abelian A] [HasDerivedCategory A]
    (X : HomotopyCategory A (.up ℤ))

/- The complexes that compute maps from `X` in the derived category. -/
def Computes : ObjectProperty (CochainComplex A ℤ) := fun Y => ∀ n : ℤ,
  At DerivedCategory.Qh X (((HomotopyCategory.quotient A (.up ℤ)).obj Y)⟦n⟧)

/- The complexes computing maps from `X` form a closed class. -/
theorem closed : BoundedFiltration.Closed (Computes X) where
  zero _ hy := (homBijective_iff _ _ _).1 ((homBijective DerivedCategory.Qh X).prop_of_isZero
    ((HomotopyCategory.quotient A (.up ℤ)).map_isZero hy))
  retract r hz n :=
    retract DerivedCategory.Qh X ((r.map (HomotopyCategory.quotient _ _)).map (shiftFunctor _ n))
      (hz n)
  extension S σ hl hr := (homBijective_iff _ _ _).1
    ((homBijective DerivedCategory.Qh X).ext_of_isTriangulatedClosed₂ _
      (CochainComplex.trianglehOfDegreewiseSplit_distinguished S σ)
      ((homBijective_iff _ _ _).2 hl) ((homBijective_iff _ _ _).2 hr))

end Complexes

end MathlibExt.CategoryTheory.OrdinaryRealization.Internal.FixedComparison
