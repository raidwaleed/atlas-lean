/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import Mathlib.Algebra.Homology.DerivedCategory.Linear
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLEGT

public import MathlibExt.CategoryTheory.Adjunction.ShiftedHom

/-!
# Shifted morphisms into upper truncations

From a source bounded above by b, postcomposition with the shifted upper
truncation inclusion is an additive equivalence when b + degree ≤ cutoff.
The shift adjunction moves the source by the negative of degree, so the result
follows from the lifting property of upper truncation. A shifted additive
adjunction then gives a comparison with maps out of the left-adjoint source.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace DerivedCategory

section UpperTruncation

variable {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]

local notation "t" => DerivedCategory.TStructure.t (C := C)

/-- From a source lying below the cutoff, composing with the truncation inclusion
is an additive equivalence, with inverse given by the unique truncation lift. -/
def truncLEPostcompAddEquiv (X Y : DerivedCategory C) (cutoff : ℤ) [X.IsLE cutoff] :
    (X ⟶ ((t).truncLE cutoff).obj Y) ≃+ (X ⟶ Y) where
  toFun f := f ≫ ((t).truncLEι cutoff).app Y
  invFun f := (t).liftTruncLE f cutoff
  left_inv f := (t).to_truncLE_obj_ext ((t).liftTruncLE_ι _ _)
  right_inv f := (t).liftTruncLE_ι f cutoff
  map_add' f g := by
    simp only [Preadditive.add_comp]

/-- The shifted equivalence uses the actual inclusion, with the source moved
by `-degree` for the application of the truncation universal property. -/
def truncLEShiftedPostcompAddEquiv (X Y : DerivedCategory C) (bound cutoff degree : ℤ)
    [X.IsLE bound] (h : bound + degree ≤ cutoff) :
    (X ⟶ (((t).truncLE cutoff).obj Y)⟦degree⟧) ≃+ (X ⟶ Y⟦degree⟧) := by
  let adj := ((shiftEquiv (DerivedCategory C) degree).symm).toAdjunction
  have : ((shiftEquiv (DerivedCategory C) degree).symm.functor).Additive := by
    change (shiftFunctor (DerivedCategory C) (-degree)).Additive
    infer_instance
  have : (X⟦-degree⟧).IsLE (bound + degree) :=
    (t).isLE_shift X bound (-degree) (bound + degree) (by omega)
  have : (X⟦-degree⟧).IsLE cutoff :=
    (t).isLE_of_le (X⟦-degree⟧) (bound + degree) cutoff h
  exact (adj.homAddEquiv X (((t).truncLE cutoff).obj Y)).symm.trans
    ((truncLEPostcompAddEquiv (X⟦-degree⟧) Y cutoff).trans (adj.homAddEquiv X Y))

/-- The equivalence acts by postcomposition with the shifted canonical inclusion. -/
theorem truncLEShiftedPostcompAddEquiv_apply (X Y : DerivedCategory C)
    (bound cutoff degree : ℤ) [X.IsLE bound] (h : bound + degree ≤ cutoff)
    (f : X ⟶ (((t).truncLE cutoff).obj Y)⟦degree⟧) :
    truncLEShiftedPostcompAddEquiv X Y bound cutoff degree h f =
      f ≫ (shiftFunctor (DerivedCategory C) degree).map (((t).truncLEι cutoff).app Y) := by
  let adj := ((shiftEquiv (DerivedCategory C) degree).symm).toAdjunction
  change adj.homEquiv X Y
      ((adj.homEquiv X (((t).truncLE cutoff).obj Y)).symm f ≫ ((t).truncLEι cutoff).app Y) = _
  rw [adj.homEquiv_naturality_right]
  exact congrArg (fun g => g ≫ (shiftFunctor (DerivedCategory C) degree).map
    (((t).truncLEι cutoff).app Y))
    ((adj.homEquiv X (((t).truncLE cutoff).obj Y)).apply_symm_apply f)

end UpperTruncation

section Adjunction

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  [HasDerivedCategory C] [HasDerivedCategory D]
  {L : DerivedCategory C ⥤ DerivedCategory D} {R : DerivedCategory D ⥤ DerivedCategory C}
  (adj : L ⊣ R) [L.Additive] [R.CommShift ℤ]

local notation "t" => DerivedCategory.TStructure.t (C := C)

/-- Through the upper cutoff, shifted maps from a bounded-above source into the
right adjoint identify additively with shifted maps from the left-adjoint source. -/
def truncLEShiftedAdjunctionHomAddEquiv (X : DerivedCategory C) (Y : DerivedCategory D)
    (bound cutoff degree : ℤ) [X.IsLE bound] (h : bound + degree ≤ cutoff) :
    (X ⟶ (((t).truncLE cutoff).obj (R.obj Y))⟦degree⟧) ≃+
      (L.obj X ⟶ Y⟦degree⟧) :=
  (truncLEShiftedPostcompAddEquiv X (R.obj Y) bound cutoff degree h).trans
    (adj.shiftedHomAddEquiv X Y degree)

/-- The composite first uses the shifted cutoff inclusion and then the right
adjoint's inverse shift comparison. -/
theorem truncLEShiftedAdjunctionHomAddEquiv_apply
    (X : DerivedCategory C) (Y : DerivedCategory D)
    (bound cutoff degree : ℤ) [X.IsLE bound] (h : bound + degree ≤ cutoff)
    (f : X ⟶ (((t).truncLE cutoff).obj (R.obj Y))⟦degree⟧) :
    truncLEShiftedAdjunctionHomAddEquiv adj X Y bound cutoff degree h f =
      (adj.homEquiv X (Y⟦degree⟧)).symm
        (f ≫ (shiftFunctor (DerivedCategory C) degree).map (((t).truncLEι cutoff).app (R.obj Y)) ≫
          (R.commShiftIso degree).inv.app Y) := by
  rw [truncLEShiftedAdjunctionHomAddEquiv, AddEquiv.trans_apply,
    truncLEShiftedPostcompAddEquiv_apply, CategoryTheory.Adjunction.shiftedHomAddEquiv_apply,
    Category.assoc]

end Adjunction

end DerivedCategory
