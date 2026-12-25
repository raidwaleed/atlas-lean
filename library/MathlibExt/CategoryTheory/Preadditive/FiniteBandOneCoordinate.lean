/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Authors: @toskua
module

public import MathlibExt.CategoryTheory.Preadditive.CountableProductBand
import Mathlib.Tactic

/-! # The original coordinate of a one-column finite band -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory

namespace CategoryTheory.Limits.Pi

/-- The original coordinate of `[p,p+1)`. -/
def finiteBandOneIndex (p : ℕ) : finiteBandIndex p (p + 1) :=
  ⟨⟨p, Nat.lt_succ_self p⟩, le_rfl⟩

/-- Every one-band coordinate is its original coordinate. -/
theorem finiteBandOneIndex_eq (p : ℕ) (r : finiteBandIndex p (p + 1)) :
    r = finiteBandOneIndex p := by
  apply Subtype.ext
  apply Fin.ext
  have := r.1.isLt
  have := r.2
  change r.1.val = p
  omega

variable {C : Type*} [Category* C] [Preadditive C]
  (X : ℕ → C) (p : ℕ)
  [HasProduct (fun r : finiteBandIndex p (p + 1) => X r.1.val)]

/-- The one-band product is its original degree object. -/
def finiteBandOneCoordinateIso :
    (∏ᶜ (fun r : finiteBandIndex p (p + 1) => X r.1.val)) ≅ X p := by
  let family : finiteBandIndex p (p + 1) → C := fun r => X r.1.val
  let projection : (∏ᶜ family) ⟶ X p := Pi.π family (finiteBandOneIndex p)
  let component (r : finiteBandIndex p (p + 1)) : X p ⟶ family r :=
    eqToHom (congrArg family (finiteBandOneIndex_eq p r).symm)
  let inclusion : X p ⟶ ∏ᶜ family := Pi.lift component
  have readout : inclusion ≫ projection = 𝟙 (X p) :=
    (Pi.lift_comp_π component (finiteBandOneIndex p)).trans (by rfl)
  refine ⟨projection, inclusion, ?_, readout⟩
  apply Pi.hom_ext
  intro r
  have hr : r = finiteBandOneIndex p := finiteBandOneIndex_eq p r
  subst r
  change (projection ≫ inclusion) ≫ projection = 𝟙 (∏ᶜ family) ≫ projection
  exact (Category.assoc projection inclusion projection).trans
    ((congrArg (fun g : X p ⟶ X p => projection ≫ g) readout).trans
      ((Category.comp_id projection).trans (Category.id_comp projection).symm))

/-- Its forward map is exactly the original product projection. -/
theorem finiteBandOneCoordinateIso_hom :
    (finiteBandOneCoordinateIso X p).hom = Pi.π _ (finiteBandOneIndex p) := rfl

end CategoryTheory.Limits.Pi
