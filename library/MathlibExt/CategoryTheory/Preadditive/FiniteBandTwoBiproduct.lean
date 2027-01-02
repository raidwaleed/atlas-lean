/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Authors: @toskua
module

public import MathlibExt.CategoryTheory.Preadditive.CountableProductBand
public import Mathlib.CategoryTheory.Preadditive.Biproducts
import Mathlib.Tactic

/-!
# The original two-coordinate finite band

The product over the half-open interval `[p,p+2)` is the binary biproduct
of its original two coordinates. The comparison retains the two native
product projections.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory

namespace CategoryTheory.Limits.Pi

/-- The original left coordinate of an adjacent two-coordinate band. -/
def finiteBandTwoLeft (p : ℕ) : finiteBandIndex p (p + 2) :=
  ⟨⟨p, by omega⟩, le_rfl⟩

/-- The original right coordinate of an adjacent two-coordinate band. -/
def finiteBandTwoRight (p : ℕ) : finiteBandIndex p (p + 2) :=
  ⟨⟨p + 1, by omega⟩, Nat.le_succ p⟩

/-- Every coordinate of the band is one of its two original coordinates. -/
theorem finiteBandTwo_cases (p : ℕ) (r : finiteBandIndex p (p + 2)) :
    r = finiteBandTwoLeft p ∨ r = finiteBandTwoRight p := by
  have h : r.1.val = p ∨ r.1.val = p + 1 := by
    have := r.1.isLt
    have := r.2
    omega
  rcases h with h | h
  · left
    apply Subtype.ext
    apply Fin.ext
    exact h
  · right
    apply Subtype.ext
    apply Fin.ext
    exact h

/-- The two original coordinates are distinct. -/
theorem finiteBandTwoLeft_ne_right (p : ℕ) : finiteBandTwoLeft p ≠ finiteBandTwoRight p := by
  intro h
  have h' := congrArg (fun r => r.1.val) h
  change p = p + 1 at h'
  omega

variable {C : Type*} [Category* C] [Preadditive C]
  (X : ℕ → C) (p : ℕ)
  [HasProduct (fun r : finiteBandIndex p (p + 2) => X r.1.val)]
  [HasBinaryBiproduct (X p) (X (p + 1))]

/-- The explicit two-coordinate product-to-biproduct comparison and inverse. -/
def finiteBandTwoBiproductIso :
    (∏ᶜ (fun r : finiteBandIndex p (p + 2) => X r.1.val)) ≅ X p ⊞ X (p + 1) := by
  let family : finiteBandIndex p (p + 2) → C := fun r => X r.1.val
  let a : (∏ᶜ family) ⟶ X p ⊞ X (p + 1) :=
    biprod.lift (Pi.π family (finiteBandTwoLeft p)) (Pi.π family (finiteBandTwoRight p))
  let component (r : finiteBandIndex p (p + 2)) : X p ⊞ X (p + 1) ⟶ family r :=
    if h : r = finiteBandTwoLeft p then
      biprod.fst ≫ eqToHom (congrArg family h.symm)
    else
      biprod.snd ≫ eqToHom (congrArg family ((finiteBandTwo_cases p r).resolve_left h).symm)
  let b : X p ⊞ X (p + 1) ⟶ ∏ᶜ family := Pi.lift component
  have aLeft : a ≫ biprod.fst = Pi.π family (finiteBandTwoLeft p) :=
    biprod.lift_fst (X := X p) (Y := X (p + 1))
      (Pi.π family (finiteBandTwoLeft p)) (Pi.π family (finiteBandTwoRight p))
  have aRight : a ≫ biprod.snd = Pi.π family (finiteBandTwoRight p) :=
    biprod.lift_snd (X := X p) (Y := X (p + 1))
      (Pi.π family (finiteBandTwoLeft p)) (Pi.π family (finiteBandTwoRight p))
  have bLeft : b ≫ Pi.π family (finiteBandTwoLeft p) =
      (biprod.fst : X p ⊞ X (p + 1) ⟶ X p) :=
    (Pi.lift_comp_π component (finiteBandTwoLeft p)).trans (by
      simp only [component, dite_eq_left rfl]
      change (biprod.fst : X p ⊞ X (p + 1) ⟶ X p) ≫ eqToHom (rfl : X p = X p) = biprod.fst
      rw [eqToHom_refl, Category.comp_id])
  have bRight : b ≫ Pi.π family (finiteBandTwoRight p) =
      (biprod.snd : X p ⊞ X (p + 1) ⟶ X (p + 1)) :=
    (Pi.lift_comp_π component (finiteBandTwoRight p)).trans (by
      simp only [component, dite_eq_right (finiteBandTwoLeft_ne_right p).symm]
      change (biprod.snd : X p ⊞ X (p + 1) ⟶ X (p + 1)) ≫
        eqToHom (rfl : X (p + 1) = X (p + 1)) = biprod.snd
      rw [eqToHom_refl, Category.comp_id])
  refine ⟨a, b, ?_, ?_⟩
  · apply Pi.hom_ext
    intro r
    rcases finiteBandTwo_cases p r with h | h
    · subst r
      exact (Category.assoc a b (Pi.π family (finiteBandTwoLeft p))).trans
        ((congrArg (fun t : X p ⊞ X (p + 1) ⟶ X p => a ≫ t) bLeft).trans
          (aLeft.trans (Category.id_comp _).symm))
    · subst r
      exact (Category.assoc a b (Pi.π family (finiteBandTwoRight p))).trans
        ((congrArg (fun t : X p ⊞ X (p + 1) ⟶ X (p + 1) => a ≫ t) bRight).trans
          (aRight.trans (Category.id_comp _).symm))
  · apply biprod.hom_ext
    · exact (Category.assoc b a (biprod.fst : X p ⊞ X (p + 1) ⟶ X p)).trans
        ((congrArg (fun t : (∏ᶜ family) ⟶ X p => b ≫ t) aLeft).trans
          (bLeft.trans (Category.id_comp _).symm))
    · exact (Category.assoc b a (biprod.snd : X p ⊞ X (p + 1) ⟶ X (p + 1))).trans
        ((congrArg (fun t : (∏ᶜ family) ⟶ X (p + 1) => b ≫ t) aRight).trans
          (bRight.trans (Category.id_comp _).symm))

/-- The comparison has the original left product projection. -/
@[reassoc (attr := simp)]
theorem finiteBandTwoBiproductIso_hom_fst :
    (finiteBandTwoBiproductIso X p).hom ≫ biprod.fst = Pi.π _ (finiteBandTwoLeft p) := by
  let family : finiteBandIndex p (p + 2) → C := fun r => X r.1.val
  exact biprod.lift_fst (X := X p) (Y := X (p + 1))
    (Pi.π family (finiteBandTwoLeft p)) (Pi.π family (finiteBandTwoRight p))

/-- The comparison has the original right product projection. -/
@[reassoc (attr := simp)]
theorem finiteBandTwoBiproductIso_hom_snd :
    (finiteBandTwoBiproductIso X p).hom ≫ biprod.snd = Pi.π _ (finiteBandTwoRight p) := by
  let family : finiteBandIndex p (p + 2) → C := fun r => X r.1.val
  exact biprod.lift_snd (X := X p) (Y := X (p + 1))
    (Pi.π family (finiteBandTwoLeft p)) (Pi.π family (finiteBandTwoRight p))

end CategoryTheory.Limits.Pi
