/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.CoherentEuler.NegativeTwists

/-!
# Tests for the vanishing of the first cohomology in very negative twists

The theorem for a normal integral scheme, first when all closed points have codimension at least
two, and then on a point, where the structure sheaf is ample and its own tensor inverse, and its
stalk has depth zero.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.MonoidalCategory Filter TopologicalSpace
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries
open _root_.AlgebraicGeometry.Scheme.Modules (IsFrameOn tensorSections)

namespace MathlibExt.AlgebraicGeometry.ModulesCohomology

universe u

variable {X : Scheme.{u}} {l : Type u} [Field l]

-- A normal integral scheme all of whose closed points have codimension at least two.
example (q : X ⟶ Spec (.of l)) [IsProper q] [IsIntegral X] {L M : X.Modules}
    (hX : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x))
    (hdim : ∀ z : X, IsClosed {z} → 2 ≤ Order.coheight z) (hL : IsLineBundle L) (hA : IsAmple L)
    (e : L ⊗ M ≅ structureModule X) :
    ∃ n : ℕ, Subsingleton (H q (twists M (structureModule X) n) 1) :=
  (eventually_subsingleton_H_one_of_isIntegrallyClosed q hX
    (fun z hz hz' ↦ absurd (hdim z hz') (by rw [hz]; decide)) hL hA e).exists

private theorem isFrameOn_unit (U : X.Opens) :
    IsFrameOn (M := structureModule X) (1 : Γ(X, ⊤)) U := fun W hW _ ↦ by
  have h : rs (structureModule X) hW (1 : Γ(X, ⊤)) = (1 : Γ(X, W)) :=
    map_one (X.presheaf.map (homOfLE hW).op).hom
  refine (congrArg Function.Bijective (funext fun g ↦ ?_)).mpr Function.bijective_id
  exact (congrArg (g • ·) h).trans (mul_one g)

-- The structure sheaf of an affine scheme is ample.
private theorem isAmple_structureModule [IsAffine X] : IsAmple (structureModule X) := fun x ↦
  ⟨1, tensorSections (1 : Γ(X, ⊤)) (1 : Γ(X, ⊤)), ⊤, one_pos, Opens.mem_top x, isAffineOpen_top X,
    (isFrameOn_unit ⊤).tensorSections (isFrameOn_unit ⊤), fun _ _ _ _ _ ↦ le_top⟩

-- The theorem on a point, where the structure sheaf is ample and its own tensor inverse.
example : ∀ᶠ n : ℕ in atTop, Subsingleton
    (H (𝟙 (Spec (.of l))) (twists (structureModule _) (structureModule _) n) 1) := by
  have : Subsingleton (Spec (.of l)) := inferInstanceAs (Subsingleton (PrimeSpectrum l))
  refine eventually_subsingleton_H_one_of_isIntegrallyClosed _ (fun x ↦ ?_) (fun z hz ↦ ?_)
    (isLineBundle_structureModule _) isAmple_structureModule (λ_ _)
  · obtain rfl : x = genericPoint (Spec (.of l)) := Subsingleton.elim _ _
    exact inferInstanceAs (IsIntegrallyClosed (Spec (.of l)).functionField)
  · have h : Order.coheight z = 0 := Order.coheight_eq_zero.2 fun y _ ↦ (Subsingleton.elim y z).le
    exact absurd (hz.symm.trans h) one_ne_zero

end MathlibExt.AlgebraicGeometry.ModulesCohomology
