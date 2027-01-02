/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.ProperOrdinaryGeometricRealization.Internal.DescendingHomotopy
public import MathlibExt.AlgebraicGeometry.ProperOrdinaryGeometricRealization.Internal.FixedSource

/-!
# Closure of comparison on maps from shifts of a single

The homotopy quotient preserves coproducts of complexes. When these sums preserve
quasi-isomorphisms, passage from the homotopy category to the derived category preserves
the same coproducts. This permits the comparison property in all shifts to be applied
to direct sums of sources.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
@[expose] public noncomputable section

namespace MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DerivedSum

open _root_.CategoryTheory _root_.CategoryTheory.Limits HomologicalComplex
open MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DescendingHomotopy
  MathlibExt.CategoryTheory.OrdinaryRealization.Internal.FixedComparison

universe u v w t
attribute [local instance] HasDerivedCategory.standard

variable {A : Type u} [Category.{v} A] [Abelian A]

local notation "H" => HomotopyCategory.quotient A (ComplexShape.up ℤ)

/- Under `Regular X Y` and `DetectsAt`, homotopy classes from `X` to `Y` are derived maps. -/
theorem single_out [HasExt.{w} A] {X : A} {Y : CochainComplex A ℤ} (h : Regular.{u, v, w} X Y)
    (hd : ∀ n, DetectsAt n X Y) : Out DerivedCategory.Qh ((H).obj Y) ((H).obj (one X 0)) := by
  intro n
  let e := ((HomotopyCategory.singleFunctors A).shiftIso n (-n) 0 (by omega)).app X
  exact out_iso DerivedCategory.Qh ((H).obj Y) e (comparison (-n) h (hd _))

variable {I : Type t} [HasColimitsOfShape (Discrete I) A] (V : I → CochainComplex A ℤ)
    (Z : HomotopyCategory A (.up ℤ))

/- A homotopy class out of a coproduct is zero if it vanishes on each summand. -/
theorem quotient_zero (f : (H).obj (∐ V) ⟶ Z) (hf : ∀ i, (H).map (Sigma.ι V i) ≫ f = 0) : f =
    0 := by
  obtain ⟨Y, rfl⟩ := HomotopyCategory.quotient_obj_surjective Z
  obtain ⟨a, rfl⟩ := (H).map_surjective f
  have e (i : I) : Homotopy (Sigma.ι V i ≫ a) 0 :=
    HomotopyCategory.homotopyOfEq _ _ (by rw [Functor.map_comp, hf, Functor.map_zero])
  rw [HomotopyCategory.eq_of_homotopy _ _ (sumHomotopy _ e), Functor.map_zero]

/- Homotopy classes from the `V i` extend to one from their coproduct. -/
theorem quotient_descend (a : ∀ i, (H).obj (V i) ⟶ Z) :
    ∃ f : (H).obj (∐ V) ⟶ Z, ∀ i, (H).map (Sigma.ι V i) ≫ f = a i := by
  obtain ⟨Y, rfl⟩ := HomotopyCategory.quotient_obj_surjective Z
  choose b hb using fun i => (H).map_surjective (a i)
  exact ⟨(H).map (Sigma.desc b), fun i => by rw [← Functor.map_comp, Sigma.ι_comp_desc, hb]⟩

/- The coproduct of complexes is a coproduct in the homotopy category. -/
def quotientColimit : IsColimit (Cofan.mk ((H).obj (∐ V)) (fun i => (H).map (Sigma.ι V i))) := by
  refine Cofan.IsColimit.mk _ (fun s => (quotient_descend V s.pt s.inj).choose)
    (fun s i => (quotient_descend V s.pt s.inj).choose_spec i) ?_
  intro s m hm
  apply sub_eq_zero.mp
  apply quotient_zero V s.pt
  intro i
  rw [Preadditive.comp_sub, (quotient_descend V s.pt s.inj).choose_spec, ← hm i]
  exact sub_self _

private theorem preserves_quotient : PreservesColimitsOfShape (Discrete I) (H) := by
  have (V : I → CochainComplex A ℤ) : PreservesColimit (Discrete.functor V) (H) :=
    preservesColimit_of_preserves_colimit_cocone (coproductIsCoproduct V)
      ((isColimitMapCoconeCofanMkEquiv (H) V (Sigma.ι V)).symm (quotientColimit V))
  exact preservesColimitsOfShape_of_discrete _

/- Under `ExactSums A I`, the localization functor `Qh` preserves coproducts. -/
theorem preserves_Qh (h : ExactSums A I) :
    PreservesColimitsOfShape (Discrete I) (DerivedCategory.Qh (C := A)) := by
  have ha := preserves_Q h
  have hb := preserves_quotient (I := I) (A := A)
  have := preservesColimitsOfShape_of_natIso (J := Discrete I)
    (DerivedCategory.quotientCompQhIso A).symm
  exact descend_sums (H) DerivedCategory.Qh

end MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DerivedSum
