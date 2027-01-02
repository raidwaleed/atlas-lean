/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import Mathlib.Algebra.Exact.Basic
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Mathlib.CategoryTheory.Shift.CommShift
public import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLEGT

import Mathlib.Algebra.Homology.DerivedCategory.Linear
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.CategoryTheory.Adjunction.Additive
import Mathlib.CategoryTheory.Triangulated.Yoneda

/-!
# Shifted cone Hom exactness through a cutoff adjunction

In a distinguished triangle with middle object identified with the upper
cutoff of a right-adjoint image, the cutoff property and the shifted
adjunction identify the middle Hom group with Hom in the target category.
Under this identification, the cone map is still induced by the shifted
second arrow of the original triangle.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite

universe uC vC wC uD vD wD

namespace DerivedCategory

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasDerivedCategory.{wC} C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasDerivedCategory.{wD} D]
  {L : DerivedCategory C ⥤ DerivedCategory D} {R : DerivedCategory D ⥤ DerivedCategory C}
  (adj : L ⊣ R) [L.Additive] [R.CommShift ℤ]

local notation "t" => DerivedCategory.TStructure.t (C := C)

/-- Transport the exact shifted Hom pair along the actual cutoff and adjunction
comparison at its middle term. The cone map uses the second arrow of the given
triangle and the inverse of that comparison. -/
theorem shiftedCutoffAdjunctionConeHom_exact (T : Triangle (DerivedCategory C))
    (hT : T ∈ distTriang (DerivedCategory C))
    (X : DerivedCategory C) (Y : DerivedCategory D) (bound cutoff degree : ℤ)
    [X.IsLE bound] (hbound : bound + degree ≤ cutoff)
    (e : T.obj₂ ≅ ((t).truncLE cutoff).obj (R.obj Y)) :
    ∃ Φ : (X ⟶ T.obj₂⟦degree⟧) ≃+ (L.obj X ⟶ Y⟦degree⟧),
      (∀ f : X ⟶ T.obj₂⟦degree⟧,
        Φ f = (adj.homEquiv X (Y⟦degree⟧)).symm
          (f ≫ (shiftFunctor (DerivedCategory C) degree).map e.hom ≫
            (shiftFunctor (DerivedCategory C) degree).map (((t).truncLEι cutoff).app (R.obj Y)) ≫
            (R.commShiftIso degree).inv.app Y)) ∧
      Function.Exact
        (fun f : X ⟶ T.obj₁⟦degree⟧ => Φ (f ≫ (T.mor₁⟦degree⟧')))
        (fun g : L.obj X ⟶ Y⟦degree⟧ => Φ.symm g ≫ (T.mor₂⟦degree⟧')) := by
  let Z := R.obj Y
  let cut := ((t).truncLE cutoff).obj Z
  let ι : cut ⟶ Z := ((t).truncLEι cutoff).app Z
  let move := ((shiftEquiv (DerivedCategory C) degree).symm).toAdjunction
  have : ((shiftEquiv (DerivedCategory C) degree).symm.functor).Additive := by
    change (shiftFunctor (DerivedCategory C) (-degree)).Additive
    infer_instance
  have : (X⟦-degree⟧).IsLE (bound + degree) :=
    (t).isLE_shift X bound (-degree) (bound + degree) (by omega)
  have : (X⟦-degree⟧).IsLE cutoff :=
    (t).isLE_of_le (X⟦-degree⟧) (bound + degree) cutoff hbound
  let lift : ((X⟦-degree⟧) ⟶ cut) ≃+ ((X⟦-degree⟧) ⟶ Z) :=
    { toFun := fun f => f ≫ ι
      invFun := fun f => (t).liftTruncLE f cutoff
      left_inv := fun f => (t).to_truncLE_obj_ext ((t).liftTruncLE_ι _ _)
      right_inv := fun f => (t).liftTruncLE_ι f cutoff
      map_add' := (Preadditive.rightComp (X⟦-degree⟧) ι).map_add }
  let upper : (X ⟶ cut⟦degree⟧) ≃+ (X ⟶ Z⟦degree⟧) :=
    (move.homAddEquiv X cut).symm.trans (lift.trans (move.homAddEquiv X Z))
  have upper_apply (f : X ⟶ cut⟦degree⟧) :
      upper f = f ≫ (shiftFunctor (DerivedCategory C) degree).map ι := by
    change move.homEquiv X Z ((move.homEquiv X cut).symm f ≫ ι) = _
    rw [move.homEquiv_naturality_right]
    exact congrArg (fun g => g ≫ (shiftFunctor (DerivedCategory C) degree).map ι)
      ((move.homEquiv X cut).apply_symm_apply f)
  let before : (X ⟶ T.obj₂⟦degree⟧) ≃+ (X ⟶ cut⟦degree⟧) :=
    { toEquiv := Iso.homCongr (Iso.refl X) ((shiftFunctor (DerivedCategory C) degree).mapIso e)
      map_add' := by
        intro f g
        simp [Iso.homCongr, Preadditive.add_comp] }
  let after : (X ⟶ Z⟦degree⟧) ≃+ (X ⟶ R.obj (Y⟦degree⟧)) :=
    { toEquiv := Iso.homCongr (Iso.refl X) ((R.commShiftIso degree).app Y).symm
      map_add' := by
        intro f g
        simp [Iso.homCongr, Preadditive.add_comp] }
  let Φ := before.trans (upper.trans (after.trans (adj.homAddEquiv X (Y⟦degree⟧)).symm))
  refine ⟨Φ, ?_, ?_⟩
  · intro f
    simp only [Φ, AddEquiv.trans_apply, upper_apply, Adjunction.homAddEquiv_symm_apply]
    simp [before, after, Iso.homCongr, ι, Z, Category.assoc]
  · let H := preadditiveCoyoneda.obj (op X)
    let S := ShortComplex.mk ((H.shift degree).map T.mor₁) ((H.shift degree).map T.mor₂)
      (H.homologySequence_comp T hT degree)
    have hS : S.Exact := H.homologySequence_exact₂ T hT degree
    let f := (Preadditive.rightComp X (T.mor₁⟦degree⟧')).toIntLinearMap
    let g := (Preadditive.rightComp X (T.mor₂⟦degree⟧')).toIntLinearMap
    have hfg : Function.Exact f g := (ShortComplex.ab_exact_iff_function_exact S).mp hS
    change Function.Exact (fun a => Φ (f a)) (fun b => g (Φ.symm b))
    exact (LinearEquiv.conj_exact_iff_exact f g Φ.toIntLinearEquiv).2 hfg

end DerivedCategory
