/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.ProperOrdinaryGeometricRealization.Internal.ModulePointQuasiIso
public import MathlibExt.AlgebraicGeometry.ProperOrdinaryGeometricRealization.Internal.DGInjectiveDetection
public import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
public import Mathlib.CategoryTheory.Preadditive.Injective.Preserves

/-!
# Maps to injective skyscrapers detect zero sheaves of modules

No choice of a small set of points is needed. Map one stalk at a time into an injective
module over its stalk ring and use the skyscraper adjunction.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
@[expose] public noncomputable section

namespace MathlibExt.CategoryTheory.OrdinaryRealization.Internal.ModulePoint

open _root_.CategoryTheory _root_.CategoryTheory.Limits
open MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DGWeightedEvaluation

universe u v

variable {C : Type v} [Category.{u} C] {J : GrothendieckTopology C}
    (R : Sheaf J RingCat.{u}) (p : J.Point.{u})
    [HasSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]

private theorem stalk_zero_of_injectives (M : SheafOfModules.{u} R)
    (h : ∀ (I : SheafOfModules.{u} R) [Injective I] (f : M ⟶ I), f = 0) :
    IsZero ((stalk R p).obj M) := by
  let A := (stalk R p).obj M
  let N := Injective.under A
  let g := Injective.ι A
  have hp : (SheafOfModules.skyscraperModuleFunctor p (R := R)).PreservesInjectiveObjects :=
    Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms (adj R p)
  have e := h ((SheafOfModules.skyscraperModuleFunctor p).obj N) ((adj R p).homEquiv M N g)
  have hg : g = 0 := by
    rw [← ((adj R p).homEquiv M N).symm_apply_apply g, e, Adjunction.homEquiv_symm_apply,
      Functor.map_zero, zero_comp]
  rw [IsZero.iff_id_eq_zero, ← cancel_mono g, Category.id_comp, zero_comp]
  exact hg

/- With enough points, injective sheaves of modules detect zero objects. -/
theorem injectives_detect {P : ObjectProperty J.Point.{u}} (hP : P.IsConservativeFamilyOfPoints) :
    InjectivesDetect (SheafOfModules.{u} R) := by
  intro M h
  have hi : IsIso (0 : M ⟶ M) := by
    apply reflect_iso R hP
    intro x
    rw [(stalk_zero_of_injectives R x.obj M h).eq_of_src ((stalk R x.obj).map (0 : M ⟶ M)) (𝟙 _)]
    infer_instance
  rw [IsZero.iff_id_eq_zero, ← cancel_mono (0 : M ⟶ M), Category.id_comp, zero_comp]

end MathlibExt.CategoryTheory.OrdinaryRealization.Internal.ModulePoint
