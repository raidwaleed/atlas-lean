/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import Mathlib.CategoryTheory.Abelian.RightDerived
public import MathlibExt.Algebra.Homology.DerivedCategory.AdaptedClass
public import MathlibExt.Algebra.Homology.DerivedCategory.TotalRightDerivedCohomologyUnit
import MathlibExt.Algebra.Homology.DerivedCategory.RightDerivedCochainHomotopyComparison
import MathlibExt.CategoryTheory.Abelian.RightDerived.Additive
import MathlibExt.CategoryTheory.Abelian.RightDerived.HorseshoeData
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# Acyclic objects and the total right derived cochain unit

For an additive left exact functor with enough injectives in its source,
objects with vanishing positive right derived functors form an adapted class.
For the total derived functor the source is a Grothendieck abelian category.
A bounded-below cochain complex with acyclic terms computes its image in the
unbounded derived category by applying the ordinary functor termwise.
The comparison is the canonical cochain unit, so its cohomology retains the
ordinary-to-derived comparison map.
-/

@[expose] public noncomputable section

open CategoryTheory.Limits

universe uC vC uD vD wC wD w

namespace CategoryTheory.Functor

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]

section Ordinary

variable [EnoughInjectives C] (F : C ⥤ D) [F.Additive]

/-- An object is acyclic for an additive functor if its positive ordinary right derived
functors vanish. -/
def rightDerivedAcyclicObjects : ObjectProperty C :=
  fun X => ∀ n : ℕ, IsZero ((F.rightDerived (n + 1)).obj X)

instance : F.rightDerivedAcyclicObjects.IsClosedUnderIsomorphisms where
  of_iso e h := fun n => (h n).of_iso ((F.rightDerived (n + 1)).mapIso e).symm

/-- Every injective object is acyclic for the functor. -/
theorem rightDerivedAcyclicObjects_of_injective (I : C) [Injective I] :
    F.rightDerivedAcyclicObjects I :=
  fun n => F.isZero_rightDerived_obj_injective_succ n I

/-- The long exact sequence gives quotient closure and exactness on the right
when the first term of a short exact sequence is acyclic. -/
theorem rightDerivedAcyclicObjects_isAdapted [PreservesFiniteLimits F] :
    MathlibExt.RightDerivedKInjective.IsAdapted F F.rightDerivedAcyclicObjects where
  zero _ h n := (F.rightDerived (n + 1)).map_isZero h
  biprod X Y hX hY n := by
    let R := F.rightDerived (n + 1)
    let : R.Additive := rightDerived_additive F (n + 1)
    let : PreservesBinaryBiproducts R := preservesBinaryBiproducts_of_preservesBiproducts R
    exact ((biprod_isZero_iff (R.obj X) (R.obj Y)).2 ⟨hX n, hY n⟩).of_iso
      (Functor.mapBiprod R X Y)
  quot S hS h₁ h₂ n := by
    let H := RightDerived.HorseshoeData.ofEndpoints S hS
      (injectiveResolution S.X₁) (injectiveResolution S.X₃)
    have h := (H.longSequence_exact F (n + 1) (n + 2) rfl).exact 1
    exact h.isZero_of_both_zeros ((h₂ n).eq_zero_of_src _) ((h₁ (n + 1)).eq_zero_of_tgt _)
  epi S hS h₁ := by
    let H := RightDerived.HorseshoeData.ofEndpoints S hS
      (injectiveResolution S.X₁) (injectiveResolution S.X₃)
    let : Epi ((F.rightDerived 0).map S.g) :=
      ((H.longSequence_exact F 0 1 rfl).exact 1).epi_f ((h₁ 0).eq_zero_of_tgt _)
    let e := F.rightDerivedZeroIsoSelf
    have he : F.map S.g = e.inv.app S.X₂ ≫ (F.rightDerived 0).map S.g ≫ e.hom.app S.X₃ := by
      simp [e]
    rw [he]
    infer_instance

end Ordinary

section Total

variable [IsGrothendieckAbelian.{w} C] [HasDerivedCategory.{wC} C] [HasDerivedCategory.{wD} D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F]

/-- A bounded-below complex of acyclic terms computes the total right derived functor
via the canonical cochain unit. -/
theorem isIso_totalRightDerivedCochainUnit_of_boundedBelow_acyclic_terms
    (K : CochainComplex C ℤ) (a : ℤ) [K.IsStrictlyGE a]
    (hK : ∀ i : ℤ, F.rightDerivedAcyclicObjects (K.X i)) :
    IsIso (F.totalRightDerivedCochainUnit.app K) := by
  let G := F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh
  let W := HomotopyCategory.quasiIso C (ComplexShape.up ℤ)
  let R := G.totalRightDerived DerivedCategory.Qh W
  let η := G.totalRightDerivedUnit DerivedCategory.Qh W
  let : R.IsRightDerivedFunctor (F.cochainUnitOfHomotopy R η)
      (HomologicalComplex.quasiIso C (ComplexShape.up ℤ)) :=
    F.isRightDerivedFunctor_cochainUnitOfHomotopy R η
  have h : IsIso ((F.cochainUnitOfHomotopy R η).app K) :=
    MathlibExt.RightDerivedKInjective.isIso_unit_of_adapted F
      (F.cochainUnitOfHomotopy R η) F.rightDerivedAcyclicObjects_isAdapted
      (fun I hI => by
        let : Injective I := hI
        exact F.rightDerivedAcyclicObjects_of_injective I) K a hK
  simpa only [cochainUnitOfHomotopy_app, totalRightDerivedCochainUnit_app] using h

/-- Applying cohomology gives the ordinary termwise comparison in every degree. -/
theorem isIso_totalRightDerivedCohomologyUnit_of_boundedBelow_acyclic_terms
    (K : CochainComplex C ℤ) (a : ℤ) [K.IsStrictlyGE a]
    (hK : ∀ i : ℤ, F.rightDerivedAcyclicObjects (K.X i)) (n : ℤ) :
    IsIso (F.totalRightDerivedCohomologyUnit K n) := by
  let : IsIso (F.totalRightDerivedCochainUnit.app K) :=
    F.isIso_totalRightDerivedCochainUnit_of_boundedBelow_acyclic_terms K a hK
  unfold totalRightDerivedCohomologyUnit
  infer_instance

end Total

end CategoryTheory.Functor
