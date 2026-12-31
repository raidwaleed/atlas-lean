/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions are adapted from AxiomMath/Stacks,
StacksFrontier/Algebra/Homology/DerivedCategory/KInjective/Locality.lean,
commit f56a316ddf7a930906d88b78d6f9a2668cffd0cf.
These cited upstream files name no copyright holder or authors.
Licensed under the Apache License, Version 2.0.
https://www.apache.org/licenses/LICENSE-2.0
-/

-- Author: @toskua
module

public import Mathlib.Algebra.Homology.DerivedCategory.KInjective
public import Mathlib.CategoryTheory.Functor.Derived.PointwiseRightDerived

/-!
# Pointwise right derived functors computed on K-injectives

We use the standard homotopy-to-derived localization. Its bijection on morphisms
into a K-injective complex identifies a terminal object of the indexing category
for the pointwise left Kan extension. Given K-injective resolutions, this yields
a pointwise right derived functor, and its unit is invertible at K-injectives.
This is the terminal-index argument of Stacks Project Tags 070I and 070K.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace DerivedCategory

universe u v w

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory C]

local notation "shape" => ComplexShape.up ℤ
local notation "quotient" => HomotopyCategory.quotient C shape
local notation "qis" => HomotopyCategory.quasiIso C shape

/-- Over the derived image of a K-injective, the identity on that image is
terminal in the indexing category for a pointwise left Kan extension. -/
def kInjectiveCostructuredArrowTerminal (I : CochainComplex C ℤ) [I.IsKInjective] :
    IsTerminal (CostructuredArrow.mk (S := Qh) (𝟙 (Qh.obj ((quotient).obj I)))) :=
  IsTerminal.ofUniqueHom
    (fun c => CostructuredArrow.homMk
      ((CochainComplex.IsKInjective.Qh_map_bijective c.left I).surjective c.hom).choose
      (by simp [((CochainComplex.IsKInjective.Qh_map_bijective c.left I).surjective
        c.hom).choose_spec]))
    (fun c f => by
      ext
      simp only [CostructuredArrow.homMk_left]
      apply (CochainComplex.IsKInjective.Qh_map_bijective c.left I).injective
      rw [((CochainComplex.IsKInjective.Qh_map_bijective c.left I).surjective c.hom).choose_spec]
      simpa using CostructuredArrow.w f)

variable {D : Type w} [Category* D]

/-- If each complex admits a K-injective resolution, any functor from the
homotopy category has a pointwise right derived functor. -/
theorem hasPointwiseRightDerivedFunctor_of_kInjectiveResolutions
    (G : HomotopyCategory C shape ⥤ D)
    (resolve : ∀ K : CochainComplex C ℤ,
      ∃ (I : CochainComplex C ℤ) (f : K ⟶ I), I.IsKInjective ∧ QuasiIso f) :
    G.HasPointwiseRightDerivedFunctor qis := by
  intro X
  obtain ⟨K, rfl⟩ := HomotopyCategory.quotient_obj_surjective X
  obtain ⟨I, f, hI, hf⟩ := resolve K
  let : I.IsKInjective := hI
  rw [G.hasPointwiseRightDerivedFunctorAt_iff_of_mem qis ((quotient).map f)
    ((HomotopyCategory.quotient_map_mem_quasiIso_iff f).2 hf)]
  rw [G.hasPointwiseRightDerivedFunctorAt_iff Qh qis]
  exact ⟨_, colimitOfDiagramTerminal (kInjectiveCostructuredArrowTerminal I) _⟩

/-- A pointwise right derived functor is computed at a K-injective by the
component of its actual Kan-extension unit, not a separately chosen map. -/
theorem isIso_rightDerivedUnit_app_of_kInjective
    (G : HomotopyCategory C shape ⥤ D) [G.HasPointwiseRightDerivedFunctor qis]
    (RG : DerivedCategory C ⥤ D) (unit : G ⟶ Qh ⋙ RG)
    [RG.IsRightDerivedFunctor unit qis] (I : CochainComplex C ℤ) [I.IsKInjective] :
    IsIso (unit.app ((quotient).obj I)) := by
  have pointwise := Functor.isPointwiseLeftKanExtensionOfHasPointwiseRightDerivedFunctor
    (W := qis) (L := Qh) (F' := RG) (α := unit)
  have atI := pointwise (Qh.obj ((quotient).obj I))
  simpa using atI.isIso_ι_app_of_isTerminal _ (kInjectiveCostructuredArrowTerminal I)

end DerivedCategory
