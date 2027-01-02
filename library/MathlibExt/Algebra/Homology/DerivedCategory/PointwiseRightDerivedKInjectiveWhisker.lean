/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
/-
No code is adapted from AxiomMath/Stacks in this file. It uses the API of
`MathlibExt/Algebra/Homology/DerivedCategory/PointwiseRightDerivedKInjective.lean`,
whose header records adaptation from AxiomMath/Stacks,
StacksFrontier/Algebra/Homology/DerivedCategory/KInjective/Locality.lean,
commit f56a316ddf7a930906d88b78d6f9a2668cffd0cf.
That upstream source is licensed under the Apache License, Version 2.0.
https://www.apache.org/licenses/LICENSE-2.0
-/
module

public import MathlibExt.Algebra.Homology.DerivedCategory.PointwiseRightDerivedKInjective

/-!
# Absoluteness of the pointwise right derived functor under whiskering

Given a functor `G` from the homotopy category, a right derived functor
`RG` with unit `β`, and K-injective resolutions, the postcomposition
`RG ⋙ H` for an arbitrary functor `H` is again a right derived functor,
for the whiskered unit `whiskerRight β H ≫ associator.hom`. The reason
is that the pointwise left Kan extension is computed at a terminal
costructured arrow over the derived image of a K-injective, where the
unit is an isomorphism; applying an arbitrary functor to that terminal
cocone therefore still gives a colimit cocone. This is the
terminal-index argument of Stacks Project Tags 070I and 070K, through
the frozen API of `PointwiseRightDerivedKInjective`.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false

open CategoryTheory CategoryTheory.Limits

namespace DerivedCategory

universe u v w w'

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory C]

local notation "shape" => ComplexShape.up ℤ
local notation "quotient" => HomotopyCategory.quotient C shape
local notation "qis" => HomotopyCategory.quasiIso C shape

variable {D : Type w} [Category* D] {E : Type w'} [Category* E]

/-- Absoluteness of a pointwise right derived functor computed by
K-injective resolutions: for an arbitrary functor `H`, the whiskered
functor `RG ⋙ H` is the right derived functor of `G ⋙ H` for the
whiskered unit. The transformation in the statement is literally
`whiskerRight β H ≫ (Functor.associator _ _ _).hom`. -/
theorem isRightDerivedFunctor_whiskerRight_of_kInjectiveResolutions
    (G : HomotopyCategory C shape ⥤ D) (RG : DerivedCategory C ⥤ D)
    (β : G ⟶ Qh ⋙ RG) [RG.IsRightDerivedFunctor β qis]
    (resolve : ∀ K : CochainComplex C ℤ,
      ∃ (I : CochainComplex C ℤ) (f : K ⟶ I), I.IsKInjective ∧ QuasiIso f)
    (H : D ⥤ E) :
    (RG ⋙ H).IsRightDerivedFunctor
      (Functor.whiskerRight β H ≫ (Functor.associator _ _ _).hom) qis := by
  haveI : G.HasPointwiseRightDerivedFunctor qis :=
    hasPointwiseRightDerivedFunctor_of_kInjectiveResolutions G resolve
  have pointwise : (Functor.LeftExtension.mk (RG ⋙ H)
      (Functor.whiskerRight β H ≫ (Functor.associator _ _ _).hom)).IsPointwiseLeftKanExtension := by
    intro Y
    let K := (HomotopyCategory.quotient_obj_surjective (Qh.objPreimage Y)).choose
    have hK : (quotient).obj K = Qh.objPreimage Y :=
      (HomotopyCategory.quotient_obj_surjective (Qh.objPreimage Y)).choose_spec
    let I := (resolve K).choose
    let f : K ⟶ I := (resolve K).choose_spec.choose
    have hI : I.IsKInjective := (resolve K).choose_spec.choose_spec.1
    have hf : QuasiIso f := (resolve K).choose_spec.choose_spec.2
    letI : I.IsKInjective := hI
    haveI : IsIso (Qh.map ((quotient).map f)) :=
      Localization.inverts Qh qis ((quotient).map f) ((HomotopyCategory.quotient_map_mem_quasiIso_iff f).2 hf)
    have eI : Qh.obj ((quotient).obj K) ≅ Qh.obj ((quotient).obj I) :=
      asIso (Qh.map ((quotient).map f))
    let extension := Functor.LeftExtension.mk (RG ⋙ H)
      (Functor.whiskerRight β H ≫ (Functor.associator _ _ _).hom)
    have hpt : extension.IsPointwiseLeftKanExtensionAt (Qh.obj ((quotient).obj I)) := by
      have hβ : IsIso (β.app ((quotient).obj I)) :=
        isIso_rightDerivedUnit_app_of_kInjective G RG β I
      let t : CostructuredArrow Qh (Qh.obj ((quotient).obj I)) :=
        CostructuredArrow.mk (𝟙 (Qh.obj ((quotient).obj I)))
      have ht : IsTerminal t := kInjectiveCostructuredArrowTerminal I
      refine IsColimit.ofIsoColimit
        (colimitOfDiagramTerminal ht (CostructuredArrow.proj Qh _ ⋙ (G ⋙ H)))
        (Cocone.ext ((H.mapIso (asIso (β.app ((quotient).obj I)))).symm) ?_).symm
      intro j
      have hw : Qh.map (ht.from j).left = j.hom := by
        have h := CostructuredArrow.w (ht.from j)
        exact (Category.comp_id _).symm.trans h
      have hnat := β.naturality (ht.from j).left
      rw [Functor.comp_map, hw] at hnat
      have hι : (Functor.LeftExtension.coconeAt
            (Functor.LeftExtension.mk (RG ⋙ H)
              (Functor.whiskerRight β H ≫ (Functor.associator _ _ _).hom))
            (Qh.obj ((quotient).obj I))).ι.app j =
          H.map (β.app j.left) ≫ H.map (RG.map j.hom) := by
        simp [Functor.LeftExtension.coconeAt]
      rw [hι]
      have hsymm : ((H.mapIso (asIso (β.app ((quotient).obj I)))).symm).hom =
          H.map (inv (β.app ((quotient).obj I))) := by simp
      rw [hsymm]
      simp only [coconeOfDiagramTerminal_ι_app]
      show (H.map (β.app j.left) ≫ H.map (RG.map j.hom)) ≫
          H.map (inv (β.app ((quotient).obj I))) =
        H.map (G.map (ht.from j).left)
      rw [← H.map_comp, ← H.map_comp]
      apply congrArg H.map
      calc (β.app j.left ≫ RG.map j.hom) ≫ inv (β.app ((quotient).obj I))
          = (G.map (ht.from j).left ≫ β.app ((quotient).obj I)) ≫
              inv (β.app ((quotient).obj I)) :=
            congrArg (· ≫ inv (β.app ((quotient).obj I))) hnat.symm
        _ = G.map (ht.from j).left := by
            simp [Category.assoc]
    have eKY : Qh.obj ((quotient).obj K) ≅ Y := by
      rw [hK]
      exact Qh.objObjPreimageIso Y
    exact extension.isPointwiseLeftKanExtensionAtOfIso'
      (extension.isPointwiseLeftKanExtensionAtOfIso' hpt eI.symm) eKY
  rw [Functor.isRightDerivedFunctor_iff_isLeftKanExtension]
  exact pointwise.isLeftKanExtension

end DerivedCategory
