/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Author: @toskua, Codex -/
module

import MathlibExt.Algebra.Homology.CochainComplex.PositiveEffacement
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.Single

/-!
# Positive effacement of a degree-one integer class

The single cochain complex in degree one has the class represented by `1` in the
integer module. The effacement inclusion takes this cycle to a nonzero representative,
whose class in the target cohomology is zero.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

set_option autoImplicit false

namespace MathlibExtTest.PositiveEffacement

private abbrev C := ModuleCat.{0} ℤ
private abbrev Integers : C := ModuleCat.of ℤ ℤ
private abbrev shape := ComplexShape.up ℕ
private abbrev K : CochainComplex C ℕ := (HomologicalComplex.single C shape 1).obj Integers
private abbrev E := CochainComplex.positiveEffacement K
private abbrev inclusion : K ⟶ E := CochainComplex.positiveEffacementMap K

private def cycleCoordinate : Integers ≅ K.cycles 1 :=
  (HomologicalComplex.singleObjXSelf shape 1 Integers).symm ≪≫
    (K.iCyclesIso 1 2 (shape.next_eq' (show shape.Rel 1 2 from rfl))
      (HomologicalComplex.single_obj_d shape 1 Integers 1 2)).symm

private def sourceCycle : K.cycles 1 := cycleCoordinate.hom.hom (1 : ℤ)

private def sourceRepresentative : K.X 1 := (K.iCycles 1).hom sourceCycle

private def includedRepresentative : E.X 1 := (inclusion.f 1).hom sourceRepresentative

private def targetCycle : E.cycles 1 := (cyclesMap inclusion 1).hom sourceCycle

private lemma apply_ne_zero_of_mono {M N : C} (f : M ⟶ N) [Mono f] {x : M}
    (hx : x ≠ 0) : f.hom x ≠ 0 := by
  intro h
  have injective : Function.Injective f.hom :=
    (ModuleCat.mono_iff_injective f).mp inferInstance
  have h' : f.hom x = f.hom 0 := h.trans (map_zero f.hom).symm
  exact hx (injective h')

private lemma sourceCycle_ne_zero : sourceCycle ≠ 0 :=
  apply_ne_zero_of_mono cycleCoordinate.hom (one_ne_zero : (1 : ℤ) ≠ 0)

example : (K.homologyπ 1).hom sourceCycle ≠ 0 := by
  letI : IsIso (K.homologyπ 1) :=
    K.isIso_homologyπ 0 1 (shape.prev_eq' (show shape.Rel 0 1 from rfl))
      (HomologicalComplex.single_obj_d shape 1 Integers 0 1)
  exact apply_ne_zero_of_mono (K.homologyπ 1) sourceCycle_ne_zero

example : Mono inclusion ∧
    (E.iCycles 1).hom targetCycle = includedRepresentative ∧ includedRepresentative ≠ 0 := by
  refine ⟨CochainComplex.positiveEffacementMap_mono K, ?_, ?_⟩
  · have h := congrArg (fun f : K.cycles 1 ⟶ E.X 1 => f.hom sourceCycle)
      (HomologicalComplex.cyclesMap_i inclusion 1)
    change (E.iCycles 1).hom targetCycle = includedRepresentative at h
    exact h
  · letI : Mono (inclusion.f 1) := by
      change Mono (HomologicalComplex.homotopyCofiber.inrX (𝟙 K) 1)
      exact mono_of_mono_fac (HomologicalComplex.homotopyCofiber.inrX_sndX (𝟙 K) 1)
    have h : sourceRepresentative ≠ 0 :=
      apply_ne_zero_of_mono (K.iCycles 1) sourceCycle_ne_zero
    exact apply_ne_zero_of_mono (inclusion.f 1) h

example : (E.homologyπ 1).hom targetCycle = 0 := by
  have vanishes : homologyMap inclusion 1 = 0 :=
    CochainComplex.positiveEffacementMap_homology_succ_eq_zero K 0
  have h := HomologicalComplex.homologyπ_naturality inclusion 1
  rw [vanishes, comp_zero] at h
  have evaluated := congrArg (fun f : K.cycles 1 ⟶ E.homology 1 => f.hom sourceCycle) h.symm
  change (E.homologyπ 1).hom targetCycle =
    (0 : K.cycles 1 ⟶ E.homology 1).hom sourceCycle at evaluated
  simpa only [ModuleCat.hom_zero, LinearMap.zero_apply] using evaluated

end MathlibExtTest.PositiveEffacement
