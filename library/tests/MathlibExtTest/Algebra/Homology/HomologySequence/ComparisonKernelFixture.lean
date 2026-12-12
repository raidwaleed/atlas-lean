/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import Mathlib.Algebra.Homology.SingleHomology

/-!
# Integral two-term short exact sequences

The complex with differential `d : ℤ → ℤ` in degrees one and zero
sits between the two single complexes. Its connecting map sends the
class of one to the class of `d(1)`. This is proved here for the identity
(`source_connecting`) and for the zero differential (`target_connecting`),
which give different connecting maps on the same integral coefficient objects.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped ZeroObject

set_option backward.isDefEq.respectTransparency false

namespace MathlibExtTest.HomologySequence.ComparisonKernelFixture

abbrev C := ModuleCat.{0} ℤ
abbrev integral : C := ModuleCat.of ℤ ℤ
abbrev shape := ComplexShape.down ℕ
abbrev first : ChainComplex C ℕ := (ChainComplex.single₀ C).obj integral
abbrev third : ChainComplex C ℕ := (HomologicalComplex.single C shape 1).obj integral

def terms : ℕ → C
  | 0 => integral
  | 1 => integral
  | _ + 2 => 0

def differential (d : integral ⟶ integral) : ∀ n, terms (n + 1) ⟶ terms n
  | 0 => d
  | _ + 1 => 0

def twoTerm (d : integral ⟶ integral) : ChainComplex C ℕ :=
  ChainComplex.of terms (differential d) (by intro n; cases n <;> simp [differential])

def inclusion (d : integral ⟶ integral) : first ⟶ twoTerm d :=
  (ChainComplex.fromSingle₀Equiv (twoTerm d) integral).symm (𝟙 integral)

def projection (d : integral ⟶ integral) : twoTerm d ⟶ third :=
  HomologicalComplex.mkHomToSingle (j := 1) (𝟙 integral) (fun i hi => by
    obtain rfl : i = 2 := by simpa using hi.symm
    rw [show (twoTerm d).d 2 1 = 0 from ChainComplex.of_d terms (differential d) 1, zero_comp])

lemma twoTerm_d_one_zero (d : integral ⟶ integral) : (twoTerm d).d 1 0 = d :=
  ChainComplex.of_d terms (differential d) 0

@[simp] lemma inclusion_zero (d : integral ⟶ integral) : (inclusion d).f 0 = 𝟙 integral := by
  simp [inclusion]

@[simp] lemma inclusion_succ (d : integral ⟶ integral) (n : ℕ) :
    (inclusion d).f (n + 1) = 0 := by
  simp [inclusion]

@[simp] lemma projection_one (d : integral ⟶ integral) : (projection d).f 1 = 𝟙 integral := by
  simp [projection, HomologicalComplex.mkHomToSingle_f,
    HomologicalComplex.singleObjXSelf, HomologicalComplex.singleObjXIsoOfEq]
  exact Category.comp_id _

def sequence (d : integral ⟶ integral) : ShortComplex (ChainComplex C ℕ) :=
  ShortComplex.mk (inclusion d) (projection d) (by
    apply HomologicalComplex.to_single_hom_ext
    change (inclusion d).f 1 ≫ (projection d).f 1 = 0
    simp)

def degreeSplitting (d : integral ⟶ integral) (n : ℕ) :
    ((sequence d).map (HomologicalComplex.eval C shape n)).Splitting where
  r := match n with
    | 0 => 𝟙 integral
    | _ + 1 => 0
  s := match n with
    | 0 => 0
    | 1 => 𝟙 integral
    | _ + 2 => 0
  f_r := by
    rcases n with _ | (_ | n)
    · exact (congrArg (fun f => f ≫ 𝟙 integral) (inclusion_zero d)).trans (Category.comp_id _)
    · exact (HomologicalComplex.isZero_single_obj_X shape 0 integral 1 (by simp)).eq_of_src _ _
    · exact (HomologicalComplex.isZero_single_obj_X shape 0 integral (n + 2)
        (by simp)).eq_of_src _ _
  s_g := by
    rcases n with _ | (_ | n)
    · exact (HomologicalComplex.isZero_single_obj_X shape 1 integral 0 (by simp)).eq_of_src _ _
    · exact (congrArg (fun f => 𝟙 integral ≫ f) (projection_one d)).trans (Category.comp_id _)
    · exact (HomologicalComplex.isZero_single_obj_X shape 1 integral (n + 2)
        (by simp)).eq_of_src _ _
  id := by
    rcases n with _ | (_ | n)
    · have h : 𝟙 integral ≫ 𝟙 integral + (0 : integral ⟶ integral) = 𝟙 integral := by simp
      refine Eq.trans ?_ h
      exact congrArg₂ (fun f g : integral ⟶ integral => f + g)
        (congrArg (fun f : integral ⟶ integral => 𝟙 integral ≫ f) (inclusion_zero d)) comp_zero
    · have h : (0 : integral ⟶ integral) + 𝟙 integral ≫ 𝟙 integral = 𝟙 integral := by simp
      refine Eq.trans ?_ h
      exact congrArg₂ (fun f g : integral ⟶ integral => f + g) zero_comp
        (congrArg (fun f : integral ⟶ integral => f ≫ 𝟙 integral) (projection_one d))
    · exact (isZero_zero C).eq_of_src _ _

theorem sequence_shortExact (d : integral ⟶ integral) : (sequence d).ShortExact :=
  HomologicalComplex.shortExact_of_degreewise_shortExact _
    (fun n => (degreeSplitting d n).shortExact)

def firstCycle : integral ⟶ first.cycles 0 :=
  first.liftCycles (𝟙 integral) (shape.next 0) rfl (by simp)

def thirdCycle : integral ⟶ third.cycles 1 :=
  third.liftCycles (𝟙 integral) 0 (shape.next_eq' (show shape.Rel 1 0 from rfl)) (by simp)

def firstClass : integral ⟶ first.homology 0 := firstCycle ≫ first.homologyπ 0
def thirdClass : integral ⟶ third.homology 1 := thirdCycle ≫ third.homologyπ 1

def firstReader : first.homology 0 ⟶ integral :=
  (HomologicalComplex.singleObjHomologySelfIso shape 0 integral).hom

theorem firstClass_reader : firstClass ≫ firstReader = 𝟙 integral := by
  simp [firstClass, firstReader, firstCycle,
    HomologicalComplex.homologyπ_singleObjHomologySelfIso_hom,
    HomologicalComplex.singleObjCyclesSelfIso_hom,
    HomologicalComplex.singleObjXSelf, HomologicalComplex.singleObjXIsoOfEq]

theorem source_connecting :
    thirdClass ≫ (sequence_shortExact (𝟙 integral)).δ 1 0 rfl = firstClass := by
  simpa [thirdClass, thirdCycle, firstClass, firstCycle, sequence] using
    (sequence_shortExact (𝟙 integral)).δ_eq 1 0 rfl
      (𝟙 integral) ((congrArg (fun f => 𝟙 integral ≫ f)
        (HomologicalComplex.single_obj_d shape 1 integral 1 0)).trans
        comp_zero) (𝟙 integral) (by simp [sequence])
      (𝟙 integral) ((Category.id_comp _).trans (twoTerm_d_one_zero (𝟙 integral)).symm)
      (shape.next 0) rfl

theorem target_connecting :
    thirdClass ≫ (sequence_shortExact 0).δ 1 0 rfl = 0 := by
  have h := (sequence_shortExact 0).δ_eq 1 0 rfl
      (𝟙 integral) ((congrArg (fun f => 𝟙 integral ≫ f)
        (HomologicalComplex.single_obj_d shape 1 integral 1 0)).trans
        comp_zero) (𝟙 integral) (by simp [sequence])
      (0 : integral ⟶ integral) (zero_comp.trans (comp_zero.symm.trans
        (congrArg (fun f => 𝟙 integral ≫ f) (twoTerm_d_one_zero 0)).symm))
      (shape.next 0) rfl
  have hz : ∀ (z : integral ⟶ first.cycles 0), z ≫ first.iCycles 0 = 0 → z = 0 := fun z hz =>
    (cancel_mono (first.iCycles 0)).1 (hz.trans zero_comp.symm)
  refine (Category.assoc _ _ _).trans (h.trans ?_)
  refine (congrArg (fun f => f ≫ first.homologyπ 0) (hz _ ?_)).trans zero_comp
  exact first.liftCycles_i _ _ _ _

end MathlibExtTest.HomologySequence.ComparisonKernelFixture
