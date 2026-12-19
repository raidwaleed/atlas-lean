/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExtTest.Algebra.Homology.MixedJointCyclesModFour
public import MathlibExt.Algebra.Homology.MixedComplex.JointCyclesCoefficients
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Adjunction
public import Mathlib.LinearAlgebra.TensorProduct.Basic

/-!
# Loss of joint-cycle comparison under tensoring

Tensor the ZMod 4 mixed complex with ZMod 2 over the integers. The doubled
mixed operator becomes zero, so every degree-zero tensor is jointly closed.
The tensor image of the original joint-cycle inclusion is zero. A nonzero
joint cycle therefore lies outside the image of the coefficient comparison.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits MixedComplex MixedJointCyclesModFour
open CategoryTheory.MonoidalCategory

namespace MixedJointCyclesTensorLoss

/-- The nonzero coefficient module ZMod 2 over the integers. -/
abbrev T : ModuleCat ℤ := ModuleCat.of ℤ (ZMod 2)

/-- Tensoring on the right by ZMod 2. -/
abbrev F : ModuleCat ℤ ⥤ ModuleCat ℤ := tensorRight T

/-- The mixed complex obtained by tensoring the concrete ZMod 4 example. -/
def image : MixedComplex (ModuleCat ℤ) := F.mapMixedComplex.obj mixed

/-- Reduction from ZMod 4 to ZMod 2 as an integer-linear map. -/
def reduction : ZMod 4 →ₗ[ℤ] ZMod 2 :=
  (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)).toAddMonoidHom.toIntLinearMap

/-- The tensor functional detecting the class of one tensored with one. -/
def tensorDetection : V ⊗ T ⟶ T :=
  ModuleCat.MonoidalCategory.tensorLift (M₁ := V) (M₂ := T) (M₃ := T)
    (fun x y => reduction x * y)
    (by
      intro x x' y
      change reduction (x + x') * y = reduction x * y + reduction x' * y
      rw [map_add, add_mul])
    (by
      intro r x y
      change reduction (r • x) * y = r • (reduction x * y)
      rw [map_smul, smul_mul_assoc])
    (by
      intro x y y'
      change reduction x * (y + y') = reduction x * y + reduction x * y'
      exact mul_add _ _ _)
    (by
      intro r x y
      change reduction x * (r • y) = r • (reduction x * y)
      rw [mul_smul_comm])

open scoped TensorProduct

/-- One tensored with one is nonzero. -/
lemma one_tmul_one_ne_zero :
    ((1 : ZMod 4) ⊗ₜ[ℤ] (1 : ZMod 2)) ≠ 0 := by
  intro h
  have hEval := congrArg (fun x : ↥(V ⊗ T) => tensorDetection.hom x) h
  have hPure :
      tensorDetection.hom ((1 : ZMod 4) ⊗ₜ[ℤ] (1 : ZMod 2)) =
        reduction (1 : ZMod 4) * (1 : ZMod 2) := by
    unfold tensorDetection
    exact ModuleCat.MonoidalCategory.tensorLift_tmul
      (R := ℤ) (M₁ := V) (M₂ := T) (M₃ := T)
      (fun (x : ↥V) (y : ↥T) => reduction x * y) _ _ _ _
      (show ↥V from (1 : ZMod 4)) (show ↥T from (1 : ZMod 2))
  have hZero : reduction (1 : ZMod 4) * (1 : ZMod 2) = (0 : ZMod 2) :=
    Eq.trans hPure.symm (Eq.trans hEval tensorDetection.hom.map_zero)
  have hOne : reduction (1 : ZMod 4) = (1 : ZMod 2) := by
    let q := ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)
    change q (1 : ZMod 4) = 1
    exact q.map_one
  exact (show (1 : ZMod 2) ≠ 0 by decide)
    (Eq.trans hOne.symm (Eq.trans (mul_one _).symm hZero))

/-- Twice any ZMod 2 coefficient is zero. -/
lemma two_smul_coefficient (t : ZMod 2) : (2 : ℤ) • t = 0 := by
  exact (show ∀ t : ZMod 2, (2 : ℤ) • t = 0 by decide) t

/-- Two in ZMod 4 tensors to zero against every coefficient. -/
lemma two_tmul (t : ZMod 2) :
    (2 : ZMod 4) ⊗ₜ[ℤ] t = 0 := by
  have h : (2 : ZMod 4) = (2 : ℤ) • (1 : ZMod 4) := by decide
  rw [h, TensorProduct.smul_tmul, two_smul_coefficient, TensorProduct.tmul_zero]

/-- Doubling becomes zero after tensoring. -/
lemma tensor_twice_zero : F.map twice = 0 := by
  change (F.map twice : V ⊗ T ⟶ V ⊗ T) = 0
  apply ModuleCat.MonoidalCategory.tensor_ext
  intro z t
  have hMap : (F.map twice).hom (z ⊗ₜ[ℤ] t) = twice z ⊗ₜ[ℤ] t :=
    ModuleCat.MonoidalCategory.whiskerRight_apply twice T z t
  have hPure : twice z ⊗ₜ[ℤ] t = 0 := by
    have hz : twice z = (2 : ℤ) • z :=
      (show ∀ z : ZMod 4, twice z = (2 : ℤ) • z by decide) z
    rw [hz, TensorProduct.smul_tmul, two_smul_coefficient, TensorProduct.tmul_zero]
  have hZero : (0 : V ⊗ T ⟶ V ⊗ T).hom (z ⊗ₜ[ℤ] t) = 0 := by
    simp only [ModuleCat.hom_zero, LinearMap.zero_apply]
  exact Eq.trans hMap (Eq.trans hPure hZero.symm)

/-- The degree-zero mixed operator in the coefficient complex is zero. -/
lemma image_B_zero : image.B 0 = 0 := by
  change F.map (mixed.B 0 : V ⟶ V) = (0 : V ⊗ T ⟶ V ⊗ T)
  have hMap :
      F.map (mixed.B 0 : V ⟶ V) = F.map twice :=
    congrArg (fun k : V ⟶ V => F.map k) mixed_B_zero
  exact Eq.trans hMap tensor_twice_zero

/-- Jointly closed values in the original degree-zero module are zero or two. -/
lemma original_joint_value (z : ↥(jointCycles (C := ModuleCat.{0} ℤ) mixed 0)) :
    kernel.ι (jointCyclesArrow mixed 0) z = 0 ∨
      kernel.ι (jointCyclesArrow mixed 0) z = (2 : ZMod 4) := by
  let x : ZMod 4 := kernel.ι (jointCyclesArrow mixed 0) z
  have hB : (mixed.B 0 : V ⟶ V) x = (0 : ZMod 4) :=
    congrArg (fun k : jointCycles (C := ModuleCat.{0} ℤ) mixed 0 ⟶ V => k z)
      (jointCycles_ι_B mixed 0)
  have hTwice : twice x = (0 : ZMod 4) :=
    Eq.trans (congrArg (fun k : V ⟶ V => k x) mixed_B_zero).symm hB
  exact (show ∀ x : ZMod 4, twice x = 0 → x = 0 ∨ x = 2 by decide) x hTwice

/-- Tensoring annihilates the original joint-cycle inclusion. -/
lemma tensor_joint_inclusion_zero :
    F.map (kernel.ι (jointCyclesArrow mixed 0)) = 0 := by
  let J := jointCycles (C := ModuleCat.{0} ℤ) mixed 0
  let ι : J ⟶ V := kernel.ι (jointCyclesArrow mixed 0)
  change (F.map ι : J ⊗ T ⟶ V ⊗ T) = 0
  apply ModuleCat.MonoidalCategory.tensor_ext
  intro z t
  have hMap : (F.map ι).hom (z ⊗ₜ[ℤ] t) = ι z ⊗ₜ[ℤ] t :=
    ModuleCat.MonoidalCategory.whiskerRight_apply ι T z t
  have hPure : ι z ⊗ₜ[ℤ] t = 0 := by
    change (kernel.ι (jointCyclesArrow mixed 0) z : ZMod 4) ⊗ₜ[ℤ] t = 0
    rcases original_joint_value z with hz | hz
    · rw [hz, TensorProduct.zero_tmul]
    · rw [hz]
      exact two_tmul t
  have hZero : (0 : J ⊗ T ⟶ V ⊗ T).hom (z ⊗ₜ[ℤ] t) = 0 := by
    simp only [ModuleCat.hom_zero, LinearMap.zero_apply]
  exact Eq.trans hMap (Eq.trans hPure hZero.symm)

/-- Both degree-zero operators vanish in the coefficient mixed complex. -/
lemma image_joint_arrow_zero : jointCyclesArrow image 0 = 0 := by
  apply prod.hom_ext
  · simp only [jointCyclesArrow, prod.lift_fst, jointCycles_degreeZero_d, zero_comp]
  · simp only [jointCyclesArrow, prod.lift_snd, image_B_zero, zero_comp]

/-- The tensor of the two unit elements lifts to a joint cycle in the coefficient complex. -/
def imageJointOne : ↥(jointCycles (C := ModuleCat.{0} ℤ) image 0) :=
  (kernel.lift (jointCyclesArrow image 0) (𝟙 (image.underlying.X 0))
    (Eq.trans (Category.id_comp (jointCyclesArrow image 0)) image_joint_arrow_zero))
    ((1 : ZMod 4) ⊗ₜ[ℤ] (1 : ZMod 2))

/-- The chosen target joint cycle retains the nonzero pure tensor. -/
lemma imageJointOne_value :
    kernel.ι (jointCyclesArrow image 0) imageJointOne =
      (1 : ZMod 4) ⊗ₜ[ℤ] (1 : ZMod 2) := by
  let X := image.underlying.X 0
  let x : ↥X := (1 : ZMod 4) ⊗ₜ[ℤ] (1 : ZMod 2)
  let w : (𝟙 X) ≫ jointCyclesArrow image 0 = 0 :=
    Eq.trans (Category.id_comp (jointCyclesArrow image 0)) image_joint_arrow_zero
  let lift := kernel.lift (jointCyclesArrow image 0) (𝟙 X) w
  let ι := kernel.ι (jointCyclesArrow image 0)
  change ι (lift x) = x
  have h :
      (lift ≫ ι) x = (𝟙 X) x :=
    congrArg (fun k : X ⟶ X => k x) (kernel.lift_ι (jointCyclesArrow image 0) (𝟙 X) w)
  exact Eq.trans (ModuleCat.comp_apply lift ι x).symm (Eq.trans h (ModuleCat.id_apply X x))

/-- The target joint-cycle object has a nonzero element. -/
lemma imageJointOne_ne_zero : imageJointOne ≠ 0 := by
  intro h
  let J := jointCycles (C := ModuleCat.{0} ℤ) image 0
  let ι : J ⟶ image.underlying.X 0 := kernel.ι (jointCyclesArrow image 0)
  have hZero : ι imageJointOne = (0 : ↥(image.underlying.X 0)) :=
    Eq.trans (congrArg (fun x : ↥J => ι x) h) ι.hom.map_zero
  exact one_tmul_one_ne_zero (Eq.trans imageJointOne_value.symm hZero)

/-- The canonical joint-cycle coefficient comparison is zero. -/
lemma joint_comparison_zero : jointCyclesCoefficientComparison F mixed 0 = 0 := by
  let J := jointCycles (C := ModuleCat.{0} ℤ) mixed 0
  let J' := jointCycles (C := ModuleCat.{0} ℤ) image 0
  let ι : J' ⟶ image.underlying.X 0 := kernel.ι (jointCyclesArrow image 0)
  let c : F.obj J ⟶ J' := jointCyclesCoefficientComparison F mixed 0
  apply (cancel_mono ι).1
  have hComparison : c ≫ ι = F.map (kernel.ι (jointCyclesArrow mixed 0)) :=
    jointCyclesCoefficientComparison_ι F mixed 0
  have hZero : (0 : F.obj J ⟶ J') ≫ ι = 0 := Limits.zero_comp
  exact Eq.trans hComparison (Eq.trans tensor_joint_inclusion_zero hZero.symm)

/-- The nonzero target joint cycle has no preimage under coefficient comparison. -/
lemma imageJointOne_not_in_comparison :
    ¬ ∃ x : F.obj (jointCycles mixed 0),
      jointCyclesCoefficientComparison F mixed 0 x = imageJointOne := by
  rintro ⟨x, hx⟩
  let J := F.obj (jointCycles (C := ModuleCat.{0} ℤ) mixed 0)
  let J' := jointCycles (C := ModuleCat.{0} ℤ) image 0
  have h := congrArg (fun k : J ⟶ J' => k x) joint_comparison_zero
  have hZero : (0 : J ⟶ J') x = (0 : ↥J') := by
    change (0 : J ⟶ J').hom x = 0
    simp only [ModuleCat.hom_zero, LinearMap.zero_apply]
  exact imageJointOne_ne_zero (Eq.trans hx.symm (Eq.trans h hZero))

/-- The joint-cycle coefficient comparison fails to be an epimorphism. -/
lemma joint_comparison_not_epi : ¬ Epi (jointCyclesCoefficientComparison F mixed 0) := by
  intro h
  have hs := (ModuleCat.epi_iff_surjective _).mp h
  exact imageJointOne_not_in_comparison (hs imageJointOne)

/-- The canonical coefficient comparison is not an isomorphism. -/
lemma joint_comparison_not_isIso :
    ¬ IsIso (jointCyclesCoefficientComparison F mixed 0) := by
  intro h
  let _ : IsIso (jointCyclesCoefficientComparison F mixed 0) := h
  exact joint_comparison_not_epi inferInstance

end MixedJointCyclesTensorLoss
