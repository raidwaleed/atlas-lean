/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Author: @toskua -/

module

public import MathlibExt.Algebra.Homology.Hochschild.NonUnital.UnitizationCoordinates
public import MathlibExt.LinearAlgebra.Matrix.ZeroExtension.Trace
public import Mathlib.Algebra.Algebra.Bilinear
public import Mathlib.Data.Matrix.Basis
public meta import Mathlib.Tactic.NormNum

/-! # Original unitization coordinate tests for a nonunital matrix map -/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits
open ModuleCat.Algebra.Hochschild ModuleCat.Algebra.Hochschild.NonUnital
open scoped TensorProduct

namespace MathlibExtTest.HochschildUnitizationMatrixWords

private abbrev A := Matrix (Fin 2) (Fin 2) ℚ
private abbrev B := Matrix (Fin 3) (Fin 3) ℚ
private abbrev U := Unitization ℚ A
private abbrev Q := quotientCarrier ℚ U
private abbrev x : A := Matrix.single 0 1 (1 : ℚ)

private def entry (i j : Fin 2) : A →ₗ[ℚ] ℚ :=
  (LinearMap.proj (R := ℚ) (φ := fun _ : Fin 2 => ℚ) j).comp
    (LinearMap.proj (R := ℚ) (φ := fun _ : Fin 2 => Fin 2 → ℚ) i)
private abbrev oneFactor : TensorPower ℚ 1 Q ≃ₗ[ℚ] Q :=
  PiTensorProduct.subsingletonEquiv (R := ℚ) (s := fun _ : Fin 1 => Q) 0
private def tailEntry (i j : Fin 2) : TensorPower ℚ 1 Q →ₗ[ℚ] ℚ :=
  (entry i j).comp ((unitizationQuotientToOriginal ℚ A).comp oneFactor.toLinearMap)

private theorem tail_value (a : A) (i j : Fin 2) :
    tailEntry i j (PiTensorProduct.tprod ℚ
      (fun _ : Fin 1 => originalToUnitizationQuotient ℚ A a)) = a i j := by
  change entry i j (unitizationQuotientToOriginal ℚ A
    (oneFactor (PiTensorProduct.tprod ℚ
      (fun _ : Fin 1 => originalToUnitizationQuotient ℚ A a)))) = _
  rw [PiTensorProduct.subsingletonEquiv_apply_tprod]
  change entry i j (unitizationQuotientToOriginal ℚ A
    ((unitSubmodule ℚ U).mkQ (Unitization.inr a))) = a i j
  simp only [unitizationQuotientToOriginal_mkQ, Unitization.snd_inr, entry]
  change a i j = a i j
  rfl

private def f : A →ₙₐ[ℚ] B :=
  Matrix.zeroExtendAlgHom (k := ℚ) (A := ℚ) (show 2 ≤ 3 by decide)
example : f 1 ≠ (1 : B) := by
  intro h
  have hv := congrArg (fun m : B => m 2 2) h
  norm_num [f, Matrix.zeroExtendAlgHom_apply, Matrix.zeroExtend_apply] at hv
example : (unitizationMap ℚ A f (Unitization.inl (3 : ℚ) + Unitization.inr x)).fst = 3 := by
  simp only [map_add, unitizationMap_inl, unitizationMap_inr, Unitization.fst_add,
    Unitization.fst_inl, Unitization.fst_inr, add_zero]
example : (unitizationMap ℚ A f (Unitization.inl (3 : ℚ) + Unitization.inr x)).snd 0 1 = 1 := by
  rw [map_add, unitizationMap_inl, unitizationMap_inr]
  norm_num [f, x, Matrix.zeroExtendAlgHom_apply, Matrix.zeroExtend_apply, Matrix.single_apply]

end MathlibExtTest.HochschildUnitizationMatrixWords
