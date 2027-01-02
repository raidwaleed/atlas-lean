/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/
module

import MathlibExt.Algebra.Homology.Hochschild.SymmetricShuffleCoordinates
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Eval.Defs

/-!
# Native signed shuffles on genuine torsion coefficients

The algebra action is the original polynomial evaluation at zero on
ULift (ZMod 4). The actual product 2 • 3 has a nonzero degree-zero value.
The positive input retains X and X² in the original ordered raw tails.
-/

noncomputable section
open CategoryTheory
open scoped TensorProduct MonoidalCategory BigOperators

namespace MathlibExtTest.HochschildSignedShuffleCoordinates

private abbrev A := Polynomial ℤ
private abbrev M := ULift.{1} (ZMod 4)

local instance : Module A M :=
  Module.compHom M (Polynomial.eval₂RingHom (Int.castRingHom (ZMod 4)) 0)
local instance : MonoidalCategoryStruct (ModuleCat.{1} ℤ) :=
  ModuleCat.UniverseTensor.tensorStructure.{0, 1} (R := ℤ)
local instance : MonoidalCategory (ModuleCat.{1} ℤ) :=
  ModuleCat.UniverseTensor.monoidalCategory.{0, 1} (R := ℤ)
local instance : MonoidalPreadditive (ModuleCat.{1} ℤ) :=
  ModuleCat.UniverseTensor.monoidalPreadditive.{0, 1} (R := ℤ)

-- These are typed coordinate views of the existing pairing, not new pairings.
private def nativePair (p q : ℕ) :
    (ULift.{1} A ⊗[ℤ] TensorPower ℤ p A) ⊗[ℤ]
      (M ⊗[ℤ] TensorPower ℤ q A) →ₗ[ℤ] M ⊗[ℤ] TensorPower ℤ (p + q) A :=
  ((ModuleCat.Algebra.Hochschild.Symmetric.pairing ℤ A M).pair p q).hom

private def coefficientProductZero : M ⊗[ℤ] TensorPower ℤ 0 A :=
  nativePair 0 0
    ((ULift.up (2 : A) ⊗ₜ[ℤ]
      PiTensorProduct.tprod ℤ (fun i : Fin 0 => Fin.elim0 i)) ⊗ₜ[ℤ]
      ((ULift.up (3 : ZMod 4) : M) ⊗ₜ[ℤ]
        PiTensorProduct.tprod ℤ (fun i : Fin 0 => Fin.elim0 i)))

private theorem coefficientProductZero_value :
    coefficientProductZero = (ULift.up (2 : ZMod 4) : M) ⊗ₜ[ℤ]
      PiTensorProduct.tprod ℤ (fun i : Fin 0 => Fin.elim0 i) := by
  have hAction : (2 : A) • (ULift.up (3 : ZMod 4) : M) = ULift.up (2 : ZMod 4) := by
    rw [two_smul]
    decide
  have hEmpty :
      (fun i : Fin 0 => (Fin.elim0 i : A) * (Fin.elim0 i : A)) =
        (fun i : Fin 0 => (Fin.elim0 i : A)) := funext (fun i => Fin.elim0 i)
  have h := ModuleCat.Algebra.Hochschild.Symmetric.pairing_pair_zero_zero_tprod
    ℤ A M (ULift.up (2 : A)) (ULift.up (3 : ZMod 4))
    (fun i : Fin 0 => Fin.elim0 i) (fun i : Fin 0 => Fin.elim0 i)
  change coefficientProductZero =
    ((2 : A) • (ULift.up (3 : ZMod 4) : M)) ⊗ₜ[ℤ]
      PiTensorProduct.tprod ℤ
        (fun i : Fin 0 => (Fin.elim0 i : A) * (Fin.elim0 i : A)) at h
  rw [hAction, hEmpty] at h
  exact h

example : coefficientProductZero ≠ 0 := by
  let e₀ : TensorPower ℤ 0 A ≃ₗ[ℤ] ℤ := PiTensorProduct.isEmptyEquiv (Fin 0)
  let e : (M ⊗[ℤ] TensorPower ℤ 0 A) ≃ₗ[ℤ] M :=
    (TensorProduct.congr (LinearEquiv.refl ℤ M) e₀).trans (TensorProduct.rid ℤ M)
  have hv : e coefficientProductZero = ULift.up (2 : ZMod 4) := by
    rw [coefficientProductZero_value]
    change (TensorProduct.rid ℤ M)
      ((TensorProduct.congr (LinearEquiv.refl ℤ M) e₀)
        (ULift.up (2 : ZMod 4) ⊗ₜ[ℤ]
          PiTensorProduct.tprod ℤ (fun i : Fin 0 => Fin.elim0 i))) = _
    rw [TensorProduct.congr_tmul]
    change (TensorProduct.rid ℤ M)
      (ULift.up (2 : ZMod 4) ⊗ₜ[ℤ]
        PiTensorProduct.isEmptyEquiv (Fin 0)
          (PiTensorProduct.tprod ℤ (fun i : Fin 0 => Fin.elim0 i))) = _
    rw [PiTensorProduct.isEmptyEquiv_apply_tprod, TensorProduct.rid_tmul, one_smul]
  intro hz
  have htwo : (ULift.up (2 : ZMod 4) : M) = 0 :=
    hv.symm.trans ((congrArg e hz).trans (e.map_zero))
  exact (by decide : (ULift.up (2 : ZMod 4) : M) ≠ 0) htwo

private def positiveInput :
    (ULift.{1} A ⊗[ℤ] TensorPower ℤ 1 A) ⊗[ℤ] (M ⊗[ℤ] TensorPower ℤ 1 A) :=
  ((ULift.up (1 : A)) ⊗ₜ[ℤ] PiTensorProduct.tprod ℤ (fun _ : Fin 1 => Polynomial.X)) ⊗ₜ[ℤ]
    ((ULift.up (3 : ZMod 4) : M) ⊗ₜ[ℤ]
      PiTensorProduct.tprod ℤ (fun _ : Fin 1 => Polynomial.X ^ 2))

example : nativePair 1 1 positiveInput =
    ∑ t : AlgebraicTopology.EilenbergZilber.Shuffle 1 1,
      AlgebraicTopology.EilenbergZilber.shuffleSignZ t •
        ((ULift.up (3 : ZMod 4) : M) ⊗ₜ[ℤ] PiTensorProduct.tprod ℤ
          (fun i => Fin.append (fun _ : Fin 1 => Polynomial.X)
            (fun _ : Fin 1 => Polynomial.X ^ 2) (t.perm.symm i))) := by
  have h := ModuleCat.Algebra.Hochschild.Symmetric.pairing_pair_tprod ℤ A M 1 1
    (ULift.up (1 : A)) (ULift.up (3 : ZMod 4))
    (fun _ : Fin 1 => Polynomial.X) (fun _ : Fin 1 => Polynomial.X ^ 2)
  change nativePair 1 1 positiveInput =
    ∑ t : AlgebraicTopology.EilenbergZilber.Shuffle 1 1,
      AlgebraicTopology.EilenbergZilber.shuffleSignZ t •
        (((1 : A) • (ULift.up (3 : ZMod 4) : M)) ⊗ₜ[ℤ] PiTensorProduct.tprod ℤ
          (fun i => Fin.append (fun _ : Fin 1 => Polynomial.X)
            (fun _ : Fin 1 => Polynomial.X ^ 2) (t.perm.symm i))) at h
  rw [one_smul] at h
  exact h

-- Only the actual target is normalized; neither source tail is replaced.
example :
    (((ModuleCat.Algebra.Hochschild.Symmetric.pairing ℤ A M).postcomp
      (ModuleCat.Algebra.Hochschild.Symmetric.normalizationProjection ℤ A M)).pair 1 1).hom
        positiveInput =
      (ModuleCat.Algebra.Hochschild.normalizationLevelMap ℤ A M 2).hom
        (ModuleCat.Algebra.Hochschild.Symmetric.signedRawShuffle ℤ A M 1 1 positiveInput) := by
  have h := ModuleCat.Algebra.Hochschild.Symmetric.pairing_pair_target_normalization ℤ A M 1 1
  exact DFunLike.congr_fun h positiveInput

end MathlibExtTest.HochschildSignedShuffleCoordinates
