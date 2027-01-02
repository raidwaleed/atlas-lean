/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.Algebra.Homology.Hochschild.SymmetricShuffleCoordinates
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Data.ZMod.Basic
public meta import Mathlib.Tactic.FinCases
public meta import Mathlib.Tactic.NormNum

/-!
# The signed symmetric shuffle over ZMod 6

The degree-zero shuffle retains the coefficient of a polynomial over ZMod 6.
The two degree-one words retain their ordered entries, including the minus
sign on the transposed shuffle.
-/

@[expose] public section

noncomputable section

open CategoryTheory
open ModuleCat.Algebra.Hochschild
open ModuleCat.Algebra.Hochschild.Symmetric
open AlgebraicTopology.EilenbergZilber
open scoped TensorProduct BigOperators

namespace MathlibExtTest.Algebra.Homology.HochschildExport

private abbrev R := ZMod 6

private abbrev A := Polynomial R

private abbrev emptyWord : Fin 0 → A := Fin.elim0

private abbrev crossing : Shuffle 1 1 where
  perm := Equiv.swap (0 : Fin 2) 1
  isShuffle := by
    constructor <;> intro i j hij
    · have h : i = j := Subsingleton.elim _ _
      simp [h] at hij
    · have h : i = j := Subsingleton.elim _ _
      simp [h] at hij

example :
    signedRawShuffle R A A 0 0
      ((ULift.up (1 : A) ⊗ₜ[R] PiTensorProduct.tprod R emptyWord) ⊗ₜ[R]
        ((Polynomial.X : A) ⊗ₜ[R] PiTensorProduct.tprod R emptyWord)) =
      (Polynomial.X : A) ⊗ₜ[R] PiTensorProduct.tprod R emptyWord := by
  rw [signedRawShuffle_zero_zero, diagonalRaw_tprod]
  simp only [one_smul]
  exact congrArg (fun word : Fin 0 → A =>
    (Polynomial.X : A) ⊗ₜ[R] PiTensorProduct.tprod R word) (Subsingleton.elim _ _)

example :
    signedRawShuffle R A A 1 1
      ((ULift.up (1 : A) ⊗ₜ[R]
        PiTensorProduct.tprod R (fun _ : Fin 1 => (Polynomial.X : A))) ⊗ₜ[R]
        ((1 : A) ⊗ₜ[R] PiTensorProduct.tprod R (fun _ : Fin 1 => (1 : A)))) =
      ∑ s : Shuffle 1 1, shuffleSignZ s •
        ((1 : A) ⊗ₜ[R] PiTensorProduct.tprod R
          (fun i => Fin.append (fun _ : Fin 1 => (Polynomial.X : A))
            (fun _ : Fin 1 => (1 : A)) (s.perm.symm i))) := by
  simpa only [ULift.down_up, one_smul] using
    signedRawShuffle_tprod R A A 1 1 (ULift.up (1 : A)) (1 : A)
      (fun _ : Fin 1 => (Polynomial.X : A)) (fun _ : Fin 1 => (1 : A))

example : shuffleSignZ crossing = -1 := by
  simp [shuffleSignZ, shuffleSign]

example :
    rawShuffleTerm R A A crossing
      ((ULift.up (1 : A) ⊗ₜ[R]
        PiTensorProduct.tprod R (fun _ : Fin 1 => (Polynomial.X : A))) ⊗ₜ[R]
        ((1 : A) ⊗ₜ[R] PiTensorProduct.tprod R (fun _ : Fin 1 => (1 : A)))) =
      (1 : A) ⊗ₜ[R] PiTensorProduct.tprod R
        (fun i : Fin 2 => if i = 0 then (1 : A) else Polynomial.X) := by
  rw [rawShuffleTerm_tprod]
  simp only [one_smul]
  apply congrArg (fun word : Fin 2 → A => (1 : A) ⊗ₜ[R] PiTensorProduct.tprod R word)
  funext i
  fin_cases i
  · change Fin.append (fun _ : Fin 1 => (Polynomial.X : A))
      (fun _ : Fin 1 => (1 : A)) (Fin.natAdd 1 (0 : Fin 1)) = 1
    exact Fin.append_right _ _ _
  · change Fin.append (fun _ : Fin 1 => (Polynomial.X : A))
      (fun _ : Fin 1 => (1 : A)) (Fin.castAdd 1 (0 : Fin 1)) = Polynomial.X
    exact Fin.append_left _ _ _

end MathlibExtTest.Algebra.Homology.HochschildExport
