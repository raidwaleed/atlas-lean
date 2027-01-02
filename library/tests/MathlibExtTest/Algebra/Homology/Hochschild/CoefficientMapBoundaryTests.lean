/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.Hochschild.Maps
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Data.ZMod.Basic

/-!
# Hochschild coefficient maps over ℤ/6

Polynomial substitution X ↦ X + 1 gives a nonidentity algebra map and a coefficient
map over a ground ring with zero divisors. These regression cases check the lifted
map on a tensor word, and check that the underlying tensor map `linearMap` commutes
with the Hochschild boundary.
-/

@[expose] public section

noncomputable section

open CategoryTheory
open ModuleCat.Algebra.Hochschild
open scoped TensorProduct

namespace MathlibExtTest.Algebra.Homology.HochschildExport

private abbrev R := ZMod 6

private abbrev A := Polynomial R

private abbrev substitution : A →ₙₐ[R] A :=
  AlgHom.toNonUnitalAlgHom (Polynomial.aeval (Polynomial.X + 1 : A))

private abbrev coefficientSubstitution : A →ₗ[R] A := (substitution : A →ₗ[R] A)

private lemma substitution_X : substitution Polynomial.X = (Polynomial.X + 1 : A) := by
  change Polynomial.aeval (Polynomial.X + 1 : A) Polynomial.X = Polynomial.X + 1
  exact Polynomial.aeval_X _

private lemma substitution_one : substitution (1 : A) = 1 := by
  change Polynomial.aeval (Polynomial.X + 1 : A) (1 : A) = 1
  exact Polynomial.aeval_one _

private lemma substitution_left (a m : A) :
    coefficientSubstitution (a • m) = substitution a • coefficientSubstitution m := by
  change substitution (a * m) = substitution a * substitution m
  exact substitution.map_mul a m

private lemma substitution_right (a m : A) :
    coefficientSubstitution (MulOpposite.op a • m) =
      MulOpposite.op (substitution a) • coefficientSubstitution m := by
  change substitution (m * a) = substitution m * substitution a
  exact substitution.map_mul m a

example : (2 : R) ≠ 0 ∧ (3 : R) ≠ 0 ∧ (2 : R) * 3 = 0 := by decide

example : substitution Polynomial.X = (Polynomial.X + 1 : A) ∧
    substitution Polynomial.X ≠ (Polynomial.X : A) := by
  constructor
  · exact substitution_X
  · rw [substitution_X]
    intro h
    have hOne : (1 : A) = 0 :=
      add_left_cancel (show (Polynomial.X : A) + 1 = Polynomial.X + 0 by
        simpa only [add_zero] using h)
    have hR : (1 : R) = 0 := by
      simpa only [map_one, map_zero] using
        congrArg (Polynomial.aeval (0 : R)) hOne
    exact (by decide : (1 : R) ≠ 0) hR

example :
    ((liftedMap substitution coefficientSubstitution substitution_left substitution_right).f 1).hom
      (ULift.up (Polynomial.X : A) ⊗ₜ[R] PiTensorProduct.tprod R (fun _ : Fin 1 => (1 : A))) =
        ULift.up (Polynomial.X + 1 : A) ⊗ₜ[R]
          PiTensorProduct.tprod R (fun _ : Fin 1 => (1 : A)) := by
  have hHead : coefficientSubstitution (Polynomial.X : A) = Polynomial.X + 1 := by
    change substitution Polynomial.X = Polynomial.X + 1
    exact substitution_X
  have hWord : (fun _ : Fin 1 => substitution (1 : A)) = fun _ : Fin 1 => (1 : A) := by
    funext i
    exact substitution_one
  exact (liftedMap_f_tprod substitution coefficientSubstitution substitution_left
    substitution_right 1 (Polynomial.X : A) (fun _ : Fin 1 => (1 : A))).trans
      (congrArg₂ (fun (m : A) (word : Fin 1 → A) =>
        ULift.up m ⊗ₜ[R] PiTensorProduct.tprod R word) hHead hWord)

example :
    (boundary R A A 1).hom
      (linearMap substitution coefficientSubstitution 2
        ((Polynomial.X : A) ⊗ₜ[R]
          PiTensorProduct.tprod R (fun _ : Fin 2 => (Polynomial.X + 1 : A)))) =
      linearMap substitution coefficientSubstitution 1
        ((boundary R A A 1).hom
          ((Polynomial.X : A) ⊗ₜ[R]
            PiTensorProduct.tprod R (fun _ : Fin 2 => (Polynomial.X + 1 : A)))) := by
  exact DFunLike.congr_fun
    (linearMap_boundary_comm substitution coefficientSubstitution substitution_left
      substitution_right 1) _

end MathlibExtTest.Algebra.Homology.HochschildExport
