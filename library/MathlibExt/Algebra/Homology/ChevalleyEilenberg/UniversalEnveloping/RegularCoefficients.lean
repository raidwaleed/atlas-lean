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

public import MathlibExt.Algebra.Homology.ChevalleyEilenberg.CoefficientComplex
public import MathlibExt.Algebra.Category.LieModuleCat.Basic
public import MathlibExt.Algebra.Lie.UniversalEnveloping.Augmentation
public import Mathlib.Algebra.Algebra.Operations

/-!
# Regular Lie coefficients of a universal enveloping algebra

Negative right multiplication by the Lie generators makes the universal enveloping algebra a
left Lie module. Left multiplication and the scalar augmentation are Lie-equivariant. The
degree-one Chevalley–Eilenberg boundary in exterior-first coordinates is positive right
multiplication by a generator.
-/

@[expose] public section

noncomputable section

universe u v

open CategoryTheory
open scoped TensorProduct

namespace ChevalleyEilenberg

variable (R : Type u) [CommRing R]
  (L : Type v) [LieRing L] [LieAlgebra R L]

local notation "U" => UniversalEnvelopingAlgebra R L

attribute [local instance] LieRing.ofAssociativeRing

/-- Let R : Type u be a commutative ring, L : Type v an R-Lie algebra, U =
UniversalEnvelopingAlgebra R L, ι : L →ₗ⁅R⁆ U its generator map and ε : U →ₐ[R] R its
augmentation. The additive carrier of U has a LieRingModule structure over L with ⁅x,a⁆ =
−a*ι(x). The Lie module identity follows from associativity and ι(⁅x,y⁆) = ι(x)*ι(y) −
ι(y)*ι(x). -/
@[instance_reducible]
def rightRegularLieRingModule : LieRingModule L U where
  bracket x a := -(a * UniversalEnvelopingAlgebra.ι R x)
  add_lie x y a := by
    change -(a * UniversalEnvelopingAlgebra.ι R (x + y)) =
      -(a * UniversalEnvelopingAlgebra.ι R x) + -(a * UniversalEnvelopingAlgebra.ι R y)
    rw [map_add, mul_add, neg_add]
  lie_add x a b := by
    change -((a + b) * UniversalEnvelopingAlgebra.ι R x) =
      -(a * UniversalEnvelopingAlgebra.ι R x) + -(b * UniversalEnvelopingAlgebra.ι R x)
    rw [add_mul, neg_add]
  leibniz_lie x y a := by
    change -(-(a * UniversalEnvelopingAlgebra.ι R y) * UniversalEnvelopingAlgebra.ι R x) =
      -(a * UniversalEnvelopingAlgebra.ι R ⁅x, y⁆) +
        -(-(a * UniversalEnvelopingAlgebra.ι R x) * UniversalEnvelopingAlgebra.ι R y)
    simp only [neg_mul, neg_neg]
    rw [LieHom.map_lie, LieRing.of_associative_ring_bracket, mul_sub, neg_sub]
    simp only [mul_assoc]
    exact (sub_add_cancel _ _).symm

/-- Let R : Type u be a commutative ring, L : Type v an R-Lie algebra, U =
UniversalEnvelopingAlgebra R L, ι : L →ₗ⁅R⁆ U its generator map and ε : U →ₐ[R] R its
augmentation. With the LieRingModule structure ⁅x,a⁆ = −a*ι(x), U is a LieModule R L U. The
scalar compatibility uses the R-linearity of ι and the central R-algebra action on U. -/
theorem rightRegularLieModule :
    letI := rightRegularLieRingModule R L
    LieModule R L U := by
  let _ := rightRegularLieRingModule R L
  constructor
  · intro r x a
    change -(a * UniversalEnvelopingAlgebra.ι R (r • x)) =
      r • -(a * UniversalEnvelopingAlgebra.ι R x)
    rw [map_smul, mul_smul_comm, smul_neg]
  · intro r x a
    change -((r • a) * UniversalEnvelopingAlgebra.ι R x) =
      r • -(a * UniversalEnvelopingAlgebra.ι R x)
    rw [smul_mul_assoc, smul_neg]

attribute [local instance] rightRegularLieRingModule rightRegularLieModule

attribute [local implicit_reducible] coefficientComplex

/-- Let R : Type u be a commutative ring, L : Type v an R-Lie algebra, U =
UniversalEnvelopingAlgebra R L, ι : L →ₗ⁅R⁆ U its generator map and ε : U →ₐ[R] R its
augmentation. regularCoefficients R L is U in LieModuleCat.{max u v} R L with Lie action ⁅x,a⁆
= −a*ι(x) and its R-algebra module structure. -/
abbrev regularCoefficients : LieModuleCat.{max u v} R L :=
  letI := rightRegularLieRingModule R L
  letI := rightRegularLieModule R L
  LieModuleCat.of R L U

/-- Let R : Type u be a commutative ring, L : Type v an R-Lie algebra, U =
UniversalEnvelopingAlgebra R L, ι : L →ₗ⁅R⁆ U its generator map and ε : U →ₐ[R] R its
augmentation. For x : L and a : regularCoefficients R L, ⁅x,a⁆ = −a*ι(x). -/
@[simp]
theorem regularCoefficients_lie (x : L) (a : regularCoefficients R L) :
    ⁅x, a⁆ = -(a * UniversalEnvelopingAlgebra.ι R x) := rfl

/-- Let R : Type u be a commutative ring, L : Type v an R-Lie algebra, U =
UniversalEnvelopingAlgebra R L, ι : L →ₗ⁅R⁆ U its generator map and ε : U →ₐ[R] R its
augmentation. For a : U, regularCoefficientsLeftMap a : regularCoefficients R L →ₗ⁅R,L⁆
regularCoefficients R L sends b to a*b. It is Lie-equivariant because a*(−b*ι(x)) =
−(a*b)*ι(x). -/
def regularCoefficientsLeftMap (a : U) :
    regularCoefficients R L →ₗ⁅R,L⁆ regularCoefficients R L where
  toLinearMap := (Algebra.lmul R U) a
  map_lie' := by
    intro x b
    change a * -(b * UniversalEnvelopingAlgebra.ι R x) =
      -((a * b) * UniversalEnvelopingAlgebra.ι R x)
    rw [mul_neg, mul_assoc]

/-- Let R : Type u be a commutative ring, L : Type v an R-Lie algebra, U =
UniversalEnvelopingAlgebra R L, ι : L →ₗ⁅R⁆ U its generator map and ε : U →ₐ[R] R its
augmentation. For a : U and b : regularCoefficients R L, regularCoefficientsLeftMap a sends b
to a*b. -/
@[simp]
theorem regularCoefficientsLeftMap_apply (a : U) (b : regularCoefficients R L) :
    regularCoefficientsLeftMap R L a b = a * b := rfl

/-- Let R : Type u be a commutative ring, L : Type v an R-Lie algebra, U =
UniversalEnvelopingAlgebra R L, ι : L →ₗ⁅R⁆ U its generator map and ε : U →ₐ[R] R its
augmentation. Give U the left Lie action ⁅x,a⁆ = −a*ι(x), and let C_n = ⋀[R]^n L ⊗[R] U be its
CE coefficient terms. regularCoefficientComplex R L is the ℕ-indexed R-module coefficient
complex with terms C_n and boundary coefficientDifferential for this negative right-regular
Lie action. -/
abbrev regularCoefficientComplex : ChainComplex (ModuleCat.{max u v} R) ℕ :=
  coefficientComplex R L (regularCoefficients R L)

/-- Let R : Type u be a commutative ring, L : Type v an R-Lie algebra, U =
UniversalEnvelopingAlgebra R L, ι : L →ₗ⁅R⁆ U its generator map and ε : U →ₐ[R] R its
augmentation. Give U the left Lie action ⁅x,a⁆ = −a*ι(x), and let C_n = ⋀[R]^n L ⊗[R] U be its
CE coefficient terms. For x : L and a : U, the boundary sends ιMulti_R^1(x) ⊗ a to
ιMulti_R^0(empty) ⊗ (a*ι(x)). The negative coefficient-boundary convention cancels the
negative right-regular Lie action. -/
theorem regularCoefficientComplex_d_one (x : L) (a : regularCoefficients R L) :
    ((regularCoefficientComplex R L).d 1 0).hom
        (exteriorPower.ιMulti R 1 (fun _ => x) ⊗ₜ[R] a) =
      exteriorPower.ιMulti R 0 Fin.elim0 ⊗ₜ[R]
        (a * UniversalEnvelopingAlgebra.ι R x) := by
  change coefficientDifferential R L (regularCoefficients R L) 0
      (exteriorPower.ιMulti R 1 (fun _ => x) ⊗ₜ[R] a) = _
  rw [coefficientDifferential_ι_tmul, regularCoefficients_lie]
  rw [← TensorProduct.tmul_neg]
  exact congrArg (fun b : regularCoefficients R L =>
    exteriorPower.ιMulti R 0 Fin.elim0 ⊗ₜ[R] b)
      (neg_neg (a * UniversalEnvelopingAlgebra.ι R x))

/-- Let R : Type u be a commutative ring, L : Type v an R-Lie algebra, U =
UniversalEnvelopingAlgebra R L, ι : L →ₗ⁅R⁆ U its generator map and ε : U →ₐ[R] R its
augmentation. The R-linear map a ↦ ε(a), viewed in TrivialLieModule R L R, gives
augmentationCoefficientMap from regularCoefficients R L. It preserves the Lie actions because
ε(ι(x)) = 0. -/
def augmentationCoefficientMap :
    regularCoefficients R L →ₗ⁅R,L⁆ TrivialLieModule R L R where
  toLinearMap := (TrivialLieModule.equiv R L R).symm.toLinearMap.comp
    (UniversalEnvelopingAlgebra.augmentation R L).toLinearMap
  map_lie' := by
    intro x a
    change UniversalEnvelopingAlgebra.augmentation R L (-(a * UniversalEnvelopingAlgebra.ι R x)) = 0
    rw [map_neg, map_mul, UniversalEnvelopingAlgebra.augmentation_ι, mul_zero, neg_zero]

/-- Let R : Type u be a commutative ring, L : Type v an R-Lie algebra, U =
UniversalEnvelopingAlgebra R L, ι : L →ₗ⁅R⁆ U its generator map and ε : U →ₐ[R] R its
augmentation. For a : regularCoefficients R L, augmentationCoefficientMap sends a to ε(a). -/
@[simp]
theorem augmentationCoefficientMap_apply (a : regularCoefficients R L) :
    augmentationCoefficientMap R L a = UniversalEnvelopingAlgebra.augmentation R L a := rfl

/-- Let R : Type u be a commutative ring, L : Type v an R-Lie algebra, U =
UniversalEnvelopingAlgebra R L, ι : L →ₗ⁅R⁆ U its generator map and ε : U →ₐ[R] R its
augmentation. regularLeftAction : U →+* Module.End R (regularCoefficients R L) sends a to the
R-linear map b ↦ a*b. -/
def regularLeftAction : U →+* Module.End R (regularCoefficients R L) :=
  (Algebra.lmul R U).toRingHom

/-- Let R : Type u be a commutative ring, L : Type v an R-Lie algebra, U =
UniversalEnvelopingAlgebra R L, ι : L →ₗ⁅R⁆ U its generator map and ε : U →ₐ[R] R its
augmentation. For a, b : U and x : L, regularLeftAction a (⁅x,b⁆) = ⁅x,regularLeftAction a b⁆,
using ⁅x,b⁆ = −b*ι(x). -/
theorem regularLeftAction_lie (a : U) (x : L) (b : regularCoefficients R L) :
    regularLeftAction R L a ⁅x, b⁆ = ⁅x, regularLeftAction R L a b⁆ :=
  (regularCoefficientsLeftMap R L a).map_lie x b

end ChevalleyEilenberg
