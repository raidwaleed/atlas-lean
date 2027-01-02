/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.RingTheory.Unramified.GenericFibre
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Mathlib.RingTheory.Etale.Basic

/-!
# Tests for the integral closure in a quotient field of the generic fibre

The first test is the case of a finite étale algebra `B` over a discrete valuation ring. In the
second one the generic fibre is a field `M`, which is then the fraction field of the image of `B` in
`M`.
-/

@[expose] public section

open scoped TensorProduct

example {V E B M : Type*} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [Field E]
    [Algebra V E] [IsFractionRing V E] [CommRing B] [Algebra V B] [Module.Finite V B]
    [Algebra.Etale V B] [Field M] [Algebra V M] [Algebra E M] [IsScalarTower V E M]
    (f : E ⊗[V] B →ₐ[E] M) (hf : Function.Surjective f) :
    Algebra.FormallyUnramified V (integralClosure V M) :=
  Algebra.FormallyUnramified.integralClosure_of_surjective f hf

example {A E B M : Type*} [CommRing A] [IsDedekindDomain A] [Field E] [Algebra A E]
    [IsFractionRing A E] [CommRing B] [Algebra A B] [Module.Finite A B]
    [Algebra.FormallyUnramified A B] [Field M] [Algebra A M] [Algebra E M] [IsScalarTower A E M]
    (e : E ⊗[A] B ≃ₐ[E] M) (x : M) (hx : IsIntegral A x) : ∃ b : B, e (1 ⊗ₜ b) = x := by
  have h : x ∈ integralClosure A M := hx
  rwa [Algebra.FormallyUnramified.integralClosure_eq_range e.toAlgHom e.surjective] at h
