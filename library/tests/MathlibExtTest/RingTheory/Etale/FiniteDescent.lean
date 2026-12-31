/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.RingTheory.Etale.FiniteDescent
import Mathlib.RingTheory.Etale.Field

/-!
# Tests for finite étale algebras over a localization

A finite separable extension of the fraction field of a domain `R` is the generic fibre of a finite
étale algebra over `R[1 / s]`, for some nonzero `s`. A finite étale algebra over the localization of
a ring at a prime ideal extends to a neighbourhood of the prime ideal.
-/

@[expose] public section

open scoped TensorProduct

universe u

example {R K L : Type u} [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
    [Field L] [Algebra K L] [FiniteDimensional K L] [Algebra.IsSeparable K L] :
    ∃ s : R, s ≠ 0 ∧ ∃ (_ : Algebra (Localization.Away s) K)
      (_ : IsScalarTower R (Localization.Away s) K) (B : Type u) (_ : CommRing B)
      (_ : Algebra (Localization.Away s) B), Module.Finite (Localization.Away s) B ∧
        Algebra.Etale (Localization.Away s) B ∧
          Nonempty (K ⊗[Localization.Away s] B ≃ₐ[K] L) := by
  have : Algebra.FormallyEtale K L := Algebra.FormallyEtale.of_isSeparable K L
  have : Algebra.Etale K L :=
    { finitePresentation := Algebra.FinitePresentation.of_finiteType.1 inferInstance }
  obtain ⟨s, hs, h⟩ := Algebra.Etale.exists_away_of_finite (nonZeroDivisors R) K L
  exact ⟨s, nonZeroDivisors.ne_zero hs, h⟩

example {R B : Type u} [CommRing R] (p : Ideal R) [p.IsPrime] [CommRing B]
    [Algebra (Localization.AtPrime p) B] [Module.Finite (Localization.AtPrime p) B]
    [Algebra.Etale (Localization.AtPrime p) B] :
    ∃ s ∉ p, ∃ (_ : Algebra (Localization.Away s) (Localization.AtPrime p))
      (_ : IsScalarTower R (Localization.Away s) (Localization.AtPrime p)) (B₀ : Type u)
      (_ : CommRing B₀) (_ : Algebra (Localization.Away s) B₀),
      Module.Finite (Localization.Away s) B₀ ∧ Algebra.Etale (Localization.Away s) B₀ ∧
        Nonempty (Localization.AtPrime p ⊗[Localization.Away s] B₀ ≃ₐ[Localization.AtPrime p] B) :=
  Algebra.Etale.exists_away_of_finite p.primeCompl (Localization.AtPrime p) B
