/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.Unramified.Locus
import Mathlib.RingTheory.Ideal.Over
import Mathlib.RingTheory.Localization.Integral
import Mathlib.RingTheory.Localization.LocalizationLocalization

/-!
# Unramified integral closures and localization

Let `R` be a commutative ring, `p` a prime ideal of `R`, and `V` a localization of `R` at `p`. Let
`M` be a commutative algebra over `V`. If the integral closure `W` of `V` in `M` is formally
unramified over `V`, then the integral closure `B` of `R` in `M` is unramified over `R` at each of
its prime ideals over `p` (`Algebra.isUnramifiedIn_integralClosure`).

## Proof

The ring `W` is the localization of `B` at the complement of `p`, because taking the integral
closure commutes with localization. So the local ring of `B` at a prime ideal over `p` is a
localization of `W`. Localizations are formally unramified, so this local ring is formally
unramified over `W`, over `V` and over `R`.
-/

public section

/-- **Unramified integral closures from a localization.** Let `R` be a commutative ring, `p` a prime
ideal of `R`, and `V` a localization of `R` at `p`. Let `M` be a commutative algebra over `V`, and
so over `R`. If the integral closure of `V` in `M` is formally unramified over `V`, then the
integral closure of `R` in `M` is unramified over `R` at each of its prime ideals over `p`
(`Algebra.IsUnramifiedIn`). -/
theorem Algebra.isUnramifiedIn_integralClosure {R M : Type*} [CommRing R] [CommRing M] [Algebra R M]
    (p : Ideal R) [p.IsPrime] (V : Type*) [CommRing V] [Algebra R V] [IsLocalization.AtPrime V p]
    [Algebra V M] [IsScalarTower R V M] [Algebra.FormallyUnramified V (integralClosure V M)] :
    Algebra.IsUnramifiedIn (integralClosure R M) p := by
  intro P hP hPp
  have hle : integralClosure R M ≤ (integralClosure V M).restrictScalars R :=
    fun x hx ↦ (show IsIntegral R x from hx).tower_top
  let _ : Algebra (integralClosure R M) (integralClosure V M) :=
    (Subalgebra.inclusion hle).toRingHom.toAlgebra
  have : IsScalarTower (integralClosure R M) (integralClosure V M) M :=
    .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower R (integralClosure R M) (integralClosure V M) :=
    .of_algebraMap_eq fun _ ↦ rfl
  have : IsLocalization (Algebra.algebraMapSubmonoid M p.primeCompl) M := by
    refine IsLocalization.self ?_
    rintro _ ⟨s, hs, rfl⟩
    have h₁ : IsUnit (algebraMap R V s) := IsLocalization.map_units V (⟨s, hs⟩ : p.primeCompl)
    rw [IsScalarTower.algebraMap_apply R V M]
    exact h₁.map _
  have h₁ : IsLocalization (Algebra.algebraMapSubmonoid (integralClosure R M) p.primeCompl)
      (integralClosure V M) := IsLocalization.integralClosure (S := M) (Sf := M) p.primeCompl
  have h₂ : Algebra.algebraMapSubmonoid (integralClosure R M) p.primeCompl ≤ P.primeCompl := by
    rintro _ ⟨s, hs, rfl⟩ h₃
    exact hs ((Ideal.mem_of_liesOver P p s).2 h₃)
  let _ : Algebra (integralClosure V M) (Localization.AtPrime P) :=
    IsLocalization.localizationAlgebraOfSubmonoidLe (integralClosure V M) (Localization.AtPrime P)
      (Algebra.algebraMapSubmonoid (integralClosure R M) p.primeCompl) P.primeCompl h₂
  have : IsScalarTower (integralClosure R M) (integralClosure V M) (Localization.AtPrime P) :=
    IsLocalization.localization_isScalarTower_of_submonoid_le _ _
      (Algebra.algebraMapSubmonoid (integralClosure R M) p.primeCompl) P.primeCompl h₂
  have h₃ := IsLocalization.isLocalization_of_submonoid_le (integralClosure V M)
    (Localization.AtPrime P) (Algebra.algebraMapSubmonoid (integralClosure R M) p.primeCompl)
    P.primeCompl h₂
  have : Algebra.FormallyUnramified (integralClosure V M) (Localization.AtPrime P) :=
    .of_isLocalization (P.primeCompl.map (algebraMap (integralClosure R M) (integralClosure V M)))
  have : Algebra.FormallyUnramified R V := .of_isLocalization p.primeCompl
  have : Algebra.FormallyUnramified R (integralClosure V M) := .comp R V _
  have : IsScalarTower R (integralClosure V M) (Localization.AtPrime P) :=
    .of_algebraMap_eq fun x ↦ by
      rw [IsScalarTower.algebraMap_apply R (integralClosure R M) (integralClosure V M),
        ← IsScalarTower.algebraMap_apply (integralClosure R M) (integralClosure V M),
        ← IsScalarTower.algebraMap_apply]
  exact Algebra.FormallyUnramified.comp R (integralClosure V M) _
