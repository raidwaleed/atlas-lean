/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.Unramified.IntegralClosure
import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.RingTheory.Localization.LocalizationLocalization

/-!
# Tests for `MathlibExt.RingTheory.Unramified.IntegralClosure`

Let `R` be an integrally closed domain with field of fractions `K`. The integral closure of `R` in
`K` is unramified over `R` at each of its prime ideals: the localization of `R` at a prime ideal is
integrally closed, so it is its own integral closure in `K`.
-/

public section

example (R : Type*) [CommRing R] [IsDomain R] [IsIntegrallyClosed R] (p : Ideal R) [p.IsPrime] :
    Algebra.IsUnramifiedIn (integralClosure R (FractionRing R)) p := by
  let V := Localization.AtPrime p
  have : IsIntegrallyClosed V :=
    isIntegrallyClosed_of_isLocalization V p.primeCompl p.primeCompl_le_nonZeroDivisors
  have : Algebra.FormallyUnramified V (integralClosure V (FractionRing R)) := by
    refine .of_surjective (Algebra.ofId V _) fun x ↦ ?_
    obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 x.2
    exact ⟨y, Subtype.ext hy⟩
  exact Algebra.isUnramifiedIn_integralClosure p V
