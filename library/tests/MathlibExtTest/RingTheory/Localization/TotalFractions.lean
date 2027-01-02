/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.Localization.TotalFractions
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Artinian.Ring

/-!
# Tests for minimal primes and total rings of fractions
-/

/-- In an integral domain the zero ideal is the only minimal prime, and the hypotheses on the total
ring of fractions hold: its spectrum is discrete. -/
example (R Q : Type*) [CommRing R] [IsDomain R] [CommRing Q] [Algebra R Q] [IsFractionRing R Q] :
    DiscreteTopology (PrimeSpectrum Q) := by
  have h : minimalPrimes R = {⊥} := IsDomain.minimalPrimes_eq_singleton_bot R
  refine (minimalPrimes.bijOn_comap_and_discreteTopology (R := R)
    (by rw [h]; exact Set.finite_singleton _) ?_ Q).2
  rw [h]
  ext s
  simp only [Set.mem_singleton_iff, Set.iUnion_iUnion_eq_left, SetLike.mem_coe, Ideal.mem_bot,
    Set.mem_ofPred_eq]
  exact ⟨fun hs => ⟨1, one_ne_zero, by rw [hs, zero_mul]⟩,
    fun ⟨r, hr, hsr⟩ => (mul_eq_zero.1 hsr).resolve_right hr⟩

/-- The integers embed in the product of their localizations at the minimal primes. -/
example : Function.Injective (algebraMap ℤ (∀ p : minimalPrimes ℤ,
    haveI : p.1.IsPrime := p.2.1.1
    Localization.AtPrime p.1)) :=
  minimalPrimes.injective_algebraMap_pi_localization ℤ

/-- The zero ring has no minimal prime, so there the product over the minimal primes is empty. -/
example : IsEmpty (minimalPrimes PUnit.{1}) := ⟨fun p => p.2.1.1.ne_top (Subsingleton.elim _ _)⟩

/-- Every Artinian ring satisfies the hypotheses on the total ring of fractions: it has finitely
many minimal primes, and their union is the set of zero divisors. -/
private theorem finite_and_iUnion_of_isArtinianRing (R : Type*) [CommRing R] [IsArtinianRing R] :
    (minimalPrimes R).Finite ∧
      ⋃ p ∈ minimalPrimes R, (p : Set R) = {s | ∃ r, r ≠ 0 ∧ s * r = 0} := by
  refine ⟨((Set.finite_range fun q : PrimeSpectrum R => q.asIdeal).subset fun p hp =>
    ⟨⟨p, hp.1.1⟩, rfl⟩), Set.ext fun s => ?_⟩
  simp only [Set.mem_iUnion, SetLike.mem_coe, exists_prop, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨p, hp, hs⟩
    by_contra h
    have hu : IsUnit s := IsArtinianRing.isUnit_of_mem_nonZeroDivisors
      (mem_nonZeroDivisors_iff_right.2 fun z hz => by
        by_contra hz0
        exact h ⟨z, hz0, by rwa [mul_comm]⟩)
    exact hp.1.1.ne_top (Ideal.eq_top_of_isUnit_mem _ hs hu)
  · rintro ⟨r, hr, hsr⟩
    obtain ⟨m, hm, hsm⟩ := exists_max_ideal_of_mem_nonunits
      (show s ∈ nonunits R from fun hu => hr (hu.mul_right_eq_zero.1 hsr))
    refine ⟨m, ⟨⟨hm.isPrime, bot_le⟩, fun q hq hle => ?_⟩, hsm⟩
    have := hq.1
    exact ((IsArtinianRing.isMaximal_of_isPrime q).eq_of_le hm.ne_top hle).ge

/-- `ZMod 6` is its own total ring of fractions, and it is the product of its localizations at its
minimal primes. -/
example : Nonempty (ZMod 6 ≃ₐ[ZMod 6] (∀ p : minimalPrimes (ZMod 6),
    haveI : p.1.IsPrime := p.2.1.1
    Localization.AtPrime p.1)) := by
  have : IsFractionRing (ZMod 6) (ZMod 6) :=
    IsLocalization.self fun _ h => IsArtinianRing.isUnit_of_mem_nonZeroDivisors h
  obtain ⟨h1, h2⟩ := finite_and_iUnion_of_isArtinianRing (ZMod 6)
  exact ⟨(minimalPrimes.exists_algEquiv_pi_localization h1 h2 (ZMod 6)).choose⟩
