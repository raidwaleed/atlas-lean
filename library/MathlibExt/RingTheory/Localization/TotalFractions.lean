/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.RingTheory.KrullDimension.Zero
import Mathlib.RingTheory.LocalProperties.Reduced
import Mathlib.RingTheory.Localization.LocalizationLocalization

/-!
# Minimal primes and total rings of fractions

The localization of a reduced commutative ring at a minimal prime is a field, and the ring embeds in
the product of these fields over all its minimal primes. If a commutative ring `R` has finitely many
minimal primes and their union is the set of zero divisors, the prime ideals of its total ring of
fractions `Q` correspond to the minimal primes of `R`, the prime spectrum of `Q` is discrete, and
`Q` is the product of the localizations of `R` at its minimal primes.

## Main results

* `IsLocalization.AtPrime.isField_of_mem_minimalPrimes`
* `minimalPrimes.injective_algebraMap_pi_localization`
* `minimalPrimes.bijOn_comap_and_discreteTopology`
* `minimalPrimes.exists_algEquiv_pi_localization`

## References

* [The Stacks project authors, *The Stacks Project* (Lemmas 10.25.1, 10.25.2 and
  10.25.4)][stacks-project]
-/

public section

variable {R : Type*} [CommRing R]

/-- **A reduced ring localized at a minimal prime is a field.** Let `R` be a reduced commutative
ring, let `p` be a minimal prime of `R`, and let `A` be a localization of `R` at `p`. Then `A` is a
field.

Source: [The Stacks project authors, *The Stacks Project* (Lemma 10.25.1, Tag
00EU)][stacks-project]. -/
theorem IsLocalization.AtPrime.isField_of_mem_minimalPrimes [IsReduced R] (p : Ideal R) [p.IsPrime]
    (hp : p ∈ minimalPrimes R) (A : Type*) [CommRing A] [Algebra R A]
    [IsLocalization.AtPrime A p] : IsField A := by
  have : IsReduced A := isReduced_of_injective
    (IsLocalization.algEquiv p.primeCompl A (Localization p.primeCompl))
    (IsLocalization.algEquiv p.primeCompl A (Localization p.primeCompl)).injective
  have := IsLocalization.AtPrime.isLocalRing A p
  have := Ring.KrullDimLE.of_isLocalization p hp A
  exact Ring.KrullDimLE.isField_of_isReduced

namespace minimalPrimes

/-- **Injectivity of simultaneous localization at the minimal primes.** Let `R` be a reduced
commutative ring. The canonical ring homomorphism from `R` to the product of the localizations of
`R` at all its minimal primes, which sends `x` to the family of the `x / 1`, is injective. There is
no finiteness assumption on the set of minimal primes, and `R` may be the zero ring.

Source: [The Stacks project authors, *The Stacks Project* (Lemma 10.25.2, Tag
00EW)][stacks-project]. -/
theorem injective_algebraMap_pi_localization (R : Type*) [CommRing R] [IsReduced R] :
    Function.Injective (algebraMap R (∀ p : minimalPrimes R,
      haveI : p.1.IsPrime := p.2.1.1
      Localization.AtPrime p.1)) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  have h1 : x ∈ sInf (minimalPrimes R) := by
    rw [Submodule.mem_sInf]
    intro (p : Ideal R) hp
    have hpp : p.IsPrime := hp.1.1
    have h2 : algebraMap R (Localization.AtPrime p) x = 0 := congrFun hx ⟨p, hp⟩
    obtain ⟨s, hs⟩ := (IsLocalization.map_eq_zero_iff p.primeCompl _ x).1 h2
    exact (hpp.mem_or_mem (hs ▸ p.zero_mem : (s : R) * x ∈ p)).resolve_left s.2
  have h3 : sInf (minimalPrimes R) = (⊥ : Ideal R).radical := Ideal.sInf_minimalPrimes
  rw [h3] at h1
  exact (nilradical_eq_zero R).le h1

section total

variable (hfin : (minimalPrimes R).Finite)
  (hunion : ⋃ p ∈ minimalPrimes R, (p : Set R) = {s | ∃ r, r ≠ 0 ∧ s * r = 0})
  (Q : Type*) [CommRing Q] [Algebra R Q] [IsFractionRing R Q]
include hfin hunion

/-- **The prime spectrum of the total ring of fractions.** Let `R` be a commutative ring with
finitely many minimal primes whose union is the set of the `s` in `R` with `s * r = 0` for some
`r ≠ 0`, and let `Q` be the total ring of fractions of `R`. Contraction along `R → Q` is a bijection
from the prime ideals of `Q` onto the minimal primes of `R`, and the prime spectrum of `Q` is
discrete.

Source: [The Stacks project authors, *The Stacks Project* (Lemma 10.25.4, Tag 02LX,
proof)][stacks-project]. -/
theorem bijOn_comap_and_discreteTopology :
    Set.BijOn (fun q : Ideal Q => q.comap (algebraMap R Q)) {q | q.IsPrime} (minimalPrimes R) ∧
      DiscreteTopology (PrimeSpectrum Q) := by
  have hmem (q : Ideal Q) (hq : q.IsPrime) : q.comap (algebraMap R Q) ∈ minimalPrimes R := by
    have hd := ((IsLocalization.isPrime_iff_isPrime_disjoint (nonZeroDivisors R) Q q).1 hq)
    have hsub : ((q.comap (algebraMap R Q) : Ideal R) : Set R) ⊆
        ⋃ p ∈ minimalPrimes R, ((id p : Ideal R) : Set R) := by
      intro x hx
      change x ∈ ⋃ p ∈ minimalPrimes R, (p : Set R)
      rw [hunion]
      by_contra h
      refine Set.disjoint_left.1 hd.2 (mem_nonZeroDivisors_iff_right.2 fun z hz => ?_) hx
      by_contra hz0
      exact h ⟨z, hz0, by rwa [mul_comm]⟩
    obtain ⟨p, hp, hle⟩ := (Ideal.subset_union_prime_finite hfin ⊥ ⊥
      fun p hp _ _ => hp.1.1).1 hsub
    have := hp.2 ⟨hd.1, bot_le⟩ hle
    rwa [le_antisymm hle this]
  have hinj (q q' : Ideal Q) (h : q.comap (algebraMap R Q) ≤ q'.comap (algebraMap R Q)) :
      q ≤ q' := (IsLocalization.under_le_under_iff (nonZeroDivisors R) Q).1 h
  have hbij : Set.BijOn (fun q : Ideal Q => q.comap (algebraMap R Q)) {q | q.IsPrime}
      (minimalPrimes R) := by
    refine ⟨fun q hq => hmem q hq, fun q _ q' _ h => le_antisymm (hinj _ _ h.le) (hinj _ _ h.ge),
      fun p hp => ?_⟩
    have hd := Ideal.disjoint_nonZeroDivisors_of_mem_minimalPrimes hp
    exact ⟨p.map (algebraMap R Q),
      IsLocalization.isPrime_of_isPrime_disjoint (nonZeroDivisors R) Q p hp.1.1 hd.symm,
      IsLocalization.under_map_of_isPrime_disjoint (nonZeroDivisors R) Q hp.1.1 hd.symm⟩
  refine ⟨hbij, PrimeSpectrum.discreteTopology_iff_finite_and_krullDimLE_zero.2 ⟨?_, ?_⟩⟩
  · have := hfin.to_subtype
    exact Finite.of_injective
      (fun q : PrimeSpectrum Q => (⟨_, hmem q.asIdeal q.isPrime⟩ : minimalPrimes R)) fun q q' h =>
        PrimeSpectrum.ext (hbij.injOn q.isPrime q'.isPrime (congrArg Subtype.val h))
  · refine Ring.krullDimLE_zero_iff.2 fun q hq => ?_
    obtain ⟨m, hm, hle⟩ := q.exists_le_maximal hq.ne_top
    have h1 := (hmem m hm.isPrime).2 ⟨(hmem q hq).1.1, bot_le⟩ (Ideal.comap_mono hle)
    rwa [le_antisymm hle (hinj _ _ h1)]

/-- **The total ring of fractions as a product of minimal-prime localizations.** Let `R` be a
commutative ring with finitely many minimal primes whose union is the set of the `s` in `R` with
`s * r = 0` for some `r ≠ 0`, and let `Q` be the total ring of fractions of `R`. There is an
isomorphism of `R`-algebras from `Q` to the product of the localizations of `R` at its minimal
primes, and it sends `a / s` to the family of the `a / s`.

Source: [The Stacks project authors, *The Stacks Project* (Lemma 10.25.4, Tag
02LX)][stacks-project]. -/
theorem exists_algEquiv_pi_localization :
    ∃ e : Q ≃ₐ[R] (∀ p : minimalPrimes R,
        haveI : p.1.IsPrime := p.2.1.1
        Localization.AtPrime p.1),
      ∀ (a : R) (s : nonZeroDivisors R) (p : minimalPrimes R),
        haveI : p.1.IsPrime := p.2.1.1
        e (IsLocalization.mk' Q a s) p = IsLocalization.mk' (Localization.AtPrime p.1) a
          (⟨s, Set.disjoint_right.1 (Ideal.disjoint_nonZeroDivisors_of_mem_minimalPrimes p.2) s.2⟩ :
            p.1.primeCompl) := by
  obtain ⟨hbij, hdisc⟩ := bijOn_comap_and_discreteTopology hfin hunion Q
  -- the points of the spectrum are the minimal primes
  let f : PrimeSpectrum Q → minimalPrimes R := fun q =>
    ⟨q.asIdeal.comap (algebraMap R Q), hbij.mapsTo q.isPrime⟩
  have hf : Function.Bijective f := by
    refine ⟨fun q q' h => PrimeSpectrum.ext
      (hbij.injOn q.isPrime q'.isPrime (congrArg Subtype.val h)), fun p => ?_⟩
    obtain ⟨q, hq, h⟩ := hbij.surjOn p.2
    exact ⟨⟨q, hq⟩, Subtype.ext h⟩
  -- localizing `Q` at a prime is localizing `R` at the prime below it
  have hloc (q : PrimeSpectrum Q) : IsLocalization.AtPrime (Localization.AtPrime q.asIdeal)
      (q.asIdeal.comap (algebraMap R Q)) :=
    IsLocalization.isLocalization_isLocalization_atPrime_isLocalization (nonZeroDivisors R) _ _
  let e : Q ≃ₐ[R] (∀ p : minimalPrimes R,
      haveI : p.1.IsPrime := p.2.1.1
      Localization.AtPrime p.1) :=
    ((PrimeSpectrum.toPiLocalizationEquiv Q).restrictScalars R).trans
      ((AlgEquiv.piCongrRight fun q : PrimeSpectrum Q =>
        haveI : (f q).1.IsPrime := (f q).2.1.1
        IsLocalization.algEquiv (q.asIdeal.comap (algebraMap R Q)).primeCompl
          (Localization.AtPrime q.asIdeal) (Localization.AtPrime (f q).1)).trans
        (AlgEquiv.piCongrLeft R (fun p : minimalPrimes R =>
          haveI : p.1.IsPrime := p.2.1.1
          Localization.AtPrime p.1) (Equiv.ofBijective f hf)))
  refine ⟨e, fun a s p => ?_⟩
  have : p.1.IsPrime := p.2.1.1
  -- an `R`-algebra map sends `a / s` to `a / s`
  rw [IsLocalization.eq_mk'_iff_mul_eq]
  have h := congrFun (congrArg e (IsLocalization.mk'_spec Q a s)) p
  rw [map_mul, AlgEquiv.commutes, AlgEquiv.commutes] at h
  exact h

end total

end minimalPrimes
