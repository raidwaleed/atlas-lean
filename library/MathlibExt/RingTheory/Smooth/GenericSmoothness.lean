/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.RingTheory.Smooth.Basic
public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.Localization.Away.Basic
import MathlibExt.RingTheory.RegularLocalRing.FormallySmooth
import Mathlib.Algebra.CharP.Algebra
import Mathlib.RingTheory.Localization.LocalizationLocalization
import Mathlib.RingTheory.RingHom.FiniteType
import Mathlib.RingTheory.Smooth.Locus

/-!
# Generic smoothness in characteristic zero

Let `S` be a domain which is finitely generated over a field `k` of characteristic zero, and `B` a
finitely generated `S`-algebra which is smooth over `k`. Then `B` becomes smooth over `S` after
inverting one nonzero element of `S` (`exists_smooth_localizationAway_algebraMap`). In geometric
terms, a morphism from a smooth affine scheme to an integral affine scheme, both of finite type over
`k`, is smooth over a nonempty open subset of the target.

The local rings of `B` at the prime ideals over the zero ideal of `S` are regular, because `B` is
smooth over `k`. They are also local rings of an algebra which is finitely generated over the
fraction field of `S`, a field of characteristic zero, so they are formally smooth over it
(`formallySmooth_of_isRegularLocalRing`). The ideal of the closed set of the prime ideals at which
`B` is not smooth over `S` therefore contains the image of a nonzero element of `S`.

The hypothesis on `B` is about the field `k`, and the element is inverted in the base `S`. This
differs from `exists_smooth_away`: a finitely generated domain over `k` becomes smooth over `k`
after inverting one of its own nonzero elements.

## References

* [R. Hartshorne, *Algebraic Geometry* (Chapter III,
  Corollary 10.7)][hartshorne1977algebraicGeometry] (not read; unverified).
-/

@[expose] public section

open scoped nonZeroDivisors

namespace MathlibExt.RingTheory

universe u

-- `B` is smooth over `S` at the prime ideals over the zero ideal: the local rings there are
-- regular, and they are local rings of the generic fibre, a finitely generated algebra over the
-- fraction field of `S`.
private theorem isSmoothAt_of_comap_eq_bot {k : Type*} {S B : Type u} [Field k] [CharZero k]
    [CommRing S] [IsDomain S] [CommRing B] [Algebra k S] [Algebra k B] [Algebra S B]
    [IsScalarTower k S B] [Algebra.FiniteType S B] [Algebra.FiniteType k B] [Algebra.Smooth k B]
    (q : Ideal B) [q.IsPrime] (hq : q.comap (algebraMap S B) = ⊥) : Algebra.IsSmoothAt S q := by
  let K := FractionRing S
  let M := Algebra.algebraMapSubmonoid B S⁰
  let BK := Localization M
  have : CharZero S := charZero_of_injective_algebraMap (FaithfulSMul.algebraMap_injective k S)
  have : CharZero K := charZero_of_injective_algebraMap (IsFractionRing.injective S K)
  have hdis : Disjoint (M : Set B) q := by
    rw [Set.disjoint_left]
    rintro _ ⟨s, hs, rfl⟩ hsq
    exact nonZeroDivisors.ne_zero hs (by rwa [SetLike.mem_coe, ← Ideal.mem_comap, hq] at hsq)
  let Q : Ideal BK := q.map (algebraMap B BK)
  have hQ : Q.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint M _ q inferInstance hdis
  have hQq : Q.under B = q := IsLocalization.under_map_of_isPrime_disjoint M _ inferInstance hdis
  -- the local ring of `B` at `q` is that of the generic fibre
  have h : IsLocalization (Q.under B).primeCompl (Localization.AtPrime Q) :=
    IsLocalization.isLocalization_isLocalization_atPrime_isLocalization M (Localization.AtPrime Q) Q
  have hloc : IsLocalization q.primeCompl (Localization.AtPrime Q) := by
    have hsub : (Q.under B).primeCompl = q.primeCompl := Submonoid.ext fun x ↦ by
      rw [Ideal.mem_primeCompl_iff, Ideal.mem_primeCompl_iff, hQq]
    exact hsub ▸ h
  let e : Localization.AtPrime Q ≃ₐ[B] Localization.AtPrime q :=
    IsLocalization.algEquiv q.primeCompl _ _
  have : Algebra.FormallySmooth k (Localization.AtPrime q) :=
    .comp k B _
  have : IsRegularLocalRing (Localization.AtPrime q) :=
    isRegularLocalRing_of_formallySmooth (F := k) q
  have : IsRegularLocalRing (Localization.AtPrime Q) :=
    IsRegularLocalRing.of_ringEquiv e.symm.toRingEquiv
  have : Algebra.FiniteType K BK := by
    have : IsLocalization (S⁰.map (algebraMap S B)) BK := inferInstanceAs (IsLocalization M BK)
    exact RingHom.finiteType_algebraMap.1 (RingHom.finiteType_localizationPreserves
      (algebraMap S B) S⁰ K BK (RingHom.finiteType_algebraMap.2 ‹_›))
  have : Algebra.FormallySmooth K (Localization.AtPrime Q) :=
    formallySmooth_of_isRegularLocalRing (F := K) Q
  have : Algebra.FormallySmooth S K := .of_isLocalization S⁰
  have : Algebra.FormallySmooth S (Localization.AtPrime Q) := .comp S K _
  exact Algebra.FormallySmooth.of_equiv (e.restrictScalars S)

/-- **Generic smoothness over the base, in characteristic zero.** Let `k` be a field of
characteristic zero, `S` a domain which is a finitely generated `k`-algebra, and `B` a finitely
generated `S`-algebra which is smooth over `k`. Then there is a nonzero element `s` of `S` such that
`B` is smooth over `S` after inverting the image of `s`.

This is not `exists_smooth_away`, in which a finitely generated domain becomes smooth over the field
after inverting an element of the domain itself.

Related work: [R. Hartshorne, *Algebraic Geometry* (Chapter III,
Corollary 10.7)][hartshorne1977algebraicGeometry] (not read; unverified). -/
theorem exists_smooth_localizationAway_algebraMap {k : Type*} {S B : Type u} [Field k] [CharZero k]
    [CommRing S] [IsDomain S] [CommRing B] [Algebra k S] [Algebra k B] [Algebra S B]
    [IsScalarTower k S B] [Algebra.FiniteType k S] [Algebra.FiniteType S B] [Algebra.Smooth k B] :
    ∃ s : S, s ≠ 0 ∧ Algebra.Smooth S (Localization.Away (algebraMap S B s)) := by
  have : IsNoetherianRing S := Algebra.FiniteType.isNoetherianRing k S
  have : Algebra.FinitePresentation S B := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  have : Algebra.FiniteType k B := .trans ‹_› ‹Algebra.FiniteType S B›
  obtain ⟨I, hI⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus_ideal _).1
    (Algebra.isOpen_smoothLocus (R := S) (A := B)).isClosed_compl
  -- the ideal of the locus where `B` is not smooth meets `S` outside of zero
  obtain ⟨s, hs, hsI⟩ : ∃ s : S, s ≠ 0 ∧ algebraMap S B s ∈ I := by
    by_contra! h
    have hdis : Disjoint (I : Set B) (Algebra.algebraMapSubmonoid B S⁰) := by
      rw [Set.disjoint_right]
      rintro _ ⟨s, hs, rfl⟩
      exact h s (nonZeroDivisors.ne_zero hs)
    obtain ⟨q, hq, hIq, hqdis⟩ := Ideal.exists_le_prime_disjoint I _ hdis
    have hq₀ : q.comap (algebraMap S B) = ⊥ := by
      refine le_bot_iff.1 fun s hs ↦ ?_
      by_contra hs₀
      exact Set.disjoint_left.1 hqdis hs ⟨s, mem_nonZeroDivisors_of_ne_zero hs₀, rfl⟩
    have h₁ : (⟨q, hq⟩ : PrimeSpectrum B) ∈ (Algebra.smoothLocus S B)ᶜ := hI ▸ hIq
    exact h₁ (isSmoothAt_of_comap_eq_bot (k := k) q hq₀)
  refine ⟨s, hs, Algebra.basicOpen_subset_smoothLocus_iff_smooth.1 fun q hq ↦ ?_⟩
  by_contra hqs
  have h₂ : q ∈ PrimeSpectrum.zeroLocus (I : Set B) := hI ▸ hqs
  exact hq (h₂ hsI)

end MathlibExt.RingTheory
