/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.Spectrum.Maximal.Basic
import Mathlib.RingTheory.Spectrum.Prime.Topology

/-!
# Finiteness of the maximal spectrum under prime absorbance
-/

open PrimeSpectrum Set

namespace MaximalSpectrum

/-- A commutative ring `R` has finitely many maximal ideals if it has prime absorbance:
whenever a prime ideal contains the intersection of an arbitrary set of prime ideals,
it contains one of them. No assumption that `1 ≠ 0` is needed: the zero ring has empty
maximal spectrum. -/
public theorem finite_of_prime_absorbance {R : Type*} [CommRing R]
    (h : ∀ p : Ideal R, p.IsPrime → ∀ S : Set (Ideal R), (∀ q ∈ S, Ideal.IsPrime q) →
      sInf S ≤ p → ∃ q ∈ S, q ≤ p) :
    Finite (MaximalSpectrum R) := by
  have hbasic (m : MaximalSpectrum R) :
      ∃ f : R, ∀ p : PrimeSpectrum R, p ∈ basicOpen f ↔ p.asIdeal ≤ m.asIdeal := by
    let S := {q : Ideal R | q.IsPrime ∧ ¬ q ≤ m.asIdeal}
    have hnot : ¬ sInf S ≤ m.asIdeal := by
      intro hle
      obtain ⟨q, hq, hqm⟩ := h m.asIdeal m.isMaximal.isPrime S (fun _ hq ↦ hq.1) hle
      exact hq.2 hqm
    obtain ⟨f, hf, hfm⟩ := IsConcreteLE.not_le_iff_exists.mp hnot
    refine ⟨f, fun p ↦ ⟨fun hp ↦ ?_, fun hle hp ↦ hfm (hle hp)⟩⟩
    by_contra hn
    exact hp (Ideal.mem_sInf.mp hf ⟨p.isPrime, hn⟩)
  choose f hf using hbasic
  have hsingle (m n : MaximalSpectrum R) : n.toPrimeSpectrum ∈ basicOpen (f m) ↔ n = m := by
    rw [hf]
    exact ⟨fun hle ↦ MaximalSpectrum.ext (n.isMaximal.eq_of_le m.isMaximal.ne_top hle),
      by rintro rfl; exact le_rfl⟩
  have hspan : Ideal.span (range f) = ⊤ := by
    by_contra hne
    obtain ⟨I, hI, hle⟩ := Ideal.exists_le_maximal _ hne
    let m : MaximalSpectrum R := ⟨I, hI⟩
    exact (hsingle m m).mpr rfl (hle (Ideal.subset_span (mem_range_self m)))
  have hcover := iSup_basicOpen_eq_top_iff.mpr hspan
  rw [SetLike.ext'_iff, TopologicalSpace.Opens.coe_iSup, TopologicalSpace.Opens.coe_top] at hcover
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover
    (fun m ↦ (basicOpen (f m) : Set (PrimeSpectrum R))) (fun _ ↦ isOpen_basicOpen) hcover.ge
  refine finite_univ_iff.mp (s.finite_toSet.subset ?_)
  intro m _
  obtain ⟨n, hn, hmn⟩ := mem_iUnion₂.mp (hs (mem_univ m.toPrimeSpectrum))
  exact (hsingle n m).mp hmn ▸ hn

/-- In the page's formulation, a commutative ring `R` with `1 ≠ 0` has finitely many maximal
ideals if every prime ideal containing the intersection of an arbitrary set of prime ideals
contains one of them. `finite_of_prime_absorbance` drops the nontriviality hypothesis because
the zero ring has no prime or maximal ideals. -/
public theorem finite_of_prime_absorbance_of_nontrivial {R : Type*} [CommRing R]
    [_hR : Nontrivial R]
    (h : ∀ p : Ideal R, p.IsPrime → ∀ S : Set (Ideal R), (∀ q ∈ S, Ideal.IsPrime q) →
      sInf S ≤ p → ∃ q ∈ S, q ≤ p) :
    Finite (MaximalSpectrum R) :=
  finite_of_prime_absorbance h

end MaximalSpectrum
