/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Ring.BooleanRing
public import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.Topology.Connected.Separation

/-! # The clopen basis of the spectrum of a Boolean ring -/

namespace MathlibExt

open PrimeSpectrum

/-- **The prime spectrum of a Boolean ring.** For any Boolean ring `B`, including the zero
ring, its prime spectrum with the Zariski topology is compact and Hausdorff. The basic opens
`D(b)` of primes not containing `b` form a clopen basis, and the complement of `D(b)` is
`D(1 + b)`.

Source: [A. Altman and S. Kleiman, *A Term of Commutative Algebra*
(Exercise (13.24), p. 80; solution, p. 207)][altman2013term] (not read; unverified). -/
public theorem boolean_spectrum_clopen_complement :
  (∀ {B : Type*} [BooleanRing B],
    let D := fun b : B => (PrimeSpectrum.basicOpen b : Set (PrimeSpectrum B))
    CompactSpace (PrimeSpectrum B) ∧ T2Space (PrimeSpectrum B) ∧
    TopologicalSpace.IsTopologicalBasis (Set.range D) ∧ ∀ b, IsClopen (D b) ∧ (D b)ᶜ = D (1+b))
    := by
  intro B _ D
  have hb : TopologicalSpace.IsTopologicalBasis (Set.range D) := isTopologicalBasis_basic_opens
  have hc (b : B) : IsClopen (D b) ∧ (D b)ᶜ = D (1 + b) := by
    have he := BooleanRing.isIdempotentElem b
    refine ⟨PrimeSpectrum.isClopen_iff.mpr ⟨b, he, rfl⟩, ?_⟩
    unfold D
    rw [basicOpen_eq_zeroLocus_compl b, compl_compl,
      zeroLocus_eq_basicOpen_of_isIdempotentElem b he, BooleanRing.sub_eq_add]
  have : ZeroDimensionalSpace (PrimeSpectrum B) :=
    .of_isTopologicalBasis (Set.forall_mem_range.mpr fun b ↦ (hc b).1) hb
  exact ⟨inferInstance, inferInstance, hb, hc⟩

end MathlibExt
