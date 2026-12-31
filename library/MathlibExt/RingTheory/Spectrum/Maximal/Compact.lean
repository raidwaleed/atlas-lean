/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.Spectrum.Maximal.Topology
import MathlibExt.RingTheory.Ideal.FiniteSpan

/-!
# Quasicompactness of the maximal spectrum
-/

open PrimeSpectrum Set

namespace MaximalSpectrum

/-- For a commutative ring `R` with `1 ≠ 0`, the maximal ideals form a quasicompact space
in the subspace topology induced by the Zariski topology on the prime spectrum.
Nontriviality excludes the zero ring, whose maximal spectrum is empty, but is not needed
in the proof. -/
public lemma compactSpace (R : Type*) [CommRing R] [_hR : Nontrivial R] :
    CompactSpace (MaximalSpectrum R) := by
  classical
  refine ⟨isCompact_iff_finite_subcover.mpr ?_⟩
  intro ι U hU hcover
  let P (f : R) := ∃ i, toPrimeSpectrum ⁻¹' (basicOpen f : Set (PrimeSpectrum R)) ⊆ U i
  have hlocal (p : Ideal R) (hp : p.IsPrime) : ∃ f : R, f ∉ p ∧ P f := by
    obtain ⟨m, hm, hpm⟩ := Ideal.exists_le_maximal p hp.ne_top
    let x : MaximalSpectrum R := ⟨m, hm⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover (mem_univ x))
    obtain ⟨_, ⟨_, ⟨f, rfl⟩, rfl⟩, hf, hsub⟩ :=
      (isTopologicalBasis_basic_opens.induced toPrimeSpectrum).isOpen_iff.mp (hU i) x hi
    exact ⟨f, fun h ↦ hf (hpm h), i, hsub⟩
  obtain ⟨κ, _, f, hspan, hf⟩ :=
    Ideal.exists_finite_span_range_eq_top_of_forall_isPrime_exists_not_mem P hlocal
  choose i hi using hf
  refine ⟨(finite_range i).toFinset, fun x _ ↦ ?_⟩
  have hx : x.toPrimeSpectrum ∈ ⨆ j, basicOpen (f j) := by
    rw [iSup_basicOpen_eq_top_iff.mpr hspan]
    exact mem_univ _
  obtain ⟨j, hj⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
  exact mem_iUnion₂.mpr ⟨i j, (finite_range i).mem_toFinset.mpr (mem_range_self j), hi j hj⟩

end MaximalSpectrum
