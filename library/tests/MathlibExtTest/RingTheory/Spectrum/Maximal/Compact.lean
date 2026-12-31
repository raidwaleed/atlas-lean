/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RingTheory.Spectrum.Maximal.Compact

-- A relatively open cover of the maximal spectrum of the integers has a finite subcover.
example {ι : Type*} (U : ι → Set (MaximalSpectrum ℤ)) (hU : ∀ i, IsOpen (U i))
    (h : (⋃ i, U i) = Set.univ) : ∃ s : Finset ι, (⋃ i ∈ s, U i) = Set.univ := by
  obtain ⟨s, hs⟩ := (MaximalSpectrum.compactSpace ℤ).isCompact_univ.elim_finite_subcover U hU h.ge
  exact ⟨s, Set.univ_subset_iff.mp hs⟩
