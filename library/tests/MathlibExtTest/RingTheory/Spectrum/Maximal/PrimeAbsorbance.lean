/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RingTheory.Spectrum.Maximal.PrimeAbsorbance

-- In a field every prime is zero, and the empty intersection is the unit ideal.
example (K : Type*) [Field K] : Finite (MaximalSpectrum K) := by
  apply MaximalSpectrum.finite_of_prime_absorbance
  intro p hp S hS hle
  obtain ⟨q, hq⟩ : S.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty.mp h, sInf_empty] at hle
    exact hp.ne_top (top_le_iff.mp hle)
  have : q.IsPrime := hS q hq
  exact ⟨q, hq, (Ideal.eq_bot_of_prime q).le.trans bot_le⟩
