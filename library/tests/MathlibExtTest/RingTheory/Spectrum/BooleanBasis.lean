/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RingTheory.Spectrum.BooleanBasis

open MathlibExt PrimeSpectrum

-- The zero ring has empty spectrum and still satisfies the separation statement.
example : IsEmpty (PrimeSpectrum PUnit) ∧ T2Space (PrimeSpectrum PUnit) :=
  ⟨inferInstance, (boolean_spectrum_clopen_complement (B := PUnit)).2.1⟩

example (b : Bool) : (basicOpen b : Set (PrimeSpectrum Bool))ᶜ = basicOpen (!b) := by
  have h := ((boolean_spectrum_clopen_complement (B := Bool)).2.2.2 b).2
  cases b <;> exact h
