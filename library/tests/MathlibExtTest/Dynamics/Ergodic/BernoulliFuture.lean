/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Dynamics.Ergodic.BernoulliFuture

open MeasureTheory Set BernoulliFuture
open MathlibExt.Dynamics.Ergodic.BernoulliShift (shift)

variable (p : Measure Bool) [IsProbabilityMeasure p]

example (E : Set (ℕ → Bool)) :
    let μ := Measure.infinitePi fun _ : ℕ => p
    MemShiftRange μ 0 E ↔ NullMeasurableSet E μ :=
  ((shift_range_mod_null_of_finite p 0).2.1 E).2.2

-- The pullback of a completed input has a representative in the raw future.
example (n : ℕ) (E : Set (ℕ → Bool)) :
    let μ := Measure.infinitePi fun _ : ℕ => p
    NullMeasurableSet E μ →
      ∃ B, MeasurableSet[future Bool n] B ∧ (shift^[n]) ⁻¹' E =ᵐ[μ] B := by
  intro μ hE
  obtain ⟨hraw, hcomp, -⟩ := (shift_range_mod_null_of_finite p n).2.1 ((shift^[n]) ⁻¹' E)
  exact hraw.mp (hcomp.mpr ⟨E, hE, .rfl⟩)

-- The event contains the all-true sequence but represents the empty class.
example : ∀ n, MemShiftRange (Measure.infinitePi fun _ : ℕ => Measure.dirac false) n
    {x : ℕ → Bool | x 0 = true} := by
  apply (independent_and_exact_of_finite (Measure.dirac false) _).2.mpr
  left
  rw [ae_eq_empty, Measure.infinitePi_dirac (fun _ : ℕ => false)]
  simp
