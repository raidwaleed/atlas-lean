/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.MeasureTheory.Integral.ComplexEquality

open MathlibExt MeasureTheory

/-- The zero function still admits a unit phase, even without a finite measure. -/
example {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ ∀ᵐ _ ∂μ, (0 : ℂ) = z * (‖(0 : ℂ)‖ : ℂ) := by
  exact (norm_integral_eq_iff_common_phase μ (fun _ => 0) (integrable_zero _ _ _)).2.1.mp
    (by simp)

/-- The phase of a purely imaginary unit mass is uniquely `I`, not its conjugate. -/
example : ∃! z : ℂ, ‖z‖ = 1 ∧ ∀ᵐ _ ∂Measure.dirac (), Complex.I = z * (‖Complex.I‖ : ℂ) := by
  have H := norm_integral_eq_iff_common_phase (Measure.dirac ()) (fun _ => Complex.I)
    (integrable_const _)
  refine ⟨Complex.I, ⟨Complex.norm_I, ae_of_all _ fun _ => by simp⟩, fun z hz => ?_⟩
  simpa using H.2.2 (by simp) z hz
