/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.ContinuumLimsupConstant
import MathlibExt.Analysis.ContinuumLimsupConstant.LogTest
import MathlibExt.Analysis.ContinuumLimsupConstant.RowVariation

/-!
# Tests for the log-modulus ratio along continua
-/

open Filter MathlibExt.Analysis.ContinuumLimsupConstantWanted
open scoped Real

-- The zero branch takes precedence over any value of the logarithmic denominator.
example {f : ℂ → ℂ} {z : ℂ} (hf : f z = 0) : Ratio f z = ⊥ := by simp [Ratio, hf]

-- The nonzero branch uses real division, including a zero logarithmic denominator.
example {f : ℂ → ℂ} {z : ℂ} (hf : f z ≠ 0) (hz : Complex.wimanMaximumModulus f ‖z‖ = 1) :
    Ratio f z = 0 := by simp [Ratio, hf, hz]

-- Clipping at one keeps the logarithm finite at a zero.
example : Band.clip 0 = 0 := by simp [Band.clip]

-- At a full turn the constant is independent of the base point.
example (w : ℂ) : Band.rotation (fun _ => 1) w (2 * π) = 2 * π := by
  simpa [Function.comp_def] using Band.rotation_turn (F := fun _ => 1) (by fun_prop) w

-- The probability kernel keeps the constant density unchanged.
example {T s : ℝ} (hT : 0 < T) (hs : 0 < s) (x : ℝ) : Band.avg s (fun _ => 1) x = 1 := by
  have h : Band.Density T (fun _ => 1) :=
    ⟨measurable_const, fun _ => rfl, fun _ => ⟨zero_le_one, le_rfl⟩⟩
  have hh := (Band.averaging hT).mass hs h
  simp only [Band.avg, mul_one, intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hh
  conv_rhs at hh => rw [← mul_one T]
  simpa only [Band.avg, mul_one] using mul_left_cancel₀ hT.ne' hh

-- All the quantifiers and the original filter are retained.
example (f : ℂ → ℂ) (hf : DifferentiableOn ℂ f Set.univ) (ht : Complex.IsTranscendental f)
    (Γ : Set ℂ) (hc : IsClosed Γ) (hp : IsConnected Γ) (hu : ¬Bornology.IsBounded Γ) :
    (-1 : EReal) ≤ limsup (Ratio f) (cocompact ℂ ⊓ 𝓟 Γ) :=
  conjecture_holds f hf ht Γ ⟨hc, hp, hu⟩
