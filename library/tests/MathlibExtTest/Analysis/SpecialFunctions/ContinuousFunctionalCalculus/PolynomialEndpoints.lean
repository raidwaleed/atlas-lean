/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.PolynomialEndpoints

/-! # Tests for polynomial endpoint correction -/

open Polynomial
open scoped Polynomial

example (t : ℂ) : ((X ^ 2 : ℂ[X]).subEndpointInterpolant).eval t = t ^ 2 - t := by
  simp [Polynomial.subEndpointInterpolant]

example : (0 : ℂ[X]).subEndpointInterpolant = 0 := by
  simp [Polynomial.subEndpointInterpolant]

-- Control the approximant on the whole interval without losing either exact endpoint.
example {f : ℝ → ℂ} (hf : ContinuousOn f (Set.Icc 0 1)) (h0 : f 0 = 0) (h1 : f 1 = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ p : ℂ[X], p.eval 0 = 0 ∧ p.eval 1 = 0 ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖p.eval (t : ℂ)‖ < ‖f t‖ + ε := by
  obtain ⟨p, hp, hq, h⟩ := exists_approx_zero_endpoints hf h0 h1 hε
  refine ⟨p, hp, hq, fun t ht => ?_⟩
  calc
    _ ≤ ‖p.eval (t : ℂ) - f t‖ + ‖f t‖ := norm_le_norm_sub_add _ _
    _ < ε + ‖f t‖ := add_lt_add_left (h t ht) _
    _ = _ := add_comm _ _
