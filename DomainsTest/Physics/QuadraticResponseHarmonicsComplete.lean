/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Physics.QuadraticResponseHarmonicsComplete
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for `Domains.Physics.QuadraticResponseHarmonicsComplete`

Positive nonzero test exercising `quadraticResponse_harmonics` on a two-tone input with distinct
positive frequencies `ω₁ = 1, ω₂ = 4` (all 7 listed frequencies `0, 1, 4, 2, 8, 5, 3` distinct)
and nonzero coefficients `a = 2, b = 3, A₁ = 1, A₂ = 2`, plus the cubic identity and continuous
odd nonlinearity `f(u) = u ^ 3`; and a genuine negative boundary test showing that dropping ONLY
the oddness hypothesis `∀ u, f (-u) = -f u` (taking constant `f(u) = 1`, `A = 1`, `ω = 1`)
falsifies `∫ t in 0..2π, z t * cos ((2 * 0) * 1 * t) = 0`.
-/

namespace DomainsTest.Physics.QuadraticResponseHarmonicsComplete

open WantedExt.Physics

/-- Positive nonzero test: `a = 2, b = 3, A₁ = 1, A₂ = 2, ω₁ = 1, ω₂ = 4` exercises all four
parts of `quadraticResponse_harmonics`: the exact two-tone quadratic expansion, spectral-line
positivity/uniqueness under `Nodup`, cubic harmonic decomposition, and vanishing even-cosine
(`n = 1`) and sine (`n = 1`) Fourier coefficients for `f(u) = u ^ 3`. -/
example (hnodup : ((quadraticResponseLines 2 3 1 2 1 4).map Prod.fst).Nodup) :
    let x : ℝ → ℝ := fun t => 1 * Real.cos (1 * t) + 2 * Real.cos (4 * t)
    let y : ℝ → ℝ := fun t => 2 * x t + 3 * (x t) ^ 2
    let S := quadraticResponseSpectrum 2 3 1 2 1 4
    y 0 = 33 ∧
    (∀ p ∈ S, 0 ≤ p.1 ∧ p.2 ≠ 0) ∧
    (∀ t : ℝ, (2 * Real.cos (1 * t)) ^ 3 =
      2 ^ 3 / 4 * (3 * Real.cos (1 * t) + Real.cos ((3 * 1) * t))) ∧
    (∫ t in (0 : ℝ)..(2 * Real.pi / 1),
      ((1 * Real.cos (1 * t)) ^ 3) * Real.cos ((2 * ((1 : ℕ) : ℝ)) * 1 * t)) = 0 ∧
    (∫ t in (0 : ℝ)..(2 * Real.pi / 1),
      ((1 * Real.cos (1 * t)) ^ 3) * Real.sin ((1 : ℕ) * 1 * t)) = 0 := by
  intro x y S
  obtain ⟨hQuad, hSpec, hCubic, hOdd⟩ := quadraticResponse_harmonics 2 3 1 2 1 4
  have hy0 : y 0 = 33 := (hQuad 0).trans (by norm_num)
  have hS := hSpec (by norm_num) (by norm_num) hnodup
  have hodd_res := hOdd (fun u : ℝ => u ^ 3) 1 1 (continuous_pow 3)
    (fun u => by ring) zero_lt_one
  exact ⟨hy0, hS.1, fun t => hCubic 2 1 t, hodd_res.2.2.2.1 1, hodd_res.2.2.2.2 1⟩

/-- Genuine negative boundary test: dropping ONLY the oddness hypothesis `∀ u, f (-u) = -f u`
(taking continuous `f(u) = 1`, `A = 1`, `ω = 1 > 0`, `T = 2 * π`) gives DC Fourier integral
`∫ t in 0..2π, 1 * cos(0) = 2 * π ≠ 0`, falsifying the vanishing of even cosine coefficients. -/
example :
    let f : ℝ → ℝ := fun _ => 1
    let z : ℝ → ℝ := fun t => f (1 * Real.cos (1 * t))
    let T : ℝ := 2 * Real.pi / 1
    Continuous f ∧ (0 : ℝ) < 1 ∧
    (∫ t in (0 : ℝ)..T, z t * Real.cos ((2 * (0 : ℕ)) * 1 * t)) ≠ 0 := by
  intro f z T
  refine ⟨continuous_const, zero_lt_one, ?_⟩
  simp only [z, f, T, div_one, Nat.cast_zero, mul_zero, zero_mul, Real.cos_zero, mul_one,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  positivity

end DomainsTest.Physics.QuadraticResponseHarmonicsComplete
