/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Fourier.HardyUncertainty

import Mathlib.Tactic.NormNum

open MeasureTheory
open scoped FourierTransform

open MathlibExt.Analysis.Fourier.HardyUncertainty

-- With `a = b = 2`, both Gaussian bounds force `f = 0` almost everywhere.
example (C : ℝ) (f : ℝ → ℂ) (hC : 0 < C) (hfm : Measurable f)
    (hf : ∀ᵐ x, ‖f x‖ ≤ C * Real.exp (-Real.pi * 2 * x ^ 2))
    (hFf : ∀ᵐ ω, ‖𝓕 f ω‖ ≤ C * Real.exp (-Real.pi * 2 * ω ^ 2)) :
    f =ᵐ[volume] 0 :=
  ((hardy_uncertainty_principle (a := 2) (b := 2) (by norm_num) (by norm_num)).1
    C f hC hfm hf hFf).2.1 (by norm_num)

-- The hypothesis `1 < a * b` cannot be dropped: for `a = b = 1/2` some function satisfying both
-- bounds is not zero almost everywhere.
example : ∃ (C : ℝ) (f : ℝ → ℂ), 0 < C ∧ Measurable f ∧
    (∀ᵐ x, ‖f x‖ ≤ C * Real.exp (-Real.pi * (1 / 2) * x ^ 2)) ∧
    (∀ᵐ ω, ‖𝓕 f ω‖ ≤ C * Real.exp (-Real.pi * (1 / 2) * ω ^ 2)) ∧
    ¬ f =ᵐ[volume] 0 := by
  obtain ⟨-, g, hg, hind⟩ := (hardy_uncertainty_principle (a := 1 / 2) (b := 1 / 2)
    (by norm_num) (by norm_num)).2 (by norm_num)
  obtain ⟨hm, C, hC, h1, h2⟩ := hg 0
  refine ⟨C, g 0, hC, hm, h1, h2, fun h0 ↦ ?_⟩
  have := hind {0} (fun _ ↦ 1) (by
    filter_upwards [h0] with x hx
    simpa using hx) 0 (Finset.mem_singleton_self 0)
  exact one_ne_zero this
