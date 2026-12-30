/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.Field.ZMod
import MathlibExt.NumberTheory.FunctionFieldMultiplicityErdosKacOmegaOneHFree

/-! # Tests of the Erdős–Kac interval limit for power-free polynomials -/

open MetaMathlibExt Filter Polynomial

namespace MathlibExtTest.NumberTheory.FunctionFieldMultiplicityErdosKacOmegaOneHFree

-- Every sufficiently large degree contains a cube-free example in the central window.
example : ∀ᶠ n : ℕ in atTop, ∃ f ∈ fixedDegreeMonic (ZMod 3) n,
    f ∈ hFree (ZMod 3) 3 ∧
      ((omegaMult (ZMod 3) 1 f : ℝ) - Real.log n) / Real.sqrt (Real.log n) ∈
        Set.Icc (-1 : ℝ) 1 := by
  classical
  have hlim := erdosKac_omegaOne_hFree (ZMod 3) 3 (by decide) (-1) 1 (by norm_num)
  have hpos : 0 < ∫ t : ℝ in (-1 : ℝ)..1, Real.exp (-(t^2) / 2) :=
    intervalIntegral.intervalIntegral_pos_of_pos_on
      ((by fun_prop : Continuous (fun t : ℝ => Real.exp (-(t^2) / 2))).intervalIntegrable _ _)
      (fun t _ => Real.exp_pos _) (by norm_num)
  have hfactor : 0 < 1 / Real.sqrt (2 * Real.pi) := by positivity
  filter_upwards [hlim.eventually (lt_mem_nhds (mul_pos hfactor hpos))] with n hn
  have hc := (div_pos_iff.mp hn).resolve_right (by
    rintro ⟨h, _⟩
    exact (Nat.cast_nonneg _).not_gt h)
  obtain ⟨f, hf⟩ := Finset.card_pos.mp (Nat.cast_pos.mp hc.1)
  exact ⟨f, (Finset.mem_filter.mp hf).1, (Finset.mem_filter.mp hf).2⟩

-- A single standardized value has limiting mass zero, also for square-free polynomials.
open scoped Classical in
example (a : ℝ) : Tendsto (fun n : ℕ =>
    (((fixedDegreeMonic (ZMod 2) n).filter fun f => f ∈ hFree (ZMod 2) 2 ∧
      a = ((omegaMult (ZMod 2) 1 f : ℝ) - Real.log n) / Real.sqrt (Real.log n)).card : ℝ) /
      (((fixedDegreeMonic (ZMod 2) n).filter (· ∈ hFree (ZMod 2) 2)).card : ℝ))
    atTop (nhds 0) := by
  simpa only [← le_antisymm_iff, intervalIntegral.integral_same, mul_zero] using
    erdosKac_omegaOne_hFree (ZMod 2) 2 (by decide) a a le_rfl

end MathlibExtTest.NumberTheory.FunctionFieldMultiplicityErdosKacOmegaOneHFree
