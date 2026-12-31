/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Kernels.CauchyApproximateIdentity
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # Tests for weak concentration, interval mass and the absence of a real L¹ limit -/

open MeasureTheory Filter MathlibExt
open scoped Topology

/-- The test `x ↦ exp(ix)` has norm one everywhere and is not integrable on the line. -/
example : Tendsto (fun h : ℝ => ∫ x : ℝ,
    ((h / (Real.pi * (x ^ 2 + h ^ 2)) : ℝ) : ℂ) * Complex.exp (x * Complex.I))
    (𝓝[>] 0) (𝓝 1) := by
  have h := cauchy_kernel_concentration_no_L1.2.1 (fun x => Complex.exp (x * Complex.I))
    (by fun_prop) ⟨1, fun x => (Complex.norm_exp_ofReal_mul_I x).le⟩
  simpa only [Complex.ofReal_zero, zero_mul, Complex.exp_zero] using h

/-- Combining unit mass with the strict tail estimate gives concentration on closed intervals. -/
example (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun h : ℝ => ∫ x in Set.Icc (-ε) ε, h / (Real.pi * (x ^ 2 + h ^ 2)))
      (𝓝[>] 0) (𝓝 1) := by
  obtain ⟨mass, _, tail, _⟩ := cauchy_kernel_concentration_no_L1
  have hs : MeasurableSet {x : ℝ | ε < |x|} := measurableSet_lt measurable_const
    continuous_abs.measurable
  have hc : Set.Icc (-ε) ε = {x : ℝ | ε < |x|}ᶜ := by ext; simp [abs_le]
  have ht := (tail ε hε).const_sub 1
  rw [sub_zero] at ht
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
  obtain ⟨_, hi, he⟩ := mass h hh
  rw [hc, setIntegral_compl hs hi, he]

/-- In particular, no real integrable candidate can be the limit along any positive sequence
of widths tending to zero. -/
example (g : ℝ → ℝ) (hg : Integrable g) (h : ℕ → ℝ) (hpos : ∀ n, 0 < h n)
    (ht : Tendsto h atTop (𝓝 0)) :
    ¬ Tendsto (fun n => ∫ x : ℝ, |h n / (Real.pi * (x ^ 2 + h n ^ 2)) - g x|) atTop (𝓝 0) := by
  have hbad := cauchy_kernel_concentration_no_L1.2.2.2 (fun x => g x) hg.ofReal h hpos ht
  simpa only [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] using hbad
