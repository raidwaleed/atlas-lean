/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Fourier.GaussianHalfCosine
import Mathlib.Tactic.NormNum

/-! # Normalization and frequency checks for the Gaussian cosine integral -/

open MathlibExt MeasureTheory Set

/-- At frequency zero the half-line integral is the mass of the unnormalized Gaussian. -/
example : IntegrableOn (fun y : ℝ => Real.exp (-(y ^ 2) / 2)) (Ici 0) ∧
    (∫ y : ℝ in Ici 0, Real.exp (-(y ^ 2) / 2)) = Real.sqrt (Real.pi / 2) := by
  simpa using gaussian_half_line_cosine 0

/-- Angular frequency `-2` gives the exponential factor `exp (-2)`. -/
example : (∫ y : ℝ in Ici 0, Real.exp (-(y ^ 2) / 2) * Real.cos (2 * y)) =
    Real.sqrt (Real.pi / 2) * Real.exp (-2) := by
  simpa only [neg_mul, Real.cos_neg, show -((-2 : ℝ) ^ 2) / 2 = -2 by norm_num] using
    (gaussian_half_line_cosine (-2)).2
