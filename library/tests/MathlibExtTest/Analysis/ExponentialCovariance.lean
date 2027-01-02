/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.ExponentialCovariance
import Mathlib.Tactic.NormNum

open ExponentialCovariance Filter
open scoped Topology

-- Side length two gives area four, while the rate times the length is one.
example : (∫ y in (0 : ℝ)..2, ∫ x in (0 : ℝ)..2, Real.exp (-(1 / 2) * |x - y|)) / 4 =
    2 * Real.exp (-1) := by
  simpa [φ, show (2 : ℝ) ^ 2 = 4 by norm_num] using
    average_and_limit.1 (1 / 2) 2 (by norm_num) (by norm_num)

-- At a fixed positive rate the same scaled limit holds as the side length grows.
example {T : ℝ} (hT : 0 < T) :
    Tendsto (fun L ↦ T * L * φ (T * L)) atTop (𝓝 2) :=
  average_and_limit.2.comp (tendsto_id.const_mul_atTop hT)
