/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Process.BrownianVector

/-! # A translated real Brownian motion in dimension one -/

open MeasureTheory ProbabilityTheory
open scoped NNReal

example {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P) (x : EuclideanSpace ℝ (Fin 1)) :
    IsBrownianVector (fun t ω ↦ WithLp.toLp 2 fun i ↦ W t ω + x i) x P := by
  refine isBrownianVector_iff.mpr ⟨iIndepFun.of_subsingleton, fun i ↦ ?_⟩
  simpa using hW
