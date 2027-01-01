/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.SpecialFunctions.RadialHankelTransform

/-! # The radial Hankel transform through an ordinary import

The definition is public, so a file that imports the module in the ordinary way can apply and
unfold it. -/

open MeasureTheory Set Real MetaMathlibExt

namespace RadialHankelTransformTest

-- The arguments are the order, the function and the point, and the formula can be unfolded.
example (ν : ℝ) (f : ℝ → ℂ) (r : ℝ) :
    RadialHankel.transform ν f r = (((2 * π) ^ (-(ν + 1)) : ℝ) : ℂ) *
      ∫ s in Ioi (0 : ℝ), f s * (((s / r) ^ ν : ℝ) : ℂ) * besselJ ν ((r * s : ℝ) : ℂ) * (s : ℂ) :=
  rfl

-- No condition on the function or on the point is needed.
example (ν r : ℝ) : RadialHankel.transform ν (fun _ ↦ 0) r = 0 := by
  simp [RadialHankel.transform]

end RadialHankelTransformTest
