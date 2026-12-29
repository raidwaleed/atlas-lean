/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicGeometry.SeshadriConstantHarbourneRoe2009
import Mathlib.Tactic.NormNum

namespace MathlibExt.AlgebraicGeometry.SeshadriConstantWanted

example : (177 : ℝ) ≤ 560 * SeshadriConstant.seshadriConstant10 := by
  simpa only [mul_comm] using
    (div_le_iff₀ (by norm_num : (0 : ℝ) < 560)).mp harbourneRoe2009LowerBound_wanted

example : (4 / 13 : ℝ) < SeshadriConstant.seshadriConstant10 :=
  lt_of_lt_of_le (by norm_num : (4 / 13 : ℝ) < 177 / 560) harbourneRoe2009LowerBound_wanted

end MathlibExt.AlgebraicGeometry.SeshadriConstantWanted
