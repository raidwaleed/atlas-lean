/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Distributions.ClassicalSemicircleLocations

/-!
# Tests for the classical semicircle eigenvalue locations

* Every classical location lies in `(-2, 2)`.
* For `N = 1` the semicircle mass of `[-2, γ 0]` is `1 / 2`, so `γ 0` is a median.
-/

namespace MathlibExtTest.Probability.Distributions.ClassicalSemicircleLocations

open ProbabilityTheory MathlibExt.Probability.ClassicalSemicircleLocationsWanted

example (N : ℕ) (hN : 1 ≤ N) (i : Fin N) :
    (classicalSemicircleLocations N hN).1 i ∈ Set.Ioo (-2 : ℝ) 2 :=
  ((classicalSemicircleLocations N hN).2 i).1

example : (∫ x in (-2 : ℝ)..(classicalSemicircleLocations 1 le_rfl).1 0, semicirclePDFReal x) =
    1 / 2 := by
  rw [((classicalSemicircleLocations 1 le_rfl).2 0).2]
  norm_num

end MathlibExtTest.Probability.Distributions.ClassicalSemicircleLocations
