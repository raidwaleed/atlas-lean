/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.ErdosProblem1048.Conjecture

/-!
# Tests for the failure of the large-component claim in Erdős problem 1048

* The large-component claim `conjecture` fails, so its companion `disprovedConjecture` holds.
* For every real `r` and natural `n`, the strict sublevel set of `zⁿ - rⁿ` contains `r`, so it is
  nonempty and a component bound for it is not vacuous.
-/

namespace MathlibExtTest.Analysis.ErdosProblem1048.Conjecture

open Polynomial MathlibExt.Analysis.ErdosProblem1048Wanted

/-- The large-component claim `conjecture` fails, so its companion `disprovedConjecture` holds. -/
example : disprovedConjecture :=
  conjecture_refuted

/-- For every real `r` and natural `n`, the strict sublevel set of `zⁿ - rⁿ` contains `r`, so it is
nonempty and a component bound for it is not vacuous. -/
example (r : ℝ) (n : ℕ) : (r : ℂ) ∈ openLevelSet ((X : ℂ[X]) ^ n - C ((r : ℂ) ^ n)) := by
  simp [openLevelSet]

end MathlibExtTest.Analysis.ErdosProblem1048.Conjecture
