/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.BrauerRealInvariant

/-!
# Tests for the invariant of the real Brauer group
-/

open AlgebraicGeometry.BrauerCoefficients
open WantedExt.AlgebraicGeometry.BrauerInteroperabilityWanted

namespace MathlibExtTest.BrauerRealInvariant

example (x : Br ℝ) : 2 • x = 0 := by
  apply real_invariant_comparison.injective
  rw [map_nsmul, map_zero]
  exact Subtype.ext (real_invariant_comparison x).property

example : ∃! x : Br ℝ, (real_invariant_comparison x).val = ↑(1 / 2 : ℚ) := by
  have h : (2 : ℕ) • (↑(1 / 2 : ℚ) : InvariantTarget) = 0 := by
    apply (AddCircle.nsmul_eq_zero_iff (by decide)).mpr
    exact ⟨1, by decide, by simp⟩
  obtain ⟨x, hx⟩ := real_invariant_comparison.surjective ⟨_, h⟩
  refine ⟨x, congrArg Subtype.val hx, fun y hy => real_invariant_comparison.injective ?_⟩
  rw [hx]
  exact Subtype.ext hy

end MathlibExtTest.BrauerRealInvariant
