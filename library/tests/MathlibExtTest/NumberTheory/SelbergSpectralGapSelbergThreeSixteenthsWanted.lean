/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SelbergSpectralGapSelbergThreeSixteenthsWanted

/-!
# Tests for Selberg's 3/16 theorem

Positive eigenvalues of congruence subgroups are at least `3/16`; in particular `1/8` is never an
eigenvalue of a congruence subgroup.
-/

namespace MathlibExtTest.NumberTheory.SelbergSpectralGapSelbergThreeSixteenthsWanted

open MathlibExt.NumberTheory.SelbergSpectralGap
open scoped MatrixGroups

-- A positive eigenvalue of a congruence subgroup is at least `3/16`.
example {Γ : Subgroup SL(2, ℤ)} (hΓ : IsCongruenceSubgroup Γ) {lam : ℝ}
    (hlam : IsEigenvalue Γ lam) (hpos : 0 < lam) : 3 / 16 ≤ lam :=
  le_of_not_gt fun h => selberg_threeSixteenths_wanted Γ hΓ lam hlam ⟨hpos, h⟩

-- No congruence subgroup has the eigenvalue `1/8`.
example {Γ : Subgroup SL(2, ℤ)} (hΓ : IsCongruenceSubgroup Γ) : ¬ IsEigenvalue Γ (1 / 8) :=
  fun h => selberg_threeSixteenths_wanted Γ hΓ _ h ⟨by norm_num, by norm_num⟩

end MathlibExtTest.NumberTheory.SelbergSpectralGapSelbergThreeSixteenthsWanted
