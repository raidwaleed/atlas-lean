/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.SpecialFunctions.Trigonometric.RationalRotationCosineGap

/-! # Equality cases for the cosine gap -/

open MathlibExt Real

-- At denominator two the two representatives coincide, so only one congruence remains.
example (m : ℕ) (hm : 0 < m) (h : ¬2 ∣ m) :
    |cos ((m : ℝ) * (π / 2))| = 0 ↔ m ≡ 1 [MOD 2] := by
  simpa using ((rational_rotation_cosine_gap 1 2 m le_rfl (by decide) (by decide) hm).2 h).2

-- The negative residue attains the bound without the positive residue.
example : |cos ((2 : ℝ) * (2 * π / 5))| = cos (π / 5) := by
  have h := (rational_rotation_cosine_gap 2 5 2 (by decide) (by decide) (by decide)
    (by decide)).2 (by decide)
  simpa using h.2.mpr (Or.inr (by decide))

-- Multiple turns return to absolute cosine one.
example : |cos ((10 : ℝ) * (2 * π / 5))| = 1 := by
  simpa using (rational_rotation_cosine_gap 2 5 10 (by decide) (by decide) (by decide)
    (by decide)).1 (by decide)
