/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import MathlibExt.Analysis.Complex.ElementaryFactor

open WantedExt.Analysis.ElementaryFactorWanted

namespace MathlibExtTest

-- The factor is given by its defining formula.
example (m : ℕ) (w : ℂ) : (elementaryFactor m).1 w =
    (1 - w) * Complex.exp (∑ j ∈ Finset.Icc 1 m, w ^ j / (j : ℂ)) := rfl

-- Index zero: the sum is empty, and `E₀(w) = 1 - w`.
example (w : ℂ) : (elementaryFactor 0).1 w = 1 - w := by simp [elementaryFactor]

-- Index two: `E₂(w) = (1 - w) exp (w + w² / 2)`.
example (w : ℂ) : (elementaryFactor 2).1 w = (1 - w) * Complex.exp (w + w ^ 2 / 2) := by
  simp [elementaryFactor, Finset.sum_Icc_succ_top]

-- Every factor has the value `1` at `0`.
example (m : ℕ) : (elementaryFactor m).1 0 = 1 := by
  rw [(elementaryFactor m).2, Finset.sum_eq_zero fun j hj ↦ ?_]
  · simp
  · simp [show j ≠ 0 by have := Finset.mem_Icc.mp hj; omega]

-- The prescribed zero is at `1`, and there is no other one.
example (m : ℕ) (w : ℂ) : (elementaryFactor m).1 w = 0 ↔ w = 1 := by
  rw [(elementaryFactor m).2, mul_eq_zero, sub_eq_zero]
  exact ⟨fun h ↦ (h.resolve_right (Complex.exp_ne_zero _)).symm, fun h ↦ Or.inl h.symm⟩

-- The exponent is the Taylor polynomial of `-log (1 - w)` of degree `m`.
example (m : ℕ) (w : ℂ) :
    (elementaryFactor m).1 w = (1 - w) * Complex.exp (-Complex.logTaylor (m + 1) (-w)) := by
  rw [(elementaryFactor m).2]
  congr 2
  induction m with
  | zero => simp [Complex.logTaylor_succ, Complex.logTaylor_zero]
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, Complex.logTaylor_succ (m + 1), Pi.add_apply]
    have h : (-1 : ℂ) ^ (m + 1 + 1) * (-w) ^ (m + 1) = -w ^ (m + 1) := by
      rw [neg_pow w, ← mul_assoc, ← pow_add, show m + 1 + 1 + (m + 1) = 2 * (m + 1) + 1 by ring,
        pow_succ, pow_mul]
      simp
    rw [h]
    ring

end MathlibExtTest
