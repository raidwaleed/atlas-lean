/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.TableInteriorBounds
import Mathlib.Tactic.NormNum

/-! # Tests for the cross-product contrast at the margin threshold -/

open MathlibExt MathlibExt.Probability.Statistics.MantelHaenszel

-- A diagonal table has zero denominator, so the bound holds even for ε > 1 = ψ.
example (ε : ℝ) (hε : 0 < ε) :
    (1 / 2 : ℝ) ^ 2 * ε / (4 * (1 + 1 + ε)) * 2 ≤ 1 / 2 := by
  have h := interior_margins_odds_gap 1 (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 1)
    (1 / 2) 1 ε le_rfl (by norm_num) le_rfl zero_lt_one hε
    (by intro i; norm_num) (by left; simp)
  norm_num at h ⊢
  exact h

-- An anti-diagonal table has positive denominator and |R - ψ| = ψ.
example (ψ : ℝ) (hψ : 0 < ψ) :
    (1 / 2 : ℝ) ^ 2 * ψ / (4 * (1 + ψ + ψ)) * 2 ≤ ψ * (1 / 2) := by
  have h := interior_margins_odds_gap 1 (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 0)
    (1 / 2) ψ ψ le_rfl (by norm_num) le_rfl hψ hψ
    (by intro i; norm_num) (by right; simp [summaryOddsRatio, abs_of_pos hψ])
  norm_num [abs_mul, abs_of_pos hψ] at h ⊢
  exact h
