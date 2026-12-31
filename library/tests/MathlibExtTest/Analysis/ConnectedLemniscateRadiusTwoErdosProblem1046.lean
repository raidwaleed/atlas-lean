/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.ConnectedLemniscateRadiusTwoErdosProblem1046
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Tests for connected lemniscates in a disc of radius two -/

namespace MathlibExtTest.Analysis.ConnectedLemniscateRadiusTwoErdosProblem1046

open MathlibExt.Analysis.ConnectedLemniscateRadiusTwoErdosProblem1046Wanted

/-- The theorem, with its statement written out in full. -/
example (f : Polynomial ℂ) (hf : f.Monic) (hE : IsConnected {z : ℂ | ‖f.eval z‖ < 1}) :
    ∃ c : ℂ, ∀ z : ℂ, ‖f.eval z‖ < 1 → dist z c < 2 :=
  connectedLemniscateInDiscRadiusTwo_holds f hf hE

/-- The lemniscate of `z ^ n`, for `n ≠ 0`, is the open unit disc. -/
private theorem lemniscate_X_pow {n : ℕ} (hn : n ≠ 0) :
    lemniscate (Polynomial.X ^ n) = Metric.ball 0 1 := by
  ext z
  simp [lemniscate, pow_lt_one_iff_of_nonneg (norm_nonneg z) hn]

/-- The hypotheses hold for `z ^ n` with `n ≠ 0`, so the theorem is not vacuous. -/
example {n : ℕ} (hn : n ≠ 0) : ∃ c : ℂ, Metric.ball (0 : ℂ) 1 ⊆ Metric.ball c 2 := by
  have hE : IsConnected (lemniscate (Polynomial.X ^ n)) := by
    rw [lemniscate_X_pow hn]
    exact (convex_ball (0 : ℂ) 1).isConnected ⟨0, Metric.mem_ball_self one_pos⟩
  simpa only [lemniscate_X_pow hn] using
    connectedLemniscateInDiscRadiusTwo_holds _ (Polynomial.monic_X_pow n) hE

/-- The lemniscate of `z ^ 2 - 100` contains `10` and `-10`, so no disc of radius `2` contains
it: connectedness cannot be dropped. -/
private theorem not_subset_ball (c : ℂ) :
    ¬ lemniscate (Polynomial.X ^ 2 - Polynomial.C 100) ⊆ Metric.ball c 2 := by
  intro h
  have h1 : dist (10 : ℂ) c < 2 := h (by simp [lemniscate]; norm_num)
  have h2 : dist (-10 : ℂ) c < 2 := h (by simp [lemniscate]; norm_num)
  have h3 : dist (10 : ℂ) (-10) = 20 := by
    rw [dist_eq_norm]
    norm_num
  have h4 := dist_triangle_right (10 : ℂ) (-10) c
  linarith

/-- By the theorem, the lemniscate of `z ^ 2 - 100` is not connected. -/
example : ¬ IsConnected (lemniscate (Polynomial.X ^ 2 - Polynomial.C 100)) := fun hE =>
  let ⟨c, hc⟩ := connectedLemniscateInDiscRadiusTwo_holds _
    (Polynomial.monic_X_pow_sub_C 100 two_ne_zero) hE
  not_subset_ball c hc

end MathlibExtTest.Analysis.ConnectedLemniscateRadiusTwoErdosProblem1046
