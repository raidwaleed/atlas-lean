/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Dynamics.SensitiveDependence
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Tests of sensitive dependence on initial conditions

The identity map of the real line has no sensitive dependence, and the doubling map
`x ↦ 2 * x` of the real line has it, with separation distance `1`.
-/

namespace MathlibExtTest.Dynamics.SensitiveDependence

open Function

-- The identity map never separates two points that start close together.
example : ¬ (sensitiveDependence (id : ℝ → ℝ) continuous_id).1 := by
  rw [(sensitiveDependence _ continuous_id).2]
  rintro ⟨δ, hδ, h⟩
  obtain ⟨y, n, -, hy, hlt⟩ := h 0 δ hδ
  simp only [iterate_id, id_eq] at hlt
  rw [dist_comm] at hlt
  exact lt_asymm hlt (Metric.mem_ball.mp hy)

-- The iterates of the doubling map multiply by powers of two.
private lemma iterate_double (m : ℕ) (z : ℝ) : (fun x : ℝ => 2 * x)^[m] z = 2 ^ m * z := by
  induction m generalizing z with
  | zero => simp
  | succ m ih =>
    rw [iterate_succ_apply', ih]
    ring

-- The doubling map separates any two distinct points by more than `1` eventually.
example : (sensitiveDependence (fun x : ℝ => 2 * x) (continuous_const.mul continuous_id)).1 := by
  rw [(sensitiveDependence _ _).2]
  refine ⟨1, one_pos, fun x ε hε => ?_⟩
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (2 / ε) (by norm_num : (1 : ℝ) < 2)
  refine ⟨x + ε / 2, n + 1, n.succ_pos, ?_, ?_⟩
  · rw [Metric.mem_ball, Real.dist_eq, show x + ε / 2 - x = ε / 2 by ring,
      abs_of_pos (by positivity)]
    linarith
  · rw [iterate_double, iterate_double, Real.dist_eq,
      show 2 ^ (n + 1) * x - 2 ^ (n + 1) * (x + ε / 2) = -(2 ^ n * ε) by ring, abs_neg,
      abs_of_pos (by positivity)]
    have h2 := (div_lt_iff₀ hε).mp hn
    linarith

end MathlibExtTest.Dynamics.SensitiveDependence
