/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Convex.LengthSpace
import MathlibExt.Topology.MetricSpace.PointedLimit

/-! # Tests for closed-ball correspondences and pointed limits -/

open GromovHausdorff Metric PointedLimit Set

-- The identity on the open ball gives partners for both closed-ball endpoints.
example (ε : ℝ) (hε : 0 < ε) (hε1 : ε < 1) :
    ∃ x ∈ closedBall (0 : ℝ) 1, ∃ y ∈ closedBall (0 : ℝ) 1,
      |dist 1 x - dist y (-1)| ≤ 7 * ε := by
  obtain ⟨C, -, hX, hY, hd⟩ := closedBall_correspondence isLengthSpace_of_normedSpace
    isLengthSpace_of_normedSpace (0 : ℝ) (0 : ℝ) 1 ε zero_lt_one hε hε1 Subtype.val rfl
    (fun _ _ => by simpa using hε.le) (by
      intro y hy
      exact self_subset_thickening hε _ ⟨⟨y, ball_subset_ball (by linarith) hy⟩, rfl⟩)
  obtain ⟨y, hy⟩ := (hX 1).mpr (by norm_num [mem_closedBall, Real.dist_eq])
  obtain ⟨x, hx⟩ := (hY (-1)).mpr (by norm_num [mem_closedBall, Real.dist_eq])
  exact ⟨x, (hX x).mp ⟨_, hx⟩, y, (hY y).mp ⟨_, hy⟩, hd _ _ _ _ hy hx⟩

-- Every point of a second limit has a preimage at the same distance from the base point.
example {Y Z : Type*} [MetricSpace Y] [MetricSpace Z] [ProperSpace Y] [ProperSpace Z]
    (hY : IsLengthSpace Y) (hZ : IsLengthSpace Z) (q : Y) (r : Z)
    (h : PointedGHConverges (X := fun _ => Y) (fun _ => q) r) (z : Z) :
    ∃ y : Y, dist q y = dist r z := by
  obtain ⟨F, hF⟩ := unique_pointed_limit (fun _ => hY) hY hZ (fun _ => q) q r
    (pointedGHConverges_const q) h
  obtain ⟨y, rfl⟩ := F.surjective z
  exact ⟨y, by rw [← hF, F.dist_eq]⟩
