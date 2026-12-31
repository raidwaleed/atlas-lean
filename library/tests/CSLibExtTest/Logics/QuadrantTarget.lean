/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Decidability.QuadrantTiling
import CSLibExt.Logics.QuadrantTarget
import Mathlib.Basic.Finite.Prod

/-! # Tests for quadrant tilings with a first-column target -/

open Cslib.Temporal.QuadrantTarget

-- The tile records which coordinates are positive. The two directions are distinct.
private def corner : Tiling (Bool × Bool)
    {s | s.2.1 = true ∧ s.2.2 = s.1.2} {s | s.2.2 = true ∧ s.2.1 = s.1.1}
    {(false, false)} {(true, false)} where
  tile z := (decide (0 < z.1), decide (0 < z.2))
  adjacent i n := by simp
  origin := rfl
  bottom i hi := by simp [hi]

-- The origin alone suffices, but a tile appearing only in another column does not.
example : corner.Hits {(false, false)} ∧ ¬corner.Hits {(true, false)} := by
  refine ⟨⟨0, rfl⟩, ?_⟩
  simp [Tiling.Hits, corner]

-- The target first occurs on the last row tested for l = q = 1.
example : corner.Hits {(false, true)} ∧ corner.tile (0, 0) ∉ ({(false, true)} : Set _) := by
  refine ⟨?_, by decide⟩
  rw [finite_test_for_periodic_hits corner _ (l := 1) (q := 1) (by decide)
    (fun n hn => by simp [corner, show 0 < n by omega])]
  exact ⟨1, by decide, rfl⟩

variable {T : Type*} [Finite T] {H V : Set (T × T)} {I J : Set T} (x : Tiling T H V I J)

-- Forgetting the bottom restrictions produces a witness for the ordinary quadrant problem.
example : Cslib.QuadrantTilingWanted.HasQuadrantTiling T H V :=
  ⟨x.tile, x.adjacent⟩

-- One pair of bounds and periods works across the whole grid, not one pair per line.
example : x.EventuallyPeriodic ↔ ∃ k l p q : ℕ, 0 < p ∧ 0 < q ∧
    (∀ i ≥ k, ∀ n, x.tile (i + p, n) = x.tile (i, n)) ∧
    (∀ n ≥ l, ∀ i, x.tile (i, n + q) = x.tile (i, n)) := by
  constructor
  · rintro ⟨⟨p, k, hp, h⟩, ⟨q, l, hq, v⟩⟩
    exact ⟨k, l, p, q, hp, hq, fun i hi => congrFun (h i hi), fun n hn => congrFun (v n hn)⟩
  · rintro ⟨k, l, p, q, hp, hq, h, v⟩
    exact ⟨⟨p, k, hp, fun i hi => funext (h i hi)⟩, ⟨q, l, hq, fun n hn => funext (v n hn)⟩⟩
