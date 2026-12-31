/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.MetricBottleneckWanderingSalespersonHardness
import CSLibExt.Complexity.NPComplete.MetricBottleneckWanderingSalespersonNPComplete

/-! # Tests for the reduction to METRIC BOTTLENECK WANDERING SALESPERSON -/

namespace MetaMathlibExt.Complexity.NPComplete.MetricBottleneckWanderingSalesperson

example : Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec
    metricBottleneckWanderingSalespersonDec :=
  satDec_polyManyOneRed_metricBottleneckWanderingSalesperson

-- The path `0, 1, 2` with one edge listed in reverse, from `0` to `2`.
example : toWandering (3, [(0, 1), (2, 1)], 0, 2) =
    ((3, [[0, 1, 2], [1, 0, 1], [2, 1, 0]], 1), 0, 2) := by decide

example : MetricBottleneckWanderingSalespersonFeasible
    (toWandering (3, [(0, 1), (2, 1)], 0, 2)) :=
  ⟨[0, 1, 2], by decide, by decide, by decide, fun j hj => by
    have h : ∀ j < 2, BottleneckTravelingSalesman.dist
        (toWandering (3, [(0, 1), (2, 1)], 0, 2)).1.2.1 ([0, 1, 2].getD j 0)
        ([0, 1, 2].getD (j + 1) 0) ≤ 1 := by decide
    exact h j (Nat.lt_of_succ_lt_succ hj)⟩

-- The same graph has no Hamiltonian path from `0` to `1`: such a path starts with `0, 2`, and these
-- vertices have distance `2`.
example : ¬ MetricBottleneckWanderingSalespersonFeasible
    (toWandering (3, [(0, 1), (2, 1)], 0, 1)) := by
  rintro ⟨path, hp, hs, hf, hj⟩
  replace hp : path.Perm (List.range 3) := hp
  obtain ⟨a, b, c, rfl⟩ := List.length_eq_three.mp (by simpa using hp.length_eq)
  obtain rfl : a = 0 := Option.some.inj hs
  obtain rfl : c = 1 := Option.some.inj hf
  have hb : b < 3 := List.mem_range.mp (hp.mem_iff.mp (by simp))
  have hnd := hp.nodup_iff.mpr List.nodup_range
  obtain rfl : b = 2 := by
    simp at hnd
    omega
  exact absurd (hj 0 (by decide)) (by decide)

-- One vertex and no edge: the path consists of that vertex.
example : MetricBottleneckWanderingSalespersonFeasible (toWandering (1, [], 0, 0)) :=
  ⟨[0], by decide, by decide, by decide, fun _ hj =>
    absurd (Nat.lt_of_succ_lt_succ hj) (Nat.not_lt_zero _)⟩

-- With one edge, three vertices satisfy the bound on the number of vertices, and four do not.
example : toWandering (3, [(0, 1)], 0, 2) =
    ((3, [[0, 1, 2], [1, 0, 2], [2, 2, 0]], 1), 0, 2) := by decide

example : toWandering (4, [(0, 1)], 0, 2) = ((0, [], 1), 0, 2) := by decide

-- An edge repeated in reverse, a loop, and a final vertex out of range make an instance malformed.
example : toWandering (2, [(0, 1), (1, 0)], 0, 1) = ((0, [], 1), 0, 1) := by decide

example : toWandering (2, [(0, 1), (1, 1)], 0, 1) = ((0, [], 1), 0, 1) := by decide

example : toWandering (2, [(0, 1)], 0, 2) = ((0, [], 1), 0, 2) := by decide

-- The empty bitstring does not decode to an instance, so it is a no-instance.
example : metricBottleneckWanderingSalespersonDec [] = false := by
  have h : BitstringEncoding.bitDecode (α := MetricBottleneckWanderingSalespersonInstance) [] =
      none := by decide
  rw [metricBottleneckWanderingSalespersonDec, h]

example : Cslib.Complexity.NPComplete metricBottleneckWanderingSalespersonDec :=
  metricBottleneckWanderingSalesperson_npComplete

end MetaMathlibExt.Complexity.NPComplete.MetricBottleneckWanderingSalesperson
