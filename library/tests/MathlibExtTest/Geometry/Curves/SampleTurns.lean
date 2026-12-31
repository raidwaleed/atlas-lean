/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.Curves.SampleTurns

/-! # Endpoint, repetition, and rotation tests for sampled turns -/

open MathlibExt Set InnerProductGeometry

variable {n : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin n)

/-- No turn is possible with fewer than three positions on an open chain. -/
example (x y : V) : sampledTurn false ([] : List V) = 0 ∧ sampledTurn false [x] = 0 ∧
    sampledTurn false [x, y] = 0 := by
  by_cases h : y = x
  · subst y
    simp [sampledTurn]
  · simp [sampledTurn, sub_ne_zero.mpr h]

/-- A pause at the turnaround changes nothing. The open traversal turns once,
while closing it across coincident endpoints counts a second reversal. -/
example {x y : V} (h : x ≠ y) :
    sampledTurn false [x, y, y, x] = Real.pi ∧ sampledTurn true [x, y, y, x] = 2 * Real.pi := by
  have hp : angle (y - x) (x - y) = Real.pi := by
    rw [← neg_sub y x]
    exact angle_self_neg_of_ne_zero (sub_ne_zero.mpr h.symm)
  constructor
  · simp [sampledTurn, sub_ne_zero.mpr h, sub_ne_zero.mpr h.symm, hp]
  · rw [← sampledTurn_pair h]
    simp [sampledTurn, sub_ne_zero.mpr h, sub_ne_zero.mpr h.symm]

/-- Moving one copy of a repeated vertex to the other side of the seam preserves the turn. -/
example (x y z : V) : sampledTurn true [x, x, y, z] = sampledTurn true [x, y, z, x] :=
  sampledTurn_cyclic_eq (List.IsRotated.cons_append_singleton (a := x) (l := [x, y, z]))

/-- Traversing the same segment out and back twice counts both visits. -/
example {x y : V} (h : x ≠ y) : sampledTurn true [x, y, x, y] = 2 * sampledTurn true [x, y] := by
  simp [sampledTurn, sub_ne_zero.mpr h, sub_ne_zero.mpr h.symm, two_mul, add_assoc]

/-- A constant circle traversal and a constant arc on a singleton interval have no bend. -/
example (v : V) (a : ℝ) :
    circleBending (ContinuousMap.const _ v) = 0 ∧
    intervalBending (le_refl a) (ContinuousMap.const _ v) = 0 := by
  rw [circleBending_eq]
  exact ⟨sampledBending_const _ _ _ v, sampledBending_const _ _ _ v⟩
