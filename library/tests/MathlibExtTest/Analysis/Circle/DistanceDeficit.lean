/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Circle.DistanceDeficit
import Mathlib.Tactic.NormNum

open MathlibExt MeasureTheory Set

variable {L : ℝ} [Fact (0 < L)]

-- A point mass has zero two-point energy.
example (x : AddCircle L) {ε : ℝ} (hε : 0 < ε) (hle : ε ≤ L / 4) :
    ∃ a : AddCircle L, (Measure.dirac x).real {y | ε ≤ dist a y} ≤ 0 := by
  have h := circle_distance_mass_concentration L (Measure.dirac x) ε
    (by rw [probReal_univ]; exact one_pos) hε hle
  simpa only [integral_dirac, dist_self, zero_mul, mul_zero, zero_div] using h

-- The endpoint radius is allowed, and the mass need not be one.
example (ν : Measure (AddCircle L)) [IsFiniteMeasure ν] (hm : ν.real univ = 2) :
    ∃ a : AddCircle L, ν.real {x | L / 4 ≤ dist a x} ≤
      2 * (∫ x, ∫ y, dist x y * (L - dist x y) ∂ν ∂ν) / (2 * (L / 4) * L) := by
  have hL : 0 < L := Fact.out
  simpa only [hm] using circle_distance_mass_concentration L ν (L / 4)
    (by rw [hm]; norm_num) (by positivity) le_rfl
