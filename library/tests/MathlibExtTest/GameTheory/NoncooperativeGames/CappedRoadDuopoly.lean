/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.NoncooperativeGames.CappedRoadDuopoly
import Mathlib.Tactic

open MathlibExt.GameTheory.CappedRoadDuopoly

example : load 4 1 2 3=2 / 5 := by norm_num [load]

-- The second road may have no congestion at all. At equal tolls nobody then uses the first road.
example (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) (first : 0 < x → 1 * x + 2 ≤ 0 * (1 - x) + 2)
    (second : x < 1 → 0 * (1 - x) + 2 ≤ 1 * x + 2) : x = 0 :=
  ((eq_load_iff 1 0 2 2 x (by norm_num)).mpr ⟨hx, first, second⟩).trans (by norm_num [load])
