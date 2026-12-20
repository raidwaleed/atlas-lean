/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SimpleGraph.PlanarRanks
import Mathlib.Data.Fintype.Basic

/-!
# Tests for the three-rank characterization of straight-line planarity
-/

open SimpleGraph.PlanarRanks

-- Each of three vertices has one coordinate in which it wins outright.
example : (⊤ : SimpleGraph (Fin 3)).IsPlanar := by
  apply planar_of_ranks (x := fun v => if v = 0 then 1 else 0)
    (y := fun v => if v = 1 then 1 else 0) (z := fun v => if v = 2 then 1 else 0)
  · decide
  · decide

-- The empty graph needs no rank values, even though the bound is zero.
example : ∃ x y z : Fin 0 → ℕ, ∀ a, x a < 0 ∧ y a < 0 ∧ z a < 0 := by
  have h : (⊥ : SimpleGraph (Fin 0)).IsPlanar := .inl (by simp)
  obtain ⟨x, y, z, hb, -⟩ := exists_of_planar h
  exact ⟨x, y, z, by simpa only [Fintype.card_fin] using hb⟩
