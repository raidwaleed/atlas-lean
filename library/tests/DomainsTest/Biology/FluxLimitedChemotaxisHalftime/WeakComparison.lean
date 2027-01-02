/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.FluxLimitedChemotaxisHalftime.WeakComparison
import Mathlib.Tactic.Linarith

namespace FluxLimitedChemotaxis

open MeasureTheory Filter Topology Set
open scoped ENNReal ContDiff

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "Δ" => Laplacian.laplacian

variable {D : Set E} {a b L : ℝ} {ζ : E → ℝ} {u q : ℝ → E → ℝ} {V : ℝ → E → E}

-- The cover controls the entire spatial profile at every time, including the endpoints.
example (hD : IsCompact D) (hu : Evolution D a b L u V q) (hab : a ≤ b) :
    ∃ n : ℕ, Profile D (2 * n) (u b) := by
  obtain ⟨_, _, hc, hp⟩ := closed_profile_cover hD hu.time hu.space hu.nonneg
  obtain ⟨n, hn⟩ := hc b (right_mem_Icc.mpr hab)
  exact ⟨n, (hp n b hn).2⟩

-- A test may have a nonzero explicit time derivative and no dependence on the density.
example (hD : IsCompact D) (hL : 0 ≤ L) (hζ : Profile D L ζ)
    (hs : ∀ x ∉ D, ζ x = 0) (hu : Evolution D a b L u V q) :
    MonotoneOn (fun t ↦ ∫ _x in D, t) (Icc a b) := by
  apply weighted_comparison (k := fun t _ ↦ t) hD hL hζ hs hu
  refine ⟨fun _ ↦ continuousOn_id' _, fun _ _ ↦ continuous_const,
    ⟨max |a| |b|, fun t ht _ _ ↦ abs_le_max_abs_abs ht.1 ht.2⟩,
    ⟨0, le_rfl, fun s _ t _ h _ _ ↦ by simpa using sub_nonpos.mpr h.le⟩, 0, le_rfl, ?_⟩
  intro t _
  exact ⟨fun _ ↦ 1, fun _ ↦ (hasDerivAt_id' t).hasDerivWithinAt, continuous_const,
    integral_nonneg (fun _ ↦ zero_le_one), fun _ _ ↦ by simp⟩

-- A unit time interval compares its endpoints with exactly one allowance per unit area.
example (hD : IsCompact D) (hL : 0 ≤ L) (hζ : Profile D L ζ)
    (hs : ∀ x ∉ D, ζ x = 0) (hu : Evolution D 0 1 L u V q) (hp : Profile D 1 (u 0)) :
    (∫ x in D, ζ x * max (u 0 x - u 1 x) 0) ≤ volume.real D * allowance 1 L := by
  simpa using weighted_drop hD hL zero_le_one hζ hs hu
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one hp

end FluxLimitedChemotaxis
