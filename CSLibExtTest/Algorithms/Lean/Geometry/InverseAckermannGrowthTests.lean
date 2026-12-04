/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Geometry.InverseAckermannGrowth
import Mathlib.Analysis.Asymptotics.Lemmas

/-! # Growth of the Davenport–Schinzel inverse Ackermann hierarchy: tests -/

public section

namespace Cslib.Algorithms.Lean.Geometry.DavenportSchinzel.GrowthTests

open Filter
open scoped Asymptotics

/-- Positive test: ceiling base-two logarithm is little-o of ceiling halving (`k = 0`). -/
example : (fun t : ℕ ↦ (inverseAckermannLevel 1 t : ℝ)) =o[atTop]
    (fun t : ℕ ↦ (inverseAckermannLevel 0 t : ℝ)) :=
  inverseAckermannLevel_succ_isLittleO 0

/-- Positive test: iterated logarithm is little-o of ceiling base-two logarithm (`k = 1`). -/
example : (fun t : ℕ ↦ (inverseAckermannLevel 2 t : ℝ)) =o[atTop]
    (fun t : ℕ ↦ (inverseAckermannLevel 1 t : ℝ)) :=
  inverseAckermannLevel_succ_isLittleO 1

/-- Positive test: the inverse Ackermann function is little-o of iterated logarithm (`k = 2`). -/
example : (fun t : ℕ ↦ (inverseAckermann t : ℝ)) =o[atTop]
    (fun t : ℕ ↦ (inverseAckermannLevel 2 t : ℝ)) :=
  inverseAckermann_isLittleO_level 2

private theorem not_isLittleO_self_level (k : ℕ) :
    ¬ ((fun t : ℕ ↦ (inverseAckermannLevel k t : ℝ)) =o[atTop]
      (fun t : ℕ ↦ (inverseAckermannLevel k t : ℝ))) := by
  intro h
  have hev := (Asymptotics.isLittleO_iff.mp h) (by norm_num : (0 : ℝ) < 1 / 2)
  rw [eventually_atTop] at hev
  obtain ⟨N₁, hN₁⟩ := hev
  obtain ⟨N₂, hN₂⟩ := tendsto_atTop_atTop.mp (inverseAckermannLevel_tendsto_atTop k) 1
  let t := max N₁ N₂
  have h1 := hN₁ t (le_max_left _ _)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _)] at h1
  have h2 : (1 : ℝ) ≤ (inverseAckermannLevel k t : ℝ) := by
    exact_mod_cast hN₂ t (le_max_right _ _)
  linarith

/-- Negative test: the little-o comparison between adjacent rows does not reverse. -/
example (k : ℕ) :
    ¬ ((fun t : ℕ ↦ (inverseAckermannLevel k t : ℝ)) =o[atTop]
      (fun t : ℕ ↦ (inverseAckermannLevel (k + 1) t : ℝ))) :=
  fun h ↦ not_isLittleO_self_level k (h.trans (inverseAckermannLevel_succ_isLittleO k))

/-- Negative test: a fixed row is never little-o of the inverse Ackermann function. -/
example (k : ℕ) :
    ¬ ((fun t : ℕ ↦ (inverseAckermannLevel k t : ℝ)) =o[atTop]
      (fun t : ℕ ↦ (inverseAckermann t : ℝ))) :=
  fun h ↦ not_isLittleO_self_level k (h.trans (inverseAckermann_isLittleO_level k))

end Cslib.Algorithms.Lean.Geometry.DavenportSchinzel.GrowthTests
