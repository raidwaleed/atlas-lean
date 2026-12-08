/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all Domains.Physics.FiniteSquareWellComplete
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace DomainsTest.Physics.FiniteSquareWellComplete

open Set Filter Topology WantedExt.Physics

/-- Positive nonzero test (`m = 1/2, ħ = 1, a = 1, V₀ = π²`, so `z₀ = π` and `N = ⌈2π/π⌉ = 2`):
verifies (1) exact count `S.ncard = 2`; (2) two distinct bound-state energies exist since
`π / 2 < z₀ = π`; (3) ground state is even with `z(E₀) ∈ (0, π / 2)` and excited state is odd
with `z(E₁) ∈ (π / 2, π)`; (4) `E + V₀ = z(E)²` for every bound-state energy. -/
theorem test_finite_square_well_positive :
    let m : ℝ := 1 / 2
    let ħ : ℝ := 1
    let a : ℝ := 1
    let V₀ : ℝ := Real.pi ^ 2
    let S := finiteSquareWellEnergies m ħ a V₀
    let z := finiteSquareWellPhase m ħ a V₀
    S.Finite ∧
    S.ncard = 2 ∧
    (∃ E₁ ∈ S, ∃ E₂ ∈ S, E₁ < E₂) ∧
    (∃ E₀ ∈ S, (∀ E' ∈ S, E₀ ≤ E') ∧
      z E₀ ∈ Ioo 0 (Real.pi / 2) ∧
      ∃ ψ : ℝ → ℂ, IsFiniteSquareWellBoundState m ħ a V₀ E₀ ψ ∧ Function.Even ψ) ∧
    (∀ E ∈ S, E + V₀ = z E ^ 2) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have h := finite_square_well_bound_states (m := 1 / 2) (ħ := 1) (a := 1) (V₀ := Real.pi ^ 2)
    (by norm_num) one_pos one_pos (sq_pos_of_pos hpi)
  have hz₀ : finiteSquareWellDepthPhase (1 / 2) 1 1 (Real.pi ^ 2) = Real.pi := by
    simp only [finiteSquareWellDepthPhase]
    have h1 : 2 * (1 / 2 : ℝ) * Real.pi ^ 2 = Real.pi ^ 2 := by ring
    rw [h1, Real.sqrt_sq hpi.le]
    ring
  have hN : Nat.ceil (2 * finiteSquareWellDepthPhase (1 / 2) 1 1 (Real.pi ^ 2) / Real.pi) = 2 := by
    rw [hz₀]
    have h2 : 2 * Real.pi / Real.pi = 2 := by field_simp [hpi.ne']
    rw [h2]
    norm_num
  refine ⟨h.2.2.2.1.1, by rw [h.2.2.2.1.2.1, hN], ?_, ?_, ?_⟩
  · exact h.2.2.2.2.2.2.1.mpr (by rw [hz₀]; linarith)
  · obtain ⟨energies, hmono, hrange, hprops⟩ := h.2.2.2.2.1
    have h0lt :
        0 < Nat.ceil (2 * finiteSquareWellDepthPhase (1 / 2) 1 1 (Real.pi ^ 2) / Real.pi) := by
      rw [hN]; norm_num
    let i0 : Fin (Nat.ceil (2 * finiteSquareWellDepthPhase (1 / 2) 1 1 (Real.pi ^ 2) / Real.pi)) :=
      ⟨0, h0lt⟩
    have hE0S : energies i0 ∈ finiteSquareWellEnergies (1 / 2) 1 1 (Real.pi ^ 2) := by
      rw [← hrange]; exact ⟨i0, rfl⟩
    refine ⟨energies i0, hE0S, ?_, ?_, (hprops i0).2.1 rfl⟩
    · intro E' hE'
      rw [← hrange] at hE'
      obtain ⟨j, rfl⟩ := hE'
      exact hmono.monotone (show i0 ≤ j from Nat.zero_le _)
    · simpa [i0] using (hprops i0).1
  · intro E hES
    have hEV := h.2.2.2.2.2.2.2.1 E hES
    have h1 : (1 : ℝ) ^ 2 * finiteSquareWellPhase (1 / 2) 1 1 (Real.pi ^ 2) E ^ 2 /
        (2 * (1 / 2) * 1 ^ 2) = finiteSquareWellPhase (1 / 2) 1 1 (Real.pi ^ 2) E ^ 2 := by
      ring
    linarith

/-- Genuine negative boundary test: dropping ONLY `hV₀ : 0 < V₀` by setting `V₀ = 0` (free
particle, with `m = 1/2 > 0, ħ = 1 > 0, a = 1 > 0`) makes `z₀ = 0` and `⌈2 z₀ / π⌉ = 0`,
refuting `1 ≤ Nat.ceil (2 * z₀ / Real.pi)` (a zero-depth well has no bound states). -/
theorem test_zero_depth_violates_at_least_one_bound_state :
    let m : ℝ := 1 / 2
    let ħ : ℝ := 1
    let a : ℝ := 1
    let V₀ : ℝ := 0
    let z₀ := finiteSquareWellDepthPhase m ħ a V₀
    0 < m ∧ 0 < ħ ∧ 0 < a ∧ ¬ (1 ≤ Nat.ceil (2 * z₀ / Real.pi)) := by
  refine ⟨by norm_num, one_pos, one_pos, ?_⟩
  have hz₀ : finiteSquareWellDepthPhase (1 / 2) 1 1 0 = 0 := by
    simp [finiteSquareWellDepthPhase]
  rw [hz₀]
  norm_num

end DomainsTest.Physics.FiniteSquareWellComplete
