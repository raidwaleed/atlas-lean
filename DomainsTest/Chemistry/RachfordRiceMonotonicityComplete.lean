/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Chemistry.RachfordRiceMonotonicityComplete
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum

/-! # Tests for `Domains.Chemistry.RachfordRiceMonotonicityComplete` -/

open Set
open WantedExt.Chemistry

namespace DomainsTest.Chemistry.RachfordRiceMonotonicityComplete

/-- Nonzero positive test for `rachford_rice_monotonicity`: on the symmetric binary mixture
`z = ![1 / 2, 1 / 2]`, `K = ![2, 1 / 2]`, we have `g 0 = 1 / 4 > 0`, `g 1 = -1 / 4 < 0`,
`dg (1 / 2) = -4 / 9 < 0`, unique interior root `β = 1 / 2`, and the degenerate case `K = ![1, 1]`
vanishes identically (`g 5 = 0`). -/
example :
    let z : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let K : Fin 2 → ℝ := ![2, 1 / 2]
    let g : ℝ → ℝ := fun β => ∑ i, z i * (K i - 1) / (1 + β * (K i - 1))
    let gDeg : ℝ → ℝ := fun β => ∑ i, z i * ((![1, 1] : Fin 2 → ℝ) i - 1) /
      (1 + β * ((![1, 1] : Fin 2 → ℝ) i - 1))
    g 0 = 1 / 4 ∧ g 1 = -(1 / 4) ∧ g (1 / 2) = 0 ∧
    (∀ β ∈ Icc (0 : ℝ) 1, g β = 0 → β = 1 / 2) ∧
    gDeg 5 = 0 := by
  intro z K g gDeg
  have hz₀ : ∀ i, 0 ≤ z i := fun i => by fin_cases i <;> norm_num [z]
  have hz : ∑ i, z i = 1 := by norm_num [Fin.sum_univ_two, z]
  have hK : ∀ i, 0 < K i := fun i => by fin_cases i <;> norm_num [K]
  have hmain := rachford_rice_monotonicity z K hz₀ hz hK
  rcases hmain with ⟨hg0, hg1, _, hnondeg, _, _, _⟩
  have hex : ∃ i, 0 < z i ∧ K i ≠ 1 := ⟨0, by norm_num [z], by norm_num [K]⟩
  rcases hnondeg hex with ⟨_, _, _, _, huniq⟩
  have hg0_val : g 0 = 1 / 4 := by
    change g 0 = (∑ i, z i * K i) - 1 at hg0
    rw [hg0]
    norm_num [Fin.sum_univ_two, z, K]
  have hg1_val : g 1 = -(1 / 4) := by
    change g 1 = 1 - ∑ i, z i / K i at hg1
    rw [hg1]
    norm_num [Fin.sum_univ_two, z, K]
  have hg_half : g (1 / 2) = 0 := by
    norm_num [g, Fin.sum_univ_two, z, K]
  have hdeg := (rachford_rice_monotonicity z (![1, 1] : Fin 2 → ℝ) hz₀ hz
    (fun i => by fin_cases i <;> norm_num)).2.2.2.2.2.2
    (fun i _ => by fin_cases i <;> norm_num) 5
  refine ⟨hg0_val, hg1_val, hg_half, ?_, hdeg⟩
  intro β hβ hgβ
  exact huniq β hβ (1 / 2) (by norm_num) hgβ hg_half

/-- Genuine negative boundary test (dropping `∀ i, 0 < K i`): on `z = ![1 / 2, 1 / 2]`
(`0 ≤ z i` and `∑ i, z i = 1` both hold) with non-positive `K = ![-1, 1]`, the witness
`0 < z 0 ∧ K 0 ≠ 1` holds, yet `g 0 = -1 < 1 = g 1`, so `StrictAntiOn g (Icc 0 1)` fails. -/
example :
    let z : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let K : Fin 2 → ℝ := ![-1, 1]
    let g : ℝ → ℝ := fun β => ∑ i, z i * (K i - 1) / (1 + β * (K i - 1))
    (∀ i, 0 ≤ z i) ∧ (∑ i, z i = 1) ∧ (∃ i, 0 < z i ∧ K i ≠ 1) ∧
    ¬ StrictAntiOn g (Icc (0 : ℝ) 1) := by
  intro z K g
  refine ⟨fun i => by fin_cases i <;> norm_num [z], by norm_num [Fin.sum_univ_two, z],
    ⟨0, by norm_num [z], by norm_num [K]⟩, fun hanti => ?_⟩
  have hlt : g 1 < g 0 := hanti (left_mem_Icc.mpr zero_le_one)
    (right_mem_Icc.mpr zero_le_one) zero_lt_one
  have hg0 : g 0 = -1 := by norm_num [g, Fin.sum_univ_two, z, K]
  have hg1 : g 1 = 1 := by norm_num [g, Fin.sum_univ_two, z, K]
  linarith

end DomainsTest.Chemistry.RachfordRiceMonotonicityComplete
