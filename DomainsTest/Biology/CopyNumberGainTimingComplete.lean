/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.CopyNumberGainTimingComplete
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for `Domains.Biology.CopyNumberGainTimingComplete`

Positive tests on a singular `2 × 2` history matrix (`det = 0`) and on a mixed-length
two-history family (`K = ![0, 1]`, attained maximum `1`), plus a genuine negative boundary
test showing that dropping `G.toMatrix.det = 0` allows an invertible `2 × 2` history matrix
whose `stateFreq` is injective on `timeSimplex 1`.
-/

namespace DomainsTest.Biology.CopyNumberGainTimingComplete

open Domains.Biology.CancerGenomics.CopyNumberGainTiming
open WantedExt.Biology.CopyNumberGainTimingWanted

private def singularG : HistoryMatrix (Fin 2) 1 where
  copies := fun _ _ => 1
  stage_pos := fun k => by fin_cases k <;> decide

private def identityG : HistoryMatrix (Fin 2) 1 where
  copies := fun j k => if j = k then 1 else 0
  stage_pos := fun k => by fin_cases k <;> decide

/-- Positive test 1: a singular `2 × 2` history matrix (`copies = 1`, `det = 0`) has
non-injective `stateFreq` on `timeSimplex 1`. -/
example : ¬ Set.InjOn singularG.stateFreq (timeSimplex 1) := by
  have hdet : singularG.toMatrix.det = 0 := by
    rw [Matrix.det_fin_two]
    simp [singularG, HistoryMatrix.toMatrix]
  exact (copyNumberGainTiming_bounds (α := Unit) (ι := Fin 2)).1 1 singularG hdet

/-- Positive test 2: mixed-length family (`K false = 0`, `K true = 1`) with `q = ![1/2, 1/2]`
attains its maximum stage value (`1`, nonzero) over both histories. -/
example :
    let K : Bool → ℕ := fun b => if b then 1 else 0
    let H0 : HistoryMatrix (Fin 2) 0 :=
      { copies := fun _ _ => 1, stage_pos := fun k => by fin_cases k; decide }
    let H : (h : Bool) → HistoryMatrix (Fin 2) (K h) := fun h =>
      match h with
      | false => H0
      | true => identityG
    let q : Fin 2 → ℝ := fun _ => 1 / 2
    ∃ (h : Bool) (t : Fin (K h + 1) → ℝ),
      t ∈ (H h).feasible q ∧ t ⟨0, Nat.succ_pos _⟩ = 1 := by
  intro K H0 H q
  have h0feas : (fun _ : Fin 1 => (1 : ℝ)) ∈ (H false).feasible q := by
    refine ⟨⟨fun _ => by norm_num, by simp⟩, ?_⟩
    ext j
    fin_cases j <;>
      simp [H, H0, q, HistoryMatrix.toMatrix, HistoryMatrix.stageCopies, Matrix.mulVec,
        dotProduct, Matrix.vecMulVec]
  obtain ⟨h, t, ht, hmax⟩ :=
    (copyNumberGainTiming_bounds (α := Bool) (ι := Fin 2)).2 K H q ⟨false, _, h0feas⟩
      (fun _ => ⟨0, Nat.succ_pos _⟩)
  have hle1 : t ⟨0, Nat.succ_pos _⟩ ≤ 1 := by
    have hsum := ht.1.2
    have hnn := ht.1.1
    calc t ⟨0, Nat.succ_pos _⟩
        ≤ ∑ k : Fin (K h + 1), t k :=
          Finset.single_le_sum (fun k _ => hnn k) (Finset.mem_univ _)
      _ = 1 := hsum
  have hge1 : 1 ≤ t ⟨0, Nat.succ_pos _⟩ :=
    hmax.2 ⟨false, fun _ => 1, h0feas, rfl⟩
  exact ⟨h, t, ht, le_antisymm hle1 hge1⟩

/-- Genuine negative boundary test: dropping `G.toMatrix.det = 0` on the invertible `2 × 2`
identity history matrix (`det = 1 ≠ 0`) yields an injective `stateFreq` on `timeSimplex 1`. -/
example : Set.InjOn identityG.stateFreq (timeSimplex 1) := by
  intro t₁ ht₁ t₂ ht₂ heq
  have hwt : ∀ t ∈ timeSimplex 1, identityG.weightedTime t = 1 := fun t ht => by
    have hsc : ∀ k : Fin 2, identityG.stageCopies k = 1 := fun k => by
      fin_cases k <;> simp [identityG, HistoryMatrix.stageCopies, HistoryMatrix.toMatrix]
    simpa [HistoryMatrix.weightedTime, hsc, Fin.sum_univ_two] using ht.2
  have hsf : ∀ t ∈ timeSimplex 1, identityG.stateFreq t = t := fun t ht => by
    funext j
    simp only [HistoryMatrix.stateFreq, hwt t ht, div_one]
    fin_cases j <;> simp [identityG, HistoryMatrix.toMatrix, Matrix.mulVec, dotProduct]
  rw [hsf t₁ ht₁, hsf t₂ ht₂] at heq
  exact heq

end DomainsTest.Biology.CopyNumberGainTimingComplete
