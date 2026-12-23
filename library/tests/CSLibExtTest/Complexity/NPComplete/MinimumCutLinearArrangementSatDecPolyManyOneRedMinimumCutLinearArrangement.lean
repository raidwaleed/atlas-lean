/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Tactic.IntervalCases
import CSLibExt.Complexity.NPComplete.MinimumCutLinearArrangementSatDecPolyManyOneRedMinimumCutLinearArrangement

namespace CSLibExtTest.Complexity.NPComplete
namespace MinimumCutLinearArrangementSatDecPolyManyOneRedMinimumCutLinearArrangement

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.MinimumCutLinearArrangement

example : minimumCutLinearArrangementDec
    (bitEncode ((4, [(0, 2), (2, 1), (1, 3)], 1) : MinimumCutLinearArrangementInstance)) =
      true := by
  simp only [minimumCutLinearArrangementDec, bitDecode_bitEncode, decide_eq_true_eq]
  constructor
  · simp [WellFormed]
  · refine ⟨[0, 2, 1, 3], ?_, ?_⟩
    · decide
    · intro j hj
      change j + 1 < 4 at hj
      have h : j ≤ 2 := by omega
      interval_cases j <;> decide

open Cslib.CookLevin

example : ∃ f : List Bool → List Bool,
    minimumCutLinearArrangementDec (f (encodeCNF [[(0, true), (1, true)], [(1, false)]])) = true ∧
    minimumCutLinearArrangementDec (f (encodeCNF [[(0, true)], [(0, false)]])) = false ∧
    minimumCutLinearArrangementDec (f []) = false := by
  obtain ⟨f, _, hf⟩ := satDec_polyManyOneRed_minimumCutLinearArrangement
  refine ⟨f, ?_, ?_, ?_⟩
  · rw [← hf]
    apply ite_eq_left
    refine ⟨_, rfl, fun n => decide (n = 0), ?_⟩
    intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact ⟨0, true, by decide, by decide⟩
    · exact ⟨1, false, by decide, by decide⟩
  · rw [← hf]
    apply ite_eq_right
    rintro ⟨φ, hφ, τ, hτ⟩
    have he : φ = [[(0, true)], [(0, false)]] := encodeCNF_injective hφ
    subst φ
    obtain ⟨x, b, hm, hv⟩ := hτ [(0, true)] (by simp)
    obtain ⟨y, d, hn, hw⟩ := hτ [(0, false)] (by simp)
    simp only [List.mem_singleton, Prod.mk.injEq] at hm hn
    obtain ⟨rfl, rfl⟩ := hm
    obtain ⟨rfl, rfl⟩ := hn
    simp [hv] at hw
  · rw [← hf]
    apply ite_eq_right
    rintro ⟨φ, hφ, _⟩
    have h := congrArg decodeCNF hφ
    rw [decodeCNF_encodeCNF, show decodeCNF [] = none from rfl] at h
    contradiction

end MinimumCutLinearArrangementSatDecPolyManyOneRedMinimumCutLinearArrangement
end CSLibExtTest.Complexity.NPComplete
