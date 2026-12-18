/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.DataStructures.OpenAddressing.UnsuccessfulSearchExpectedProbes

namespace Cslib.Algorithms.Lean.OpenAddressing.Test

/-- An arbitrary probe sequence on two slots. -/
private def probe2 : ℕ → ℕ → Fin 2 := fun _ i => ⟨i % 2, Nat.mod_lt _ (by norm_num)⟩

/-- A two-slot table holding the key `5` in slot `0` and nothing in slot `1`. -/
private def halfTable : OpenAddressing ℕ ℕ 2 probe2 := ⟨#v[some (5, 0), none]⟩

/-- The empty two-slot table. -/
private def emptyTable : OpenAddressing ℕ ℕ 2 probe2 := ⟨#v[none, none]⟩

/-- A one-slot table holding the key `5`. -/
private def fullTable : OpenAddressing ℕ ℕ 1 (fun _ _ => 0) := ⟨#v[some (5, 0)]⟩

private lemma halfTable_absent : ∀ value : ℕ, ¬Stored halfTable 7 value := by
  rintro value ⟨j, hj⟩
  fin_cases j <;> cases hj

private lemma emptyTable_absent : ∀ value : ℕ, ¬Stored emptyTable 7 value := by
  rintro value ⟨j, hj⟩
  fin_cases j <;> cases hj

/-- Positive test for `expected_probes_unsuccessful_search_le` (bound): a two-slot table with
one occupied slot, `α = 1/2`, so the expected probe count of an unsuccessful search for the
absent key `7` is at most `2`. -/
example : TimeM.expectedTime (lookupWithProbeOrder halfTable 7 (by norm_num))
      (TimeM.uniformPermutation (List.finRange 2)) ≤ 2 := by
  have h := (expected_probes_unsuccessful_search_le halfTable 7 1 (by norm_num)
    (by decide) (by norm_num) halfTable_absent).1
  norm_num at h
  exact h

/-- Positive test for `expected_probes_unsuccessful_search_le` (empty table): in the empty
two-slot table every sampled lookup of the key `7` takes exactly one probe. -/
example : ∀ order ∈ (TimeM.uniformPermutation (List.finRange 2)).support,
    (lookupWithProbeOrder emptyTable 7 (by norm_num) order).time = 1 :=
  (expected_probes_unsuccessful_search_le emptyTable 7 0 (by norm_num) (by decide)
    (by norm_num) emptyTable_absent).2 rfl

/-- Negative boundary test for `expected_probes_unsuccessful_search_le`: for a full one-slot
table (`n = m = 1`, violating `n < m`) and an absent key, every lookup takes one probe, so the
expected probe count is `1`, while the stated bound `ofReal (1 / (1 - 1/1))` is `0`. -/
example : ¬ TimeM.expectedTime (lookupWithProbeOrder fullTable 7 (by norm_num))
      (TimeM.uniformPermutation (List.finRange 1)) ≤
    ENNReal.ofReal (1 / (1 - ((1 : ℕ) : ℝ) / ((1 : ℕ) : ℝ))) := by
  rw [TimeM.expectedTime_uniformPermutation_eq_of_time_eq _ _ 1 fun σ => by
    simp [lookupWithProbeOrder]]
  norm_num

end Cslib.Algorithms.Lean.OpenAddressing.Test
