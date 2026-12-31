/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.KeyTheorems.DinurGapAmplification
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace MetaMathlibExt.Complexity.KeyTheorems.DinurGapAmplification

/-- One variable with two letters, one constraint that allows nothing and `m` that allow all. -/
private def almostFree (m : ℕ) : CSPInstance :=
  (1, 2, (0, 0, []) :: List.replicate m (0, 0, [(0, 0), (0, 1), (1, 0), (1, 1)]))

private theorem val_almostFree (m : ℕ) (a : Fin (almostFree m).1 → Fin (almostFree m).2.1) :
    cspVal (almostFree m) a = m / (m + 1) := by
  classical
  have h0 : ¬cspConstraintSat (almostFree m) a (0, 0, []) := by
    rintro ⟨_, _, h⟩; simp at h
  have h1 : cspConstraintSat (almostFree m) a (0, 0, [(0, 0), (0, 1), (1, 0), (1, 1)]) := by
    refine ⟨Nat.zero_lt_one, Nat.zero_lt_one, ?_⟩
    have h : (a ⟨0, Nat.zero_lt_one⟩).val < 2 := (a ⟨0, Nat.zero_lt_one⟩).isLt
    generalize (a ⟨0, Nat.zero_lt_one⟩).val = x at h
    interval_cases x <;> simp
  have hf : (almostFree m).2.2.filter (fun c => decide (cspConstraintSat (almostFree m) a c)) =
      List.replicate m (0, 0, [(0, 0), (0, 1), (1, 0), (1, 1)]) := by
    change List.filter _ ((0, 0, []) :: List.replicate m _) = _
    rw [List.filter_cons_of_neg (by simpa using h0)]
    exact List.filter_eq_self.mpr fun c hc => by
      rw [List.eq_of_mem_replicate hc]; exact decide_eq_true h1
  rw [cspVal, ite_eq_right (by simp [almostFree]), hf]
  simp [almostFree]

/-- The identity is no gap amplification: a violated share of `1 / (m + 1)` does not grow. -/
example (S0 : ℕ) (c α : ℚ) (d D e V : ℕ) : ¬gapAmplification S0 c α d D e V id := by
  rintro ⟨hS, hc, hα, -, -, -, -, h⟩
  obtain ⟨m, hm⟩ := exists_nat_gt (c / α)
  rw [div_lt_iff₀ hα] at hm
  have hp : (0 : ℚ) < m + 1 := by positivity
  let a : Fin (almostFree m).1 → Fin (almostFree m).2.1 := fun _ => ⟨0, by simp [almostFree]⟩
  have hv := (h (almostFree m) (by simpa [almostFree] using hS)).2.2.2.2.2.2 (1 / (m + 1))
    (by positivity) (by rw [div_le_one hp]; linarith [(Nat.cast_nonneg m : (0 : ℚ) ≤ m)])
    (fun b => by rw [val_almostFree]; field_simp; linarith) a
  change cspVal (almostFree m) a ≤ _ at hv
  rw [val_almostFree, min_eq_right (by rw [mul_one_div, div_le_iff₀ hp]; nlinarith),
    div_le_iff₀ hp] at hv
  field_simp at hv
  linarith

end MetaMathlibExt.Complexity.KeyTheorems.DinurGapAmplification
