/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open Finset

namespace MetaMathlibExt.NagellLjunggrenStructure.Internal.Small

variable {h : ℕ}

private def spike (k n : ℕ) (j : Fin h) : ℕ := if j.val = k then n else 0

private theorem spike_sum {k : ℕ} (hk : k < h) (n : ℕ) : ∑ j : Fin h, spike k n j = n := by
  rw [sum_eq_single (⟨k, hk⟩ : Fin h)]
  · simp [spike]
  · intro j _ hj
    exact ite_eq_right (fun h ↦ hj (Fin.ext h))
  · simp

private theorem spike_weight {k : ℕ} (hk : k < h) (n : ℕ) :
    ∑ j : Fin h, spike k n j * (j.val + 1) = n * (k + 1) := by
  rw [sum_eq_single (⟨k, hk⟩ : Fin h)]
  · simp [spike]
  · intro j _ hj
    rw [spike, ite_eq_right (fun h ↦ hj (Fin.ext h)), zero_mul]
  · simp

-- Row i contains i copies of 1. To complete its weight to h+2, use h+2−i if i≥2,
-- and the two indices 2 and h−i otherwise. Among indices above 1 only 2 can repeat.
public theorem diagonal_rows (hh : 3 ≤ h) :
    ∃ (a : Fin (h + 1) → Fin h → ℕ) (b : Fin h → ℕ),
      (∀ i j, a i j ≤ b j) ∧ (∀ i (j : Fin h), j.val = 0 → a i j = i.val) ∧
      (∑ j, b j) ≤ 2 * h ∧ (∀ i, ∑ j, a i j ≤ 2 * h + 1) ∧
      ∀ i, (∑ j, a i j * (j.val + 1)) ≡ (∑ j, a 0 j * (j.val + 1)) [MOD 2 * h + 1] := by
  let k (i : Fin (h + 1)) := if i.val < 2 then h - 1 - i.val else h + 1 - i.val
  let a (i : Fin (h + 1)) (j : Fin h) := spike 0 i.val j +
    spike 1 (if i.val < 2 then 1 else 0) j + spike (k i) 1 j
  let b (j : Fin h) := spike 0 (h - 1) j + spike 1 1 j + 1
  have hk (i : Fin (h + 1)) : 0 < k i ∧ k i < h := by unfold k; split <;> omega
  have ha (i j) : a i j ≤ b j := by
    have := hk i
    unfold a b spike
    split_ifs <;> omega
  have hb : (∑ j, b j) = 2 * h := by
    unfold b
    rw [sum_add_distrib, sum_add_distrib, spike_sum (by omega), spike_sum (by omega)]
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id, mul_one]
    omega
  have hw (i) : (∑ j, a i j * (j.val + 1)) = h + 2 := by
    simp only [a, add_mul, sum_add_distrib, spike_weight (by omega : 0 < h),
      spike_weight (by omega : 1 < h), spike_weight (hk i).2]
    unfold k
    split_ifs <;> omega
  refine ⟨a, b, ha, ?_, hb.le, ?_, ?_⟩
  · intro i j hj
    have hne := (hk i).1.ne
    simp [a, spike, hj, hne]
  · intro i
    exact (sum_le_sum fun j _ ↦ ha i j).trans (by omega)
  · intro i
    rw [hw, hw]

end MetaMathlibExt.NagellLjunggrenStructure.Internal.Small
