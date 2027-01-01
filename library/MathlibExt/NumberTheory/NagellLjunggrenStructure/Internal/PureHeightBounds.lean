/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Tactic.Ring

namespace MetaMathlibExt.NagellLjunggrenStructure.Internal.Pure

private theorem cubic_le {M : ℕ} (hM : 56 ≤ M) : (4 * M ^ 3) ^ 2 ≤ 2 ^ M := by
  induction M, hM using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    rw [pow_succ 2 m]
    refine le_trans ?_ (Nat.mul_le_mul_right 2 ih)
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
    ring_nf
    omega

private theorem height_room {d M : ℕ} (hd : 28 ≤ d) (hM : 2 * d ≤ M) :
    (4 * M * d ^ 2 * 2 ^ (M + d)) ^ 2 ≤ 2 ^ (4 * M) := by
  have h1 : 4 * M * d ^ 2 ≤ 4 * M ^ 3 := by
    rw [pow_succ' M 2, ← mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
  rw [mul_pow]
  calc
    _ ≤ 2 ^ M * (2 ^ (M + d)) ^ 2 :=
      Nat.mul_le_mul_right _ ((Nat.pow_le_pow_left h1 2).trans (cubic_le (by omega)))
    _ ≤ _ := by
      rw [← pow_mul, ← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)

-- Each of the d integral trace coordinates has at most H² possible values, H = l^(3M).
public theorem trace_card_bound {d M l : ℕ} (hd : 28 ≤ d) (hM : 2 * d ≤ M) (hl : 3 ≤ l) :
    2 * (d * (2 * M * (d * l ^ (3 * M) * (l ^ (M + M / 2) * 2 ^ (M + d))))) + 1 ≤
    (l ^ (3 * M)) ^ 2 := by
  have h1 : 4 * M * d ^ 2 * 2 ^ (M + d) * l ^ (M + M / 2) < l ^ (3 * M) := by
    apply (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp
    rw [mul_pow]
    calc
      _ ≤ 2 ^ (4 * M) * l ^ (3 * M) := by
        apply Nat.mul_le_mul (height_room hd hM)
        rw [← pow_mul]
        exact Nat.pow_le_pow_right (by omega) (by omega)
      _ < (l ^ (3 * M)) ^ 2 := by
        rw [pow_mul 2, pow_mul l, sq]
        apply Nat.mul_lt_mul_of_pos_right _ (Nat.pow_pos (Nat.pow_pos (by omega)))
        exact Nat.pow_lt_pow_left ((by decide : 2 ^ 4 < 3 ^ 3).trans_le
          (Nat.pow_le_pow_left hl _)) (by omega)
  apply Nat.succ_le_of_lt
  convert Nat.mul_lt_mul_of_pos_right h1 (Nat.pow_pos (by omega : 0 < l) (n := 3 * M)) using 1 <;>
    ring

-- A common majorant for the tail and the first omitted term at all embeddings.
public theorem tail_room {d M l : ℕ} (hd : 28 ≤ d) (hM : 2 * d ≤ M) (hl : 3 ≤ l) :
    4 * (2 * M * (d * l ^ (3 * M))) * 2 ^ (2 * M + d) ≤ l ^ (5 * M) := by
  have h1 : 4 * M * d ^ 2 * 2 ^ (M + d) ≤ 2 ^ (2 * M) := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    rw [← pow_mul, show 2 * M * 2 = 4 * M by ring]
    exact height_room hd hM
  have hd2 : 2 * d ≤ d ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right d (by omega)
  calc
    _ ≤ (4 * M * d ^ 2 * 2 ^ (M + d)) * 2 ^ M * l ^ (3 * M) := by
      rw [show 2 * M + d = (M + d) + M by omega, pow_add]
      convert Nat.mul_le_mul_right (4 * M * 2 ^ (M + d) * 2 ^ M * l ^ (3 * M)) hd2 using 1 <;> ring
    _ ≤ 2 ^ (2 * M) * 2 ^ M * l ^ (3 * M) := by gcongr
    _ ≤ l ^ (5 * M) := by
      rw [← pow_add, show 2 * M + M = 3 * M by omega, show 5 * M = 2 * M + 3 * M by omega,
        pow_add l, pow_mul 2, pow_mul l 2]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left
        ((by decide : 2 ^ 3 ≤ 3 ^ 2).trans (Nat.pow_le_pow_left hl _)) _)

end MetaMathlibExt.NagellLjunggrenStructure.Internal.Pure
