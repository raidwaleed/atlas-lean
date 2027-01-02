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

variable {p d s t l J M W X : ℕ}

-- The saving from the selected embeddings absorbs the height of the linear combination.
private theorem norm_exponent_room (hd : 28 ≤ d) (hs : 4 ≤ s) (hl : 3 ≤ l)
    (hMs : 8 * s * M ≤ 3 * p ^ 2)
    (hgap : 60 * d * (l * J + l / 2 * d) + l * d ^ 2 ≤ 60 * l * t * M) :
    ∃ g : ℕ, 0 < g ∧ d * (l * J + l / 2 * d) + g = M * t * l ∧
      5 * M * d * l ≤ 3 * p ^ 2 * g := by
  rw [mul_assoc 60 d, show 60 * l * t * M = 60 * (M * t * l) by ring] at hgap
  have hpos : 0 < l * d ^ 2 := Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
  obtain ⟨g, hg⟩ := Nat.exists_eq_add_of_le
    (show d * (l * J + l / 2 * d) ≤ M * t * l by omega)
  have hg' : l * d ^ 2 ≤ 60 * g := by omega
  refine ⟨g, by omega, hg.symm, ?_⟩
  have hsd : 300 ≤ 8 * s * d :=
    (by decide : 300 ≤ 8 * 4 * 28).trans (Nat.mul_le_mul (Nat.mul_le_mul_left 8 hs) hd)
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 60)
  calc
    _ = 300 * (M * d * l) := by ring
    _ ≤ 8 * s * d * (M * d * l) := Nat.mul_le_mul_right _ hsd
    _ = 8 * s * M * (l * d ^ 2) := by ring
    _ ≤ 3 * p ^ 2 * (60 * g) := Nat.mul_le_mul hMs hg'
    _ = _ := by ring

public theorem first_norm_bound (hd : 28 ≤ d) (hs : 4 ≤ s) (hl : 3 ≤ l)
    (hx : l ^ (3 * p ^ 2) < X) (hw : W ^ l ≤ X ^ d)
    (hMs : 8 * s * M ≤ 3 * p ^ 2)
    (hgap : 60 * d * (l * J + l / 2 * d) + l * d ^ 2 ≤ 60 * l * t * M) :
    (W ^ (l / 2) * X ^ J * l ^ (5 * M)) ^ d < X ^ (M * t) := by
  obtain ⟨g, hg, he, hle⟩ := norm_exponent_room hd hs hl hMs hgap
  have hx0 : 0 < X := Nat.zero_le _ |>.trans_lt hx
  have hlower : l ^ (5 * M * d * l) < X ^ g := by
    refine lt_of_le_of_lt ?_ (Nat.pow_lt_pow_left hx hg.ne')
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by omega) hle
  apply (Nat.pow_lt_pow_iff_left (by omega : l ≠ 0)).mp
  calc
    _ = (W ^ l) ^ (l / 2 * d) * X ^ (J * d * l) * l ^ (5 * M * d * l) := by ring
    _ ≤ (X ^ d) ^ (l / 2 * d) * X ^ (J * d * l) * l ^ (5 * M * d * l) := by gcongr
    _ = X ^ (d * (l * J + l / 2 * d)) * l ^ (5 * M * d * l) := by ring
    _ < X ^ (d * (l * J + l / 2 * d)) * X ^ g :=
      Nat.mul_lt_mul_of_pos_left hlower (Nat.pow_pos hx0)
    _ = _ := by rw [← pow_add, he, pow_mul]

-- At the first surviving coefficient the denominator costs at most another 3M powers.
public theorem second_norm_bound (hd : d ≤ 2 * s ^ 2) (hs : 4 ≤ s) (hl : 3 ≤ l)
    (hx : l ^ (3 * p ^ 2) < X) (ht : 2 * s ≤ t) (hMs : 8 * s * M ≤ 3 * p ^ 2)
    {n : ℕ} (hn : n < 2 * M) :
    (l ^ (n + n / 2) * l ^ (5 * M)) ^ d < X ^ (1 * t) := by
  have htop : 8 * M * d ≤ 3 * p ^ 2 * t := by
    calc
      _ ≤ 8 * M * (2 * s ^ 2) := Nat.mul_le_mul_left _ hd
      _ = 8 * s * M * (2 * s) := by ring
      _ ≤ _ := Nat.mul_le_mul hMs ht
  rw [← pow_add, ← pow_mul, one_mul]
  refine lt_of_le_of_lt ?_ (Nat.pow_lt_pow_left hx (by omega : t ≠ 0))
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (by omega) ((Nat.mul_le_mul_right d (by omega)).trans htop)

end MetaMathlibExt.NagellLjunggrenStructure.Internal.Pure
