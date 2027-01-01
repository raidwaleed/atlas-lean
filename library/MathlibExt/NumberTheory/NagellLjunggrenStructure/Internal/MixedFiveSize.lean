/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Tactic.Ring

namespace MetaMathlibExt.NagellLjunggrenStructure.Internal

private theorem degree_bound {p m a b : ℕ} (hp : 29 ≤ p) (ha : a < 5) (hb : b < 5)
    (he : (p - 1) * (a + p * b + p ^ 2) = m * 5) : 4 * m + 4 ≤ p ^ 3 := by
  have hu : m * 5 ≤ (p - 1) * (4 + p * 4 + p ^ 2) := by
    rw [← he]
    gcongr <;> omega
  have hv : 4 * ((p - 1) * (4 + p * 4 + p ^ 2)) + 20 ≤ 5 * p ^ 3 := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hp
    rw [show 29 + d - 1 = 28 + d by omega]
    ring_nf
    omega
  omega

-- The degree bound puts the entire expression below 5^(2p³), at most (p+1)^(p³).
public theorem five_size_sq {p m X a b : ℕ} (hp : 29 ≤ p) (ha : a < 5) (hb : b < 5)
    (he : (p - 1) * (a + p * b + p ^ 2) = m * 5) (hx : (p + 1) ^ (p ^ 3) ≤ X) :
    (2 * (m + 3) ^ 4 * 5 ^ (2 * m + 2)) ^ 2 < X := by
  have hm := degree_bound hp ha hb he
  have hsmall : 24 * p + 2 < p ^ 3 := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hp
    ring_nf
    omega
  have hpoly : m + 3 ≤ (5 ^ p) ^ 3 := by
    have h1 : p + 1 ≤ 5 ^ p := Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left (by decide) p)
    exact (show m + 3 ≤ p ^ 3 by omega).trans (Nat.pow_le_pow_left (by omega) _)
  calc
    _ ≤ (5 * ((5 ^ p) ^ 3) ^ 4 * 5 ^ (2 * m + 2)) ^ 2 := by gcongr; decide
    _ = 5 ^ ((1 + p * (3 * 4) + (2 * m + 2)) * 2) := by
      rw [← pow_mul, ← pow_mul, ← pow_succ', ← pow_add, ← pow_mul, add_comm _ 1]
    _ < 5 ^ (2 * p ^ 3) := Nat.pow_lt_pow_right (by decide) (by omega)
    _ ≤ (p + 1) ^ (p ^ 3) := by rw [pow_mul]; exact Nat.pow_le_pow_left (by norm_num; omega) _
    _ ≤ X := hx

end MetaMathlibExt.NagellLjunggrenStructure.Internal
