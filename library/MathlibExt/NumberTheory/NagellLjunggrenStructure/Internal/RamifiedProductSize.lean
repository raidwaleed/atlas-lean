/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

namespace MetaMathlibExt.NagellLjunggrenStructure.Internal

-- The weights p, −p−1, 1 modulo l cancel both the common prime and the degree modulo l.
public theorem ramified_weights {p l : ℕ} (hp : p.Prime) (hl : l.Prime) (hne : l ≠ p) :
    ∃ a b m : ℕ, 0 < a ∧ a < l ∧ b < l ∧ l ∣ a + b + 1 ∧
      (p - 1) * (a + p * b + p ^ 2) = m * l ∧ m ≤ p ^ 3 := by
  have : NeZero l := ⟨hl.ne_zero⟩
  let a := (p : ZMod l).val
  let b := (-(p : ZMod l) - 1).val
  have ha : 0 < a := by
    apply Nat.pos_of_ne_zero
    unfold a
    rw [Ne, ZMod.val_eq_zero, ZMod.natCast_eq_zero_iff, Nat.prime_dvd_prime_iff_eq hl hp]
    exact hne
  have hal : a < l := ZMod.val_lt _
  have hbl : b < l := ZMod.val_lt _
  have hs : l ∣ a + b + 1 := by
    rw [← ZMod.natCast_eq_zero_iff]
    simp only [a, b, Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val]
    ring
  have hd : l ∣ a + p * b + p ^ 2 := by
    rw [← ZMod.natCast_eq_zero_iff]
    simp only [a, b, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, ZMod.natCast_zmod_val]
    ring
  obtain ⟨m, hm⟩ := dvd_mul_of_dvd_right hd (p - 1)
  rw [mul_comm l] at hm
  refine ⟨a, b, m, ha, hal, hbl, hs, hm, ?_⟩
  apply Nat.le_of_mul_le_mul_right _ hl.pos
  calc
    m * l = (p - 1) * (a + p * b + p ^ 2) := hm.symm
    _ ≤ (p - 1) * (l + p * l + p ^ 2 * l) := by
      have h2 : p ^ 2 ≤ p ^ 2 * l := by simpa using Nat.mul_le_mul_left (p ^ 2) hl.one_lt.le
      exact Nat.mul_le_mul_left _ (Nat.add_le_add
        (Nat.add_le_add hal.le (Nat.mul_le_mul_left _ hbl.le)) h2)
    _ ≤ p ^ 3 * l := by
      rw [Nat.sub_mul]
      ring_nf
      omega

public theorem ramified_base {p l n x : ℕ} (hp : 29 ≤ p) (hl : 7 ≤ l) (hx : 2 ≤ x)
    (hn : n ≠ 0) (hd : p ^ l ∣ n) : 2 ^ (p ^ (l - 3)) ≤ x ^ (n / p ^ 3) := by
  apply (Nat.pow_le_pow_left hx _).trans
  apply Nat.pow_le_pow_right (by omega)
  rw [Nat.le_div_iff_mul_le (Nat.pow_pos (by omega)), ← pow_add, Nat.sub_add_cancel (by omega)]
  exact Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd

private theorem exponent_estimate {p l : ℕ} (hp : 29 ≤ p) (hl : 7 ≤ l) :
    (1 + p * 3 * 4 + l * (2 * p ^ 3 + 2)) * 2 < p ^ (l - 3) := by
  induction l, hl using Nat.le_induction with
  | base =>
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hp
    change (1 + (29 + d) * 3 * 4 + 7 * (2 * (29 + d) ^ 3 + 2)) * 2 < (29 + d) ^ 4
    ring_nf
    omega
  | succ l hl ih =>
    rw [show l + 1 - 3 = l - 3 + 1 by omega, pow_succ]
    calc
      _ ≤ (1 + p * 3 * 4 + l * (2 * p ^ 3 + 2)) * 2 * 2 := by
        have h := Nat.mul_le_mul_right (2 * p ^ 3 + 2) (show 1 ≤ l by omega)
        ring_nf at h ⊢
        omega
      _ < p ^ (l - 3) * 2 := Nat.mul_lt_mul_of_pos_right ih (by decide)
      _ ≤ p ^ (l - 3) * p := Nat.mul_le_mul_left _ (by omega)

private theorem size_sq_of_le_pow {p l m B X : ℕ} (hp : 29 ≤ p) (hl : 7 ≤ l) (hm : m ≤ p ^ 3)
    (hB : B ≤ 2 ^ l) (hx : 2 ^ (p ^ (l - 3)) ≤ X) :
    (2 * (m + 3) ^ 4 * B ^ (2 * m + 2)) ^ 2 < X := by
  have hm' : m + 3 ≤ 2 ^ (p * 3) := by
    calc
      _ ≤ (p + 1) ^ 3 := by ring_nf; omega
      _ ≤ (2 ^ p) ^ 3 := Nat.pow_le_pow_left Nat.lt_two_pow_self _
      _ = _ := (pow_mul _ _ _).symm
  have hl' : B ^ (2 * m + 2) ≤ (2 ^ l) ^ (2 * p ^ 3 + 2) :=
    (Nat.pow_le_pow_left hB _).trans
      (Nat.pow_le_pow_right (Nat.pow_pos (by decide)) (by omega))
  calc
    _ ≤ (2 * (2 ^ (p * 3)) ^ 4 * (2 ^ l) ^ (2 * p ^ 3 + 2)) ^ 2 :=
      Nat.pow_le_pow_left (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hm' _)) hl') _
    _ = 2 ^ ((1 + p * 3 * 4 + l * (2 * p ^ 3 + 2)) * 2) := by
      rw [← pow_mul, ← pow_mul, ← pow_succ', ← pow_add, ← pow_mul, add_comm _ 1]
    _ < 2 ^ (p ^ (l - 3)) := Nat.pow_lt_pow_right (by decide) (exponent_estimate hp hl)
    _ ≤ X := hx

public theorem ramified_size_sq {p l m X : ℕ} (hp : 29 ≤ p) (hl : 7 ≤ l) (hm : m ≤ p ^ 3)
    (hx : 2 ^ (p ^ (l - 3)) ≤ X) : (2 * (m + 3) ^ 4 * l ^ (2 * m + 2)) ^ 2 < X :=
  size_sq_of_le_pow hp hl hm Nat.lt_two_pow_self.le hx

-- The same comparison at l = 7 suffices for any fixed base at most 128.
public theorem fixed_size_sq {p m B X : ℕ} (hp : 29 ≤ p) (hm : m ≤ p ^ 3) (hB : B ≤ 128)
    (hx : 2 ^ (p ^ 4) ≤ X) : (2 * (m + 3) ^ 4 * B ^ (2 * m + 2)) ^ 2 < X :=
  size_sq_of_le_pow hp (le_refl 7) hm hB hx

public theorem cube_size_sq {p m X : ℕ} (hp : 29 ≤ p) (hm : m ≤ p ^ 3)
    (hx : 2 ^ (p ^ 6) ≤ X) : (2 * (m + 3) ^ 4 * 12 ^ (2 * m + 2)) ^ 2 < X :=
  fixed_size_sq hp hm (by decide) ((Nat.pow_le_pow_right (by decide : 0 < 2)
    (Nat.pow_le_pow_right (by omega) (by decide : 4 ≤ 6))).trans hx)

end MetaMathlibExt.NagellLjunggrenStructure.Internal
