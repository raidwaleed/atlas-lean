/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Prime.Basic
import MathlibExt.NumberTheory.NagellLjunggrenStructure.Internal.DiagonalReduction
import MathlibExt.NumberTheory.NagellLjunggrenStructure.Internal.RamifiedSplit
import MathlibExt.NumberTheory.NagellLjunggrenStructure.Internal.RungeProduct
import MathlibExt.NumberTheory.NagellLjunggrenStructure.Internal.RungeCriterion

namespace MetaMathlibExt.NagellLjunggrenStructure.Internal

-- Weight the last two geometric factors by l-1 and 1. The common factor r
-- then contributes an l-th power and the total degree is a multiple of l.
private theorem ramified_pair {r l X u v : ℕ} (hr : 2 ≤ r) (hl : l.Prime)
    (he : (r = 11 ∧ l = 5) ∨ (r = 23 ∧ l = 11)) (hX : (2 ^ 11) ^ 121 ≤ X)
    (hu : (X ^ r - 1) / (X - 1) = r * u ^ l)
    (hv : ((X ^ r) ^ r - 1) / (X ^ r - 1) = r * v ^ l) : False := by
  have hl2 := hl.two_le
  have hx : 2 ≤ X := (by decide : 2 ≤ (2 ^ 11) ^ 121).trans hX
  have hxl : 2 * l ≤ X := by
    rcases he with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> exact le_trans (by decide) hX
  let j := 6 * l
  have hj : 1 ≤ j := by unfold j; omega
  have hdeg : (r - 1) * (l - 1) + r * (r - 1) = j * l := by
    unfold j
    rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have hsize : (2 * (j + 2) ^ 4 * l ^ (2 * j)) ^ 2 < X := by
    refine lt_of_lt_of_le ?_ hX
    unfold j
    rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  obtain ⟨P, h0, hP, hprod⟩ := runge_product hx hr (by omega : 1 ≤ r)
    (by omega : 0 < l - 1) (by omega : l - 1 < l)
  have hnd : ¬l ∣ P.eval 0 := by
    rw [h0]
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  have heq : (r * u ^ l) ^ (l - 1) * (r * v ^ l) = (r * (u ^ (l - 1) * v)) ^ l := by
    rw [mul_pow r, mul_mul_mul_comm, ← pow_succ r, Nat.sub_add_cancel hl.pos,
      mul_pow r, mul_pow, pow_right_comm u]
  apply runge_criterion (Y := r * (u ^ (l - 1) * v)) P hl hj le_rfl
    (by omega : 0 < 2 * l) (by rw [sq]; exact Nat.mul_le_mul_right _ hl2)
    (by omega) hxl hnd (by simpa using hP) hsize
  rw [hu, hv, hdeg, pow_mul] at hprod
  rw [← hprod]
  exact_mod_cast heq.symm

public theorem equal_ramified {x y n l r : ℕ} (hx : 2 ≤ x) (hy : 2 ≤ y) (hn : 3 ≤ n)
    (h : (x ^ n - 1) / (x - 1) = y ^ l) (hr : r.Prime) (hrn : r ∣ n) (hd : r ∣ x - 1)
    (he : (r = 11 ∧ l = 5) ∨ (r = 23 ∧ l = 11)) : False := by
  have hdiv := ramified_dvd_factorization hx (by omega) (by omega) hr
    (hr.odd_of_ne_two (by omega)) hd h
  have hle := Nat.le_of_dvd (hr.factorization_pos_of_dvd (by omega) hrn) hdiv
  have h5 : r ^ 5 ∣ n := (pow_dvd_pow r (by omega : 5 ≤ n.factorization r)).trans
    (Nat.ordProj_dvd n r)
  obtain ⟨d, hd'⟩ := h5
  have hd0 : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; simp at hd'; omega)
  let k := r ^ 2 * d
  have hk : 0 < k := Nat.mul_pos (pow_pos hr.pos _) hd0
  have hnk : n = k * r ^ 3 := by
    unfold k
    rw [mul_right_comm, ← pow_add, hd']
  have hsplit := ramified_split hx hk hr (by omega) hd hnk h
  obtain ⟨u, hu⟩ := hsplit 1 (by decide)
  obtain ⟨v, hv⟩ := hsplit 2 (by decide)
  rw [pow_one] at hu
  rw [pow_two r, pow_mul (x ^ k)] at hv
  have hlarge : (2 ^ 11) ^ 121 ≤ (x ^ k) ^ r := by
    refine (Nat.pow_le_pow_left (Nat.pow_le_pow_left hx 11) 121).trans ?_
    rw [← pow_mul x 11, ← pow_mul x k]
    apply Nat.pow_le_pow_right (Nat.lt_of_lt_of_le (by decide) hx)
    change 11 ^ 3 ≤ k * r
    unfold k
    rw [mul_right_comm, ← pow_succ]
    exact (Nat.pow_le_pow_left (by omega : 11 ≤ r) 3).trans (Nat.le_mul_of_pos_right _ hd0)
  have hl : l.Prime := by rcases he with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> decide
  exact ramified_pair hr.two_le hl he hlarge hu hv

end MetaMathlibExt.NagellLjunggrenStructure.Internal
