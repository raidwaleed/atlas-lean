/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.Order.Ring.Pow

namespace MetaMathlibExt.NagellLjunggrenStructure.Internal

-- When the leading term is T^l and T ≤ Y, the sum lies between T^l and (T + 1)^l.
private lemma geom_power_gap {Y T r l W : ℕ} (hy : 2 ≤ Y) (hr : 2 ≤ r) (hl : 2 ≤ l)
    (ht : T ≤ Y) (he : Y ^ (r - 1) = T ^ l) : (Y ^ r - 1) / (Y - 1) ≠ W ^ l := by
  have hd : 0 < Y - 1 := by omega
  have hlead : Y ≤ T ^ l := by
    rw [← he]
    exact Nat.le_self_pow (by omega) _
  have hnum : Y ^ r = T ^ l * (Y - 1) + T ^ l := by
    rw [← he, ← Nat.mul_succ, show (Y - 1).succ = Y by omega, ← pow_succ,
      Nat.sub_add_cancel (by omega)]
  have lower : T ^ l < (Y ^ r - 1) / (Y - 1) := by
    rw [Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le hd, Nat.add_mul, Nat.one_mul, hnum]
    omega
  have hstep : T ≤ l * (Y - 1) := by
    exact ht.trans (le_trans (show Y ≤ 2 * (Y - 1) by omega) (Nat.mul_le_mul_right _ hl))
  have htail : T ^ l ≤ l * T ^ (l - 1) * (Y - 1) := by
    calc
      T ^ l = T ^ (l - 1) * T := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
      _ ≤ T ^ (l - 1) * (l * (Y - 1)) := Nat.mul_le_mul_left _ hstep
      _ = _ := by rw [← Nat.mul_assoc, Nat.mul_comm _ l]
  have upper : (Y ^ r - 1) / (Y - 1) < (T + 1) ^ l := by
    have hbin := pow_add_mul_le_add_pow (a := T) (b := 1) (Nat.zero_le _) (Nat.zero_le _) l
    simp only [Nat.cast_id, Nat.mul_one] at hbin
    rw [Nat.div_lt_iff_lt_mul hd, hnum]
    refine lt_of_lt_of_le ?_ (Nat.mul_le_mul_right _ hbin)
    rw [Nat.add_mul]
    omega
  intro eq
  rw [eq] at lower upper
  rcases le_or_gt W T with h | h
  · exact lower.not_ge (Nat.pow_le_pow_left h l)
  · exact upper.not_ge (Nat.pow_le_pow_left h l)

public theorem power_gap {X r l W : ℕ} (hx : 2 ≤ X) (hr : 2 ≤ r) (hl : r ≤ l) :
    ((X ^ l) ^ r - 1) / (X ^ l - 1) ≠ W ^ l := by
  refine geom_power_gap (T := X ^ (r - 1)) (hx.trans (Nat.le_self_pow (by omega) _)) hr
    (hr.trans hl) (Nat.pow_le_pow_right (by omega) (by omega)) ?_
  rw [← pow_mul, ← pow_mul, Nat.mul_comm]

public theorem power_gap_of_dvd {X r l W : ℕ} (hx : 2 ≤ X) (hr : 2 ≤ r) (hl : 2 ≤ l)
    (hd : l ∣ r - 1) (hb : r ≤ l + 1) : (X ^ r - 1) / (X - 1) ≠ W ^ l := by
  have := Nat.le_of_dvd (by omega) hd
  exact geom_power_gap hx hr hl le_rfl (by rw [show r - 1 = l by omega])

end MetaMathlibExt.NagellLjunggrenStructure.Internal
