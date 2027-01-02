/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Prime.Basic
import MathlibExt.NumberTheory.NagellLjunggrenStructure.Internal.DiagonalReduction
import MathlibExt.NumberTheory.NagellLjunggrenStructure.Internal.EqualRamified
import MathlibExt.NumberTheory.NagellLjunggrenStructure.Internal.EvenProduct
import MathlibExt.NumberTheory.NagellLjunggrenStructure.Internal.EvenRunge
import MathlibExt.NumberTheory.NagellLjunggrenStructure.Internal.SmallPowersCheck

namespace MetaMathlibExt.NagellLjunggrenStructure.Internal

-- The geometric sum alone suffices for the product comparison when r = 2l + 1.
private theorem equal_unramified {X W r l : ℕ} (hx : 2 ≤ X)
    (hp : (r = 11 ∧ l = 5) ∨ (r = 23 ∧ l = 11))
    (he : (X ^ r - 1) / (X - 1) = W ^ l) : False := by
  have hlarge := small_equal_check hx hp he
  have hl : l.Prime := by rcases hp with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> decide
  have ht : 2 * l ^ scaleExp l 2 < X - 1 := by
    have h2 : ¬l ∣ Nat.factorial 2 := by rcases hp with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> decide
    have hmul := multiplicity_eq_zero_of_not_dvd h2
    rw [scaleExp, hmul, add_zero, sq]
    rcases hp with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> omega
  have hd : r = l * 2 + 1 := by omega
  obtain ⟨M, hM, hm, hfar⟩ := even_runge_gap hl (by decide : 0 < 2) hd ht
  have hclose := product_close (v := 1) (k := 0) hx hM (by omega : 0 + 1 ≤ l)
    (by omega : 2 < r) (by omega) he (by simp) (by simpa using hm)
  exact (hfar _).not_ge hclose

public theorem equal_case {x y n l : ℕ} (hx : 2 ≤ x) (hy : 2 ≤ y) (hn : 3 ≤ n)
    (h : (x ^ n - 1) / (x - 1) = y ^ l)
    (hp : (n.minFac = 11 ∧ l = 5) ∨ (n.minFac = 23 ∧ l = 11)) : False := by
  let r := n.minFac
  have hr : r.Prime := Nat.minFac_prime (by omega)
  have hrd : r ∣ n := Nat.minFac_dvd _
  by_cases hd : r ∣ x - 1
  · exact equal_ramified hx hy hn h hr hrd hd hp
  obtain ⟨k, hk⟩ := hrd
  rw [mul_comm] at hk
  by_cases h1 : k = 1
  · rw [h1, one_mul] at hk
    exact equal_unramified hx hp (hk ▸ h)
  have hk0 : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; simp at hk; omega)
  have hmk : r ≤ k.minFac := Nat.minFac_le_of_dvd (Nat.minFac_prime h1).two_le
    ((Nat.minFac_dvd k).trans (by rw [hk]; exact dvd_mul_right _ _))
  rw [hk] at h
  obtain ⟨W, -, he⟩ := pure_last_factor hx hr (by omega) hmk hd h
  exact equal_unramified (hx.trans (Nat.le_self_pow hk0.ne' x)) hp he

end MetaMathlibExt.NagellLjunggrenStructure.Internal
