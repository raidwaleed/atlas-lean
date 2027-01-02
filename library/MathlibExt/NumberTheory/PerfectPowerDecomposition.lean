/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Notation
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Find

/-!
# Unique power representations of natural numbers

Each natural number at least two has a unique expression as a positive power of a base
at least two that is not itself a perfect power. The exponent distinguishes perfect powers
from the other natural numbers in this range.
-/

namespace Nat

/-- **Unique representation with a base that is not a perfect power.** A perfect power is a
number $d^b$ with natural numbers $d,b \ge 2$. For each natural number $n \ge 2$ there is
exactly one pair of natural numbers $(a,i)$ with $a \ge 2$, $i \ge 1$, $a$ not a perfect
power and $a^i = n$. For this pair, $n$ is a perfect power exactly when $i \ge 2$.

Source: derived here using Mathlib's `Nat.exists_eq_pow_of_pow_eq_pow`. -/
public theorem existsUnique_pow_with_nonPerfectPower_base {n : ℕ} (hn : 2 ≤ n) :
    let perfectPower (c : ℕ) := ∃ d b : ℕ, 2 ≤ d ∧ 2 ≤ b ∧ d ^ b = c
    ∃ a i : ℕ, 2 ≤ a ∧ 1 ≤ i ∧ ¬ perfectPower a ∧ a ^ i = n ∧
      (∀ x j : ℕ, 2 ≤ x → 1 ≤ j → ¬ perfectPower x → x ^ j = n → x = a ∧ j = i) ∧
      (perfectPower n ↔ 2 ≤ i) := by
  classical
  intro perfectPower
  have hex : ∃ a : ℕ, 2 ≤ a ∧ ∃ i : ℕ, 1 ≤ i ∧ a ^ i = n := ⟨n, hn, 1, le_rfl, pow_one n⟩
  obtain ⟨a, ⟨ha, i, hi, hai⟩, hmin⟩ := Nat.findX hex
  have hna : ¬ perfectPower a := by
    rintro ⟨d, b, hd, hb, hdb⟩
    have hlt : d < a := by rw [← hdb]; exact lt_self_pow₀ hd hb
    exact hmin d hlt ⟨hd, b * i, Nat.mul_pos (by omega) hi, by rw [pow_mul, hdb, hai]⟩
  refine ⟨a, i, ha, hi, hna, hai, ?_, ?_⟩
  · intro x j hx hj hnx hxj
    -- A representation of a non-perfect power greater than one has exponent one.
    have eq_base {y c k : ℕ} (hy : 2 ≤ y) (hny : ¬ perfectPower y) (h : y = c ^ k) :
        y = c := by
      subst y
      rcases k with _ | _ | k
      · simp at hy
      · exact pow_one _
      · have hc : 1 < c := (Nat.one_lt_pow_iff (Nat.succ_ne_zero _)).mp hy
        exact (hny ⟨c, k + 2, hc, by omega, rfl⟩).elim
    obtain ⟨c, hxc, hac⟩ := Nat.exists_eq_pow_of_pow_eq_pow
      (Or.inl (Nat.ne_of_gt hj)) (hxj.trans hai.symm)
    have hxa := (eq_base hx hnx hxc).trans (eq_base ha hna hac).symm
    rw [hxa] at hxj
    exact ⟨hxa, Nat.pow_right_injective ha (hxj.trans hai.symm)⟩
  · refine ⟨fun h => lt_of_le_of_ne hi ?_, fun hi' => ⟨a, i, ha, hi', hai⟩⟩
    rintro rfl
    rw [pow_one] at hai
    exact hna (hai.symm ▸ h)

end Nat
