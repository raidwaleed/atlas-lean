/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SignSequenceDiscrepancyErdosProblem67
import Mathlib.NumberTheory.ArithmeticFunction.Liouville

/-!
# Tests for the Erdős discrepancy problem

The partial sums of a completely multiplicative sign function, for example of the Liouville
function, are unbounded. The value `0` cannot be allowed: the non-principal character modulo `3`
vanishes at the multiples of `3` only, and all its sums along homogeneous progressions are `-1`,
`0` or `1`.
-/

namespace MathlibExtTest.NumberTheory.SignSequenceDiscrepancyErdosProblem67

open ArithmeticFunction Finset
open MathlibExt.NumberTheory.SignSequenceDiscrepancyErdosProblem67Wanted

-- The statement, spelled out.
example : ∀ f : ℕ → ℤ, (∀ n, f n = 1 ∨ f n = -1) → ∀ C : ℝ, 0 < C →
    ∃ d m : ℕ, 1 ≤ d ∧ 1 ≤ m ∧ C < |((∑ k ∈ Icc 1 m, f (k * d) : ℤ) : ℝ)| :=
  signSequenceUnboundedDiscrepancy_holds

-- For a completely multiplicative `g`, the sum along the multiples of `d` is `g d` times the
-- partial sum.
private theorem partial_sums_unbounded {g : ℕ → ℤ} (hg : ∀ n, g n = 1 ∨ g n = -1)
    (hmul : ∀ m n, 0 < m → 0 < n → g (m * n) = g m * g n) (C : ℝ) :
    ∃ m : ℕ, C < |((∑ k ∈ Icc 1 m, g k : ℤ) : ℝ)| := by
  obtain ⟨d, m, hd, -, h⟩ :=
    signSequenceUnboundedDiscrepancy_holds g hg (max C 1) (lt_max_of_lt_right one_pos)
  have hsum : ∑ k ∈ Icc 1 m, g (k * d) = (∑ k ∈ Icc 1 m, g k) * g d := by
    rw [sum_mul]
    exact sum_congr rfl fun k hk => hmul k d (mem_Icc.mp hk).1 hd
  have hgd : |((g d : ℤ) : ℝ)| = 1 := by
    rcases hg d with h' | h' <;> simp [h']
  rw [hsum, Int.cast_mul, abs_mul, hgd, mul_one] at h
  exact ⟨m, (le_max_left C 1).trans_lt h⟩

-- The partial sums of the Liouville function are unbounded.
example (C : ℝ) : ∃ m : ℕ, C < |((∑ k ∈ Icc 1 m, liouville k : ℤ) : ℝ)| := by
  obtain ⟨m, hm⟩ := partial_sums_unbounded (g := fun n => (-1) ^ cardFactors n)
    (fun n => neg_one_pow_eq_or ℤ _)
    (fun m n hm hn => by rw [cardFactors_mul hm.ne' hn.ne', pow_add]) C
  refine ⟨m, ?_⟩
  rwa [sum_congr rfl fun k hk => liouville_apply (Nat.one_le_iff_ne_zero.mp (mem_Icc.mp hk).1)]

-- The non-principal character modulo `3`.
private def charModThree (n : ℕ) : ℤ := if n % 3 = 1 then 1 else if n % 3 = 2 then -1 else 0

private theorem sum_charModThree (d m : ℕ) :
    ∑ k ∈ Icc 1 m, charModThree (k * d) = if m % 3 = 1 then charModThree d else 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hm : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
    have hd : d % 3 = 0 ∨ d % 3 = 1 ∨ d % 3 = 2 := by omega
    rw [sum_Icc_succ_top (by omega), ih]
    unfold charModThree
    rw [Nat.mul_mod, Nat.add_mod m 1 3]
    rcases hm with hm | hm | hm <;> rcases hd with hd | hd | hd <;> simp [hm, hd]

-- Its sums along homogeneous progressions are bounded.
example (d m : ℕ) : |∑ k ∈ Icc 1 m, charModThree (k * d)| ≤ 1 := by
  rw [sum_charModThree]
  unfold charModThree
  split_ifs <;> simp

end MathlibExtTest.NumberTheory.SignSequenceDiscrepancyErdosProblem67
