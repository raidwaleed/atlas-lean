/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Combinatorics.BinaryLCSVarianceComplete

/-!
# Tests for `BinaryLCSVarianceComplete`

Positive nonzero evaluations of `linearVarianceUpperBound_wanted` at $n = 1$ and $n = 2$,
together with an exact computation showing $\mathrm{Var}(L_1) = 1/4 > 0$ (hence the bound
$\mathrm{Var}(L_n) \le n / 2$ cannot be tightened to $n / 5$).
-/

namespace CSLibExtTest.Combinatorics.BinaryLCSVarianceComplete

open MathlibExt.Combinatorics.BinaryChvatalSankoffWanted
open scoped BigOperators

/-- Positive test at $n = 1$: `linearVarianceUpperBound_wanted` yields
$\mathrm{Var}(L_1) \le 1/2$. -/
example :
    (∑ pair ∈ uniformBinaryStringPairs 1,
        ((lcsLength pair.1 pair.2 : ℝ) - expectedLCSLength 1) ^ 2) /
      (Fintype.card (BinaryStringPair 1) : ℝ) ≤ (1 : ℝ) / 2 := by
  simpa using linearVarianceUpperBound_wanted 1 le_rfl

/-- Positive test at $n = 2$: `linearVarianceUpperBound_wanted` yields $\mathrm{Var}(L_2) \le 1$. -/
example :
    (∑ pair ∈ uniformBinaryStringPairs 2,
        ((lcsLength pair.1 pair.2 : ℝ) - expectedLCSLength 2) ^ 2) /
      (Fintype.card (BinaryStringPair 2) : ℝ) ≤ (2 : ℝ) / 2 := by
  simpa using linearVarianceUpperBound_wanted 2 (by decide)

/-- Exact length-$1$ LCS value: $1$ if the two bits match, $0$ otherwise. -/
private lemma lcsLength_one (x y : BinaryString 1) :
    lcsLength x y = if x 0 = y 0 then 1 else 0 := by
  have hle := lcsLength_le x y
  by_cases hxy : x 0 = y 0
  · simp only [hxy, ite_true]
    have hge : 1 ≤ lcsLength x y := by
      have hsub : [x 0].Sublist (List.ofFn x) ∧ [x 0].Sublist (List.ofFn y) := by
        simp [List.ofFn_succ, hxy]
      exact (lcsLength_isGreatest x y).2 ⟨[x 0], hsub, rfl⟩
    omega
  · simp only [hxy, ite_false]
    obtain ⟨z, ⟨hzx, hzy⟩, hlen, _⟩ := exists_longestCommonSubsequence x y
    cases z with
    | nil => simpa using hlen.symm
    | cons b bs =>
      have hbx : b ∈ List.ofFn x := hzx.subset (by simp)
      have hby : b ∈ List.ofFn y := hzy.subset (by simp)
      simp only [List.ofFn_succ, List.ofFn_zero, List.mem_singleton] at hbx hby
      exact absurd (hbx.symm.trans hby) hxy

/-- Exact computation at $n = 1$: $\mathbb{E}[L_1] = 1/2$ and $\mathrm{Var}(L_1) = 1/4 > 0$,
giving a negative boundary test showing the constant $1/2$ in `linearVarianceUpperBound_wanted`
cannot be replaced by $1/5$. -/
example :
    expectedLCSLength 1 = 1 / 2 ∧
    (∑ pair ∈ uniformBinaryStringPairs 1,
        ((lcsLength pair.1 pair.2 : ℝ) - expectedLCSLength 1) ^ 2) /
      (Fintype.card (BinaryStringPair 1) : ℝ) = 1 / 4 ∧
    ¬ ((∑ pair ∈ uniformBinaryStringPairs 1,
          ((lcsLength pair.1 pair.2 : ℝ) - expectedLCSLength 1) ^ 2) /
        (Fintype.card (BinaryStringPair 1) : ℝ) ≤ (1 : ℝ) / 5) := by
  have hsum1 : ∑ pair : BinaryStringPair 1, (lcsLength pair.1 pair.2 : ℝ) = 2 := by
    have heq : ∀ pair : BinaryStringPair 1,
        (lcsLength pair.1 pair.2 : ℝ) = if pair.1 0 = pair.2 0 then 1 else 0 := fun pair => by
      rw [lcsLength_one]; split_ifs <;> simp
    simp_rw [heq]
    rw [Fintype.sum_prod_type]
    have hfin1 : ∀ f : BinaryString 1 → ℝ,
        ∑ x : BinaryString 1, f x = f (fun _ => false) + f (fun _ => true) := by
      intro f
      let e : Bool ≃ BinaryString 1 :=
        ⟨fun b _ => b, fun x => x 0, fun _ => rfl, fun x => by ext i; fin_cases i; rfl⟩
      rw [← Equiv.sum_comp e f, Fintype.sum_bool, add_comm]
      rfl
    simp_rw [hfin1]
    norm_num
  have hcard1 : (Fintype.card (BinaryStringPair 1) : ℝ) = 4 := by
    simp [BinaryStringPair, BinaryString]
  have hmean : expectedLCSLength 1 = 1 / 2 := by
    unfold expectedLCSLength uniformBinaryStringPairs
    rw [hsum1, hcard1]
    norm_num
  have hvar :
      (∑ pair ∈ uniformBinaryStringPairs 1,
          ((lcsLength pair.1 pair.2 : ℝ) - expectedLCSLength 1) ^ 2) /
        (Fintype.card (BinaryStringPair 1) : ℝ) = 1 / 4 := by
    rw [hmean, hcard1]
    unfold uniformBinaryStringPairs
    have hsq : ∀ pair : BinaryStringPair 1,
        ((lcsLength pair.1 pair.2 : ℝ) - 1 / 2) ^ 2 = 1 / 4 := by
      intro pair
      rw [lcsLength_one]
      split_ifs <;> norm_num
    simp_rw [hsq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard1]
    norm_num
  refine ⟨hmean, hvar, ?_⟩
  rw [hvar]
  norm_num

end CSLibExtTest.Combinatorics.BinaryLCSVarianceComplete
