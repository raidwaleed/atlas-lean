/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public section

/-!
# Ramanujan's Notebooks, Part I, Chapter 6, Entry 16

Let `a`, `r`, `x` be complex numbers with `‖r‖ < 1` and `‖x‖ ≤ 1` such that `1 - a * x ^ k ≠ 0` for
every `k ≥ 1`. If `‖x‖ = 1`, assume also that `‖a * r‖ < 1` and that `‖1 - a * x ^ k‖` has a
positive lower bound over all `k ≥ 1`. Then the infinite sum of `r ^ k / (1 - a * x ^ k)` over
`k ≥ 1` converges and splits into two related convergent series.

The proof sums one absolutely convergent double series, with terms `r ^ m * (a * x ^ m) ^ n` for
`n < m`, in two orders.
-/

namespace MathlibExt.Analysis.Ramanujan.Part1Ch6

namespace Entry16InfiniteSum

open scoped Nat Real BigOperators Interval
open Asymptotics Filter Finset Complex Topology

noncomputable section

/-- The `j`-th term `r ^ k / (1 - a * x ^ k)`, with `k = j + 1`, of the left side of Entry 16. -/
def chapter6Entry16LeftTerm (a r x : ℂ) (j : ℕ) : ℂ :=
  let k := j + 1
  r ^ k / (1 - a * x ^ k)

/-- The `j`-th term `(a * r * x ^ k) ^ k / (1 - a * x ^ k)`, with `k = j + 1`, of the first
series on the right side of Entry 16. -/
def chapter6Entry16MiddleTerm (a r x : ℂ) (j : ℕ) : ℂ :=
  let k := j + 1
  (a * r * x ^ k) ^ k / (1 - a * x ^ k)

/-- The `j`-th term `a ^ (k - 1) * r ^ k * x ^ ((k - 1) * k) / (1 - r * x ^ (k - 1))`, with
`k = j + 1`, of the second series on the right side of Entry 16. -/
def chapter6Entry16RightTerm (a r x : ℂ) (j : ℕ) : ℂ :=
  let k := j + 1
  a ^ (k - 1) * r ^ k * x ^ ((k - 1) * k) /
    (1 - r * x ^ (k - 1))

/-- **Ramanujan's infinite identity for $\sum_k r^k/(1-ax^k)$.** Let $a, r, x$ be complex
numbers with $|r| < 1$ and $|x| \le 1$ such that $1 - a x^k \ne 0$ for every integer $k \ge 1$,
and such that, if $|x| = 1$, then $|a r| < 1$ and there is a real $\delta > 0$ with
$|1 - a x^k| \ge \delta$ for every $k \ge 1$. Then $1 - r x^{k-1} \ne 0$ for every $k \ge 1$, the
three series $\sum_{k=1}^{\infty} \frac{r^k}{1 - a x^k}$,
$\sum_{k=1}^{\infty} \frac{(a r x^k)^k}{1 - a x^k}$ and
$\sum_{k=1}^{\infty} \frac{a^{k-1} r^k x^{(k-1)k}}{1 - r x^{k-1}}$ are summable, and the first
equals the sum of the other two.

Source: Bruce C. Berndt, Ramanujan's Notebooks, Part I, Chapter 6.
The infinite form of `Entry16FiniteSum.ramanujan_part1_ch6_entry16_finite_sum`.
Proves `Wanted` entry `ramanujan_part1_ch6_entry9_centralbinomialasymptotic`.
-/
theorem ramanujan_part1_ch6_entry16_infinite_sum
    (a r x : ℂ)
    (hr : ‖r‖ < 1) (hx : ‖x‖ ≤ 1)
    (hboundary : ‖x‖ = 1 → ‖a * r‖ < 1)
    (hpoles : ∀ k : ℕ, 1 ≤ k → 1 - a * x ^ k ≠ 0)
    (hboundarySeparated : ‖x‖ = 1 →
      ∃ delta : ℝ, 0 < delta ∧
        ∀ k : ℕ, 1 ≤ k → delta ≤ ‖1 - a * x ^ k‖) :
    (∀ k : ℕ, 1 ≤ k → 1 - r * x ^ (k - 1) ≠ 0) ∧
      Summable (chapter6Entry16LeftTerm a r x) ∧
      Summable (chapter6Entry16MiddleTerm a r x) ∧
      Summable (chapter6Entry16RightTerm a r x) ∧
      (∑' j : ℕ, chapter6Entry16LeftTerm a r x j) =
        (∑' j : ℕ, chapter6Entry16MiddleTerm a r x j) +
          ∑' j : ℕ, chapter6Entry16RightTerm a r x j := by
  have hxp (n : ℕ) : ‖x‖ ^ n ≤ 1 := pow_le_one₀ (norm_nonneg _) hx
  have hrx (n : ℕ) : ‖r * x ^ n‖ < 1 := by
    simpa using (mul_le_of_le_one_right (norm_nonneg r) (hxp n)).trans_lt hr
  have hrs : Summable fun n : ℕ => ‖r‖ ^ (n + 1) :=
    (summable_nat_add_iff 1).2 (summable_geometric_of_lt_one (norm_nonneg _) hr)
  -- The inverses of `1 - a * x ^ k`, `k ≥ 1`, are bounded, and `‖a * r * x ^ n‖ ^ n` is summable.
  obtain ⟨⟨C, hC⟩, hB⟩ : (∃ C, ∀ j : ℕ, ‖(1 - a * x ^ (j + 1))⁻¹‖ ≤ C) ∧
      Summable fun n : ℕ => ‖a * r * x ^ n‖ ^ n := by
    rcases hx.eq_or_lt with hx1 | hx1
    · obtain ⟨δ, hδ, h⟩ := hboundarySeparated hx1
      refine ⟨⟨δ⁻¹, fun j => ?_⟩, ?_⟩
      · rw [norm_inv]
        exact inv_anti₀ hδ (h _ j.succ_pos)
      · simp_rw [norm_mul _ (x ^ _), norm_pow, hx1, one_pow, mul_one]
        exact summable_geometric_of_lt_one (norm_nonneg _) (hboundary hx1)
    · have hx0 := tendsto_pow_atTop_nhds_zero_of_norm_lt_one hx1
      obtain ⟨C, hC⟩ := (((hx0.const_mul a).const_sub 1).inv₀ (by simp)).norm.bddAbove_range
      have h := (hx0.const_mul (a * r)).norm.eventually_le_const
        (show ‖a * r * 0‖ < 1 / 2 by simp)
      exact ⟨⟨C, fun j => hC ⟨j + 1, rfl⟩⟩, .of_norm_bounded_eventually_nat summable_geometric_two
        (h.mono fun n hn => by simpa using pow_le_pow_left₀ (norm_nonneg _) hn n)⟩
  -- The double series of `r ^ m * (a * x ^ m) ^ n` over `n < m`, with `m = n + k + 1`.
  let F : ℕ × ℕ → ℂ := fun p => r ^ (p.1 + p.2 + 1) * (a * x ^ (p.1 + p.2 + 1)) ^ p.1
  have hF : Summable F := by
    refine .of_norm_bounded (hB.mul_of_nonneg hrs (fun _ => by positivity)
      (fun _ => by positivity)) fun ⟨n, k⟩ => ?_
    calc ‖F (n, k)‖ = ‖a * r * x ^ n‖ ^ n * ‖r‖ ^ (k + 1) * ‖x‖ ^ ((k + 1) * n) := by
          simp only [F, norm_mul, norm_pow]
          ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) (hxp _)
  -- Summing over `k` first gives the right terms.
  have hR : HasSum (chapter6Entry16RightTerm a r x) (∑' p, F p) :=
    hF.hasSum.prod_fiberwise fun n => by
      refine ((hasSum_geometric_of_norm_lt_one (hrx n)).mul_left
        (a ^ n * r ^ (n + 1) * x ^ (n * (n + 1)))).congr_fun fun k => ?_
      simp only [F]
      ring
  -- Summing over each antidiagonal `n + k = j` first gives the left terms minus the middle terms.
  have hD : HasSum (fun j => chapter6Entry16LeftTerm a r x j - chapter6Entry16MiddleTerm a r x j)
      (∑' p, F p) := by
    refine ((HasAntidiagonal.sigmaAntidiagonalEquivProd.hasSum_iff.2 hF.hasSum).sigma
      fun j => (antidiagonal j).hasSum F).congr_fun fun j => ?_
    calc _ = r ^ (j + 1) / (1 - a * x ^ (j + 1)) -
          (a * r * x ^ (j + 1)) ^ (j + 1) / (1 - a * x ^ (j + 1)) := rfl
      _ = r ^ (j + 1) * ∑ n ∈ range (j + 1), (a * x ^ (j + 1)) ^ n := by
          rw [← sub_div, div_eq_iff (hpoles (j + 1) j.succ_pos)]
          linear_combination -r ^ (j + 1) * mul_neg_geom_sum (a * x ^ (j + 1)) (j + 1)
      _ = ∑ p ∈ antidiagonal j, r ^ (j + 1) * (a * x ^ (j + 1)) ^ p.1 := by
          rw [← mul_sum, Nat.sum_antidiagonal_eq_sum_range_succ fun n _ => (a * x ^ (j + 1)) ^ n]
      _ = _ := sum_congr rfl fun p hp => by rw [← mem_antidiagonal.1 hp]
  have hL : Summable (chapter6Entry16LeftTerm a r x) := by
    refine .of_norm_bounded (hrs.mul_right C) fun j => ?_
    change ‖r ^ (j + 1) / (1 - a * x ^ (j + 1))‖ ≤ _
    rw [div_eq_mul_inv, norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_left (hC j) (by positivity)
  have hM : Summable (chapter6Entry16MiddleTerm a r x) := by simpa using hL.sub hD.summable
  refine ⟨fun k _ => sub_ne_zero.2 fun h => by simpa [← h] using hrx (k - 1), hL, hM,
    hR.summable, ?_⟩
  rw [hR.tsum_eq, ← hD.tsum_eq, hL.tsum_sub hM, add_sub_cancel]

end

end Entry16InfiniteSum

end MathlibExt.Analysis.Ramanujan.Part1Ch6
