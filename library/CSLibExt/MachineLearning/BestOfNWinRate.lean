/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.BestOfN

/-!
# The win rate of the best-of-n policy

Let a response $Z$ be drawn from the best-of-$n$ policy of a reference distribution $\pi$ and a
reward $r$, and a response $Z'$ independently from $\pi$. The probability that $Z'$ is ranked
below $Z$ is less than $n/(n+1)$, and the probability that $Z'$ is ranked at most $Z$ is more than
$n/(n+1)$, for the ranking by reward with ties broken by the order of the responses. The same holds
for the reward alone: $r(Z') < r(Z)$ has probability less than $n/(n+1)$ and $r(Z') \le r(Z)$ more.

## Main results

* `winProb_bestOfN_lt`: the two bounds for the tie-broken ranking.
* `rewardWinProb_bestOfN_lt`: the two bounds for the reward.

## Implementation notes

The probabilities are the finite sums $\sum_{y, y'} q(y) \pi(y')$ over the pairs in the event,
with $q$ the best-of-$n$ probabilities. With $F$ and $F^-$ as in the law of the best-of-$n$ policy,
$q(y) = F(y)^n - F^-(y)^n$, and the two probabilities are $\sum_y q(y) F^-(y)$ and
$\sum_y q(y) F(y)$. They are lower and upper sums of $\int_0^1 x \, d(x^n) = n/(n+1)$: for
$0 \le b \le a$, $(a^n - b^n) b \le \frac{n}{n+1}(a^{n+1} - b^{n+1}) \le (a^n - b^n) a$, strictly
when $b < a$, by the tangent-line inequality for $x \mapsto x^{n+1}$. The upper and lower sums of
$\frac{n}{n+1} x^{n+1}$ add up to $\frac{n}{n+1}$ because the best-of-$(n+1)$ probabilities
$F(y)^{n+1} - F^-(y)^{n+1}$ sum to $1$. Some response has positive probability, which makes both
bounds strict.
-/

@[expose] public section

namespace Cslib.MachineLearning.BestOfN

open Finset

variable {Y : Type*}

/-! ### The tangent-line inequality -/

-- The tangent-line inequality for `x ↦ x ^ (n + 1)` on `[0, ∞)`, strict away from the point
-- of tangency.
private theorem pow_succ_tangent_lt {n : ℕ} (hn : 1 ≤ n) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hxy : x ≠ y) : y ^ (n + 1) + (n + 1) * y ^ n * (x - y) < x ^ (n + 1) := by
  rcases hy.eq_or_lt with rfl | hy
  · rw [zero_pow (by omega), zero_pow (by omega)]
    simpa using pow_pos (hx.lt_of_ne hxy.symm) (n + 1)
  have hs := sq_pos_of_ne_zero (sub_ne_zero.2 hxy)
  induction n, hn using Nat.le_induction with
  | base =>
    push_cast
    linear_combination hs
  | succ n _ ih =>
    -- The new gap is `x` times the old gap plus a positive multiple of the square.
    have h : 0 < (n + 1) * y ^ n * (x - y) ^ 2 := by positivity
    push_cast
    linear_combination x * ih.le + h

-- For `1 ≤ n` and `0 ≤ b < a`, the tangents at `a` and `b` give the two strict bounds.
private theorem bounds_lt {n : ℕ} (hn : 1 ≤ n) {a b : ℝ} (hb : 0 ≤ b) (hba : b < a) :
    (a ^ n - b ^ n) * b < n / (n + 1) * (a ^ (n + 1) - b ^ (n + 1)) ∧
      n / (n + 1) * (a ^ (n + 1) - b ^ (n + 1)) < (a ^ n - b ^ n) * a := by
  rw [div_mul_eq_mul_div, lt_div_iff₀ (by positivity), div_lt_iff₀ (by positivity)]
  constructor
  · linear_combination pow_succ_tangent_lt hn hb (hb.trans hba.le) hba.ne
  · linear_combination pow_succ_tangent_lt hn (hb.trans hba.le) hb hba.ne'

private theorem bounds_le {n : ℕ} (hn : 1 ≤ n) {a b : ℝ} (hb : 0 ≤ b) (hba : b ≤ a) :
    (a ^ n - b ^ n) * b ≤ n / (n + 1) * (a ^ (n + 1) - b ^ (n + 1)) ∧
      n / (n + 1) * (a ^ (n + 1) - b ^ (n + 1)) ≤ (a ^ n - b ^ n) * a := by
  rcases hba.eq_or_lt with rfl | h
  · simp
  · obtain ⟨hl, hu⟩ := bounds_lt hn hb h
    exact ⟨hl.le, hu.le⟩

/-! ### The win rate -/

variable [LinearOrder Y] [Fintype Y]

omit [LinearOrder Y] in
private theorem sum_toReal_eq_one (q : PMF Y) : ∑ y, (q y).toReal = 1 := by
  have h := q.tsum_coe
  rw [tsum_fintype] at h
  rw [← ENNReal.toReal_sum fun y _ => q.apply_ne_top y, h, ENNReal.toReal_one]

private theorem cdfBelow_le_cdf (μ : PMF Y) (r : Y → ℝ) (y : Y) : cdfBelow μ r y ≤ cdf μ r y := by
  rw [cdf_eq_cdfBelow_add]
  exact le_add_of_nonneg_right ENNReal.toReal_nonneg

-- The best-of-`(n + 1)` probabilities `F ^ (n + 1) - F⁻ ^ (n + 1)` sum to `1`.
private theorem sum_cdf_pow_succ (μ : PMF Y) (r : Y → ℝ) (n : ℕ) :
    ∑ y, (cdf μ r y ^ (n + 1) - cdfBelow μ r y ^ (n + 1)) = 1 := by
  rw [← sum_toReal_eq_one (bestOfN μ r (n + 1))]
  exact sum_congr rfl fun y _ => (toReal_bestOfN μ r y).symm

-- Some response has positive probability, so it is ranked strictly above `F⁻`.
private theorem exists_cdfBelow_lt_cdf (μ : PMF Y) (r : Y → ℝ) :
    ∃ y, cdfBelow μ r y < cdf μ r y := by
  obtain ⟨y, -, hy⟩ := exists_ne_zero_of_sum_ne_zero
    (by rw [sum_toReal_eq_one μ]; exact one_ne_zero : ∑ y, (μ y).toReal ≠ 0)
  refine ⟨y, ?_⟩
  rw [cdf_eq_cdfBelow_add]
  exact lt_add_of_pos_right _ (lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hy))

/-- **Win rate of the best-of-n policy.** Let $Y$ be a finite set with a total order $\le$, $\pi$ a
probability mass function on $Y$, $r$ a real reward on $Y$ and $n \ge 1$. Rank responses by reward,
ties broken by $\le$: write $y' \prec y$ when $r(y') < r(y)$, or $r(y') = r(y)$ and $y' < y$, and
$y' \preceq y$ when $y' \prec y$ or $y' = y$. Let $Z$ be drawn from the best-of-$n$ policy, the law
$q$ of the highest-ranked of $n$ independent draws from $\pi$, and $Z'$ independently from $\pi$,
so that $P(Z' \prec Z) = \sum_{y' \prec y} q(y) \pi(y')$ and
$P(Z' \preceq Z) = \sum_{y' \preceq y} q(y) \pi(y')$. Then

$$P(Z' \prec Z) < \frac{n}{n+1} < P(Z' \preceq Z).$$

Source: derived here. -/
theorem winProb_bestOfN_lt (μ : PMF Y) (r : Y → ℝ) {n : ℕ} [NeZero n] :
    ∑ y, ∑ y' with rank r y' < rank r y, (bestOfN μ r n y).toReal * (μ y').toReal <
        n / (n + 1) ∧
      (n : ℝ) / (n + 1) <
        ∑ y, ∑ y' with rank r y' ≤ rank r y, (bestOfN μ r n y).toReal * (μ y').toReal := by
  have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.2 (NeZero.ne n)
  have hsum : (n : ℝ) / (n + 1) =
      ∑ y, (n : ℝ) / (n + 1) * (cdf μ r y ^ (n + 1) - cdfBelow μ r y ^ (n + 1)) := by
    rw [← mul_sum, sum_cdf_pow_succ, mul_one]
  have hlt : ∀ y, ∑ y' with rank r y' < rank r y, (bestOfN μ r n y).toReal * (μ y').toReal =
      (cdf μ r y ^ n - cdfBelow μ r y ^ n) * cdfBelow μ r y := fun y => by
    rw [← mul_sum, toReal_bestOfN]
    rfl
  have hle : ∀ y, ∑ y' with rank r y' ≤ rank r y, (bestOfN μ r n y).toReal * (μ y').toReal =
      (cdf μ r y ^ n - cdfBelow μ r y ^ n) * cdf μ r y := fun y => by
    rw [← mul_sum, toReal_bestOfN]
    rfl
  obtain ⟨y₀, hy₀⟩ := exists_cdfBelow_lt_cdf μ r
  simp_rw [hlt, hle]
  rw [hsum]
  have hb y := bounds_le hn (cdfBelow_nonneg μ r y) (cdfBelow_le_cdf μ r y)
  have hb₀ := bounds_lt hn (cdfBelow_nonneg μ r y₀) hy₀
  exact ⟨sum_lt_sum (fun y _ => (hb y).1) ⟨y₀, mem_univ _, hb₀.1⟩,
    sum_lt_sum (fun y _ => (hb y).2) ⟨y₀, mem_univ _, hb₀.2⟩⟩

/-- **Reward win rate of the best-of-n policy.** Let $Y$ be a finite set with a total order $\le$,
$\pi$ a probability mass function on $Y$, $r$ a real reward on $Y$ and $n \ge 1$. Let $Z$ be drawn
from the best-of-$n$ policy, the law $q$ of the highest-ranked of $n$ independent draws from $\pi$
when responses are ranked by reward with ties broken by $\le$, and $Z'$ independently from $\pi$,
so that $P(r(Z') < r(Z)) = \sum_{r(y') < r(y)} q(y) \pi(y')$ and
$P(r(Z') \le r(Z)) = \sum_{r(y') \le r(y)} q(y) \pi(y')$. Then

$$P(r(Z') < r(Z)) < \frac{n}{n+1} < P(r(Z') \le r(Z)).$$

Source: derived here. -/
theorem rewardWinProb_bestOfN_lt (μ : PMF Y) (r : Y → ℝ) {n : ℕ} [NeZero n] :
    ∑ y, ∑ y' with r y' < r y, (bestOfN μ r n y).toReal * (μ y').toReal < n / (n + 1) ∧
      (n : ℝ) / (n + 1) < ∑ y, ∑ y' with r y' ≤ r y, (bestOfN μ r n y).toReal * (μ y').toReal := by
  obtain ⟨h1, h2⟩ := winProb_bestOfN_lt μ r (n := n)
  have hnn : ∀ y y', 0 ≤ (bestOfN μ r n y).toReal * (μ y').toReal := fun _ _ =>
    mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  refine ⟨lt_of_le_of_lt (sum_le_sum fun y _ => sum_le_sum_of_subset_of_nonneg ?_
    fun y' _ _ => hnn y y') h1, h2.trans_le (sum_le_sum fun y _ => sum_le_sum_of_subset_of_nonneg ?_
    fun y' _ _ => hnn y y')⟩
  · intro y' h
    simp only [mem_filter, mem_univ, true_and] at h ⊢
    exact Prod.Lex.toLex_lt_toLex.2 (Or.inl h)
  · intro y' h
    simp only [mem_filter, mem_univ, true_and] at h ⊢
    rcases Prod.Lex.toLex_le_toLex.1 h with h | h
    · exact h.le
    · exact h.1.le

end Cslib.MachineLearning.BestOfN
