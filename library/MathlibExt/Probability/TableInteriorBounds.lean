/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.MantelHaenszel
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Interior margins and the cross-product contrast

`MathlibExt.interior_margins_odds_gap` bounds the pooled contrast even when the denominator
of the Mantel–Haenszel summary odds ratio vanishes.
-/

namespace MathlibExt

open Probability.Statistics.MantelHaenszel

/-- **Interior margins and the cross-product contrast.** Consider $K \ge 1$ two-by-two tables
with nonnegative real cells $A_i,B_i,C_i,D_i$ in row order and positive totals $T_i$. Let
$0 < \delta \le 1/2$ and suppose every row and column sum is at least $\delta T_i$ in table $i$.
Write $P=\sum_i A_i D_i/T_i$, $Q=\sum_i B_i C_i/T_i$, and $R=P/Q$ for $Q>0$, with $R=0$ otherwise.
For $\psi,\varepsilon>0$, if $Q=0$ or $|R-\psi|\ge\varepsilon$, then
$$
|P-\psi Q| \ge \frac{\delta^2\varepsilon}{4(1+\psi+\varepsilon)}\sum_i T_i.
$$

The hypotheses $K \ge 1$ (`_hK`) and $\delta \le 1/2$ (`_hδ'`) preserve the page's scope, but
neither is needed for the estimate: if $K=0$ all sums vanish, and otherwise adding the two row
bounds in any table gives $2\delta T_i \le T_i$ with $T_i>0$, forcing $\delta \le 1/2$. -/
public theorem interior_margins_odds_gap (K : ℕ) (A B C D : Fin K → ℝ) (δ ψ ε : ℝ)
    (_hK : 1 ≤ K) (hδ : 0 < δ) (_hδ' : δ ≤ 1 / 2) (hψ : 0 < ψ) (hε : 0 < ε) :
    let t := fun i ↦ A i + B i + C i + D i
    (∀ i, 0 ≤ A i ∧ 0 ≤ B i ∧ 0 ≤ C i ∧ 0 ≤ D i ∧ 0 < t i ∧
      δ * t i ≤ A i + B i ∧ δ * t i ≤ C i + D i ∧
      δ * t i ≤ A i + C i ∧ δ * t i ≤ B i + D i) →
    let P := ∑ i, A i * D i / t i
    let Q := ∑ i, B i * C i / t i
    let R := if 0 < Q then summaryOddsRatio A B C D else 0
    Q = 0 ∨ ε ≤ |R - ψ| → δ ^ 2 * ε / (4 * (1 + ψ + ε)) * (∑ i, t i) ≤ |P - ψ * Q| := by
  intro t tables P Q R h
  have hPQ : δ ^ 2 / 4 * (∑ i, t i) ≤ P + Q := by
    unfold P Q
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    obtain ⟨ha, hb, hc, hd, ht, hab, hcd, hac, hbd⟩ := tables i
    rw [← add_div, le_div_iff₀ ht]
    -- If either off-diagonal cell is small, both diagonal cells are large.
    have hu : 0 ≤ δ * t i / 2 := by positivity
    have bound : (δ * t i / 2) ^ 2 ≤ A i * D i + B i * C i := by
      rw [sq]
      by_cases hbc : δ * t i / 2 ≤ B i ∧ δ * t i / 2 ≤ C i
      · exact le_add_of_nonneg_of_le (mul_nonneg ha hd) (mul_le_mul hbc.1 hbc.2 hu hb)
      have had : δ * t i / 2 ≤ A i ∧ δ * t i / 2 ≤ D i := by
        rcases not_and_or.mp hbc with hB | hC
        · constructor <;> linarith only [hB, hab, hbd]
        · constructor <;> linarith only [hC, hac, hcd]
      exact le_add_of_le_of_nonneg (mul_le_mul had.1 had.2 hu ha) (mul_nonneg hb hc)
    linarith only [bound]
  have hQ : 0 ≤ Q := by
    refine Finset.sum_nonneg fun i _ ↦ ?_
    obtain ⟨_, hb, hc, _, ht, _⟩ := tables i
    exact div_nonneg (mul_nonneg hb hc) ht.le
  have gap : ε * Q ≤ |P - ψ * Q| := by
    rcases hQ.eq_or_lt with h0 | hpos
    · rw [← h0, mul_zero]
      exact abs_nonneg _
    · have hR := h.resolve_left hpos.ne'
      unfold R at hR
      rw [ite_eq_left hpos] at hR
      rw [show P - ψ * Q = (P / Q - ψ) * Q by rw [sub_mul, div_mul_cancel₀ _ hpos.ne'],
        abs_mul, abs_of_pos hpos]
      exact mul_le_mul_of_nonneg_right hR hpos.le
  have hsum : P + Q ≤ |P - ψ * Q| + (1 + ψ) * Q := by
    linarith only [le_abs_self (P - ψ * Q)]
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < 4 * (1 + ψ + ε))]
  linarith only [mul_le_mul_of_nonneg_left (hPQ.trans hsum) hε.le,
    mul_le_mul_of_nonneg_left gap (by positivity : 0 ≤ 1 + ψ)]

end MathlibExt
