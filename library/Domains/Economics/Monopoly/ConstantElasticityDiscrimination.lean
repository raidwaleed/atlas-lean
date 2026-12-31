/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Discrimination raises total output with constant-elasticity demands

A monopolist with marginal cost $c > 0$ sells in a weak market $w$ and a strong market $s$ with
constant-elasticity demands $q_i(p) = A_i p^{-\eta_i}$ at prices $p > 0$, where $A_i > 0$ and
$\eta_w > \eta_s > 1$. Each market's price $p_i^* = c\eta_i/(\eta_i - 1)$ is the unique maximizer
of its profit $(p - c)\,q_i(p)$ over $p > 0$, a uniform price $\bar p > 0$ satisfying the
first-order condition for a single price lies strictly between $p_w^*$ and $p_s^*$, and total
output is strictly higher under discrimination than at $\bar p$.

## Main results

* `discrimination_raises_output_of_constant_elasticity`: the unique profit maximizers $p_i^*$, the
  order $p_w^* < \bar p < p_s^*$, and $q_w(p_w^*) + q_s(p_s^*) > q_w(\bar p) + q_s(\bar p)$.

## Implementation notes

The demands are prescribed only at positive prices.

## References

* [I. Aguirre, S. Cowan and J. Vickers, *Monopoly price discrimination and demand curvature*
  (§IV, Proposition 6(i), and Appendix, part D(i)) (not read; unverified)][aguirre2010monopoly]
-/

@[expose] public section

namespace Domains.Economics.Monopoly.ConstantElasticityDiscrimination

/-- Tangent-line bound from Bernoulli's inequality: for `a, b > 0` with `a ≠ b` and `η > 1`,
`b ^ (-η) * (1 + η * (b / a - 1)) < a ^ (-η)`. -/
private lemma rpow_neg_tangent_lt {a b η : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b)
    (hη : 1 < η) : b ^ (-η) * (1 + η * (b / a - 1)) < a ^ (-η) := by
  have hs : -1 ≤ b / a - 1 := by
    have := div_pos hb ha
    linarith
  have hs' : b / a - 1 ≠ 0 := by
    intro h
    have h1 : b / a = 1 := by linarith
    exact hab ((div_eq_one_iff_eq ha.ne').mp h1).symm
  have key := one_add_mul_self_lt_rpow_one_add hs hs' hη
  rw [show 1 + (b / a - 1) = b / a by ring] at key
  have hbη : 0 < b ^ η := Real.rpow_pos_of_pos hb η
  have heq : a ^ (-η) = b ^ (-η) * (b / a) ^ η := by
    rw [Real.div_rpow hb.le ha.le, Real.rpow_neg ha.le, Real.rpow_neg hb.le, div_eq_mul_inv,
      inv_mul_cancel_left₀ hbη.ne']
  rw [heq]
  exact mul_lt_mul_of_pos_left key (Real.rpow_pos_of_pos hb _)

/-- The derivative of a demand equal to `A * x ^ (-η)` at positive prices. -/
private lemma deriv_eq_of_eq_rpow {A η p : ℝ} {q : ℝ → ℝ}
    (hq : ∀ x, 0 < x → q x = A * x ^ (-η)) (hp : 0 < p) :
    deriv q p = A * (-η * p ^ (-η - 1)) := by
  have hev : q =ᶠ[nhds p] fun x => A * x ^ (-η) :=
    Filter.mem_of_superset (isOpen_Ioi.mem_nhds hp) fun x hx => hq x hx
  rw [hev.deriv_eq]
  exact ((Real.hasDerivAt_rpow_const (Or.inl hp.ne')).const_mul A).deriv

/-- A market's term in the first-order condition for a single price. -/
private lemma foc_term_eq {A η c p : ℝ} {q : ℝ → ℝ}
    (hq : ∀ x, 0 < x → q x = A * x ^ (-η)) (hp : 0 < p) :
    q p + (p - c) * deriv q p = A * p ^ (-η) / p * (η * c - (η - 1) * p) := by
  have hp0 : p ≠ 0 := hp.ne'
  rw [deriv_eq_of_eq_rpow hq hp, hq p hp, Real.rpow_sub_one hp0]
  field_simp
  ring

/-- With demand `A * x ^ (-η)` at positive prices, `A > 0`, `η > 1` and `c > 0`, the price
`c * η / (η - 1)` is the unique maximizer of `(p - c) * q p` over `p > 0`. -/
private lemma profit_lt_of_ne {A η c p : ℝ} {q : ℝ → ℝ} (hc : 0 < c) (hA : 0 < A) (hη : 1 < η)
    (hq : ∀ x, 0 < x → q x = A * x ^ (-η)) (hp : 0 < p) (hne : p ≠ c * η / (η - 1)) :
    (p - c) * q p < (c * η / (η - 1) - c) * q (c * η / (η - 1)) := by
  obtain ⟨ps, hps⟩ : ∃ x, x = c * η / (η - 1) := ⟨_, rfl⟩
  rw [← hps] at hne ⊢
  have hη1 : 0 < η - 1 := by linarith
  have hη1' : η - 1 ≠ 0 := hη1.ne'
  have hη0 : η ≠ 0 := (show (0 : ℝ) < η by linarith).ne'
  have hc0 : c ≠ 0 := hc.ne'
  have hps_pos : 0 < ps := by
    rw [hps]
    exact div_pos (mul_pos hc (by linarith)) hη1
  have hpsc : ps - c = c / (η - 1) := by
    rw [hps]
    field_simp
    ring
  have hpsc_pos : 0 < ps - c := by
    rw [hpsc]
    exact div_pos hc hη1
  have hsplit : p - c = (ps - c) * (1 + η * (p / ps - 1)) := by
    rw [hpsc, hps]
    field_simp
    ring
  have ht := rpow_neg_tangent_lt hps_pos hp (Ne.symm hne) hη
  rw [hq p hp, hq ps hps_pos, hsplit]
  calc (ps - c) * (1 + η * (p / ps - 1)) * (A * p ^ (-η))
      = A * (ps - c) * (p ^ (-η) * (1 + η * (p / ps - 1))) := by ring
    _ < A * (ps - c) * ps ^ (-η) := mul_lt_mul_of_pos_left ht (mul_pos hA hpsc_pos)
    _ = (ps - c) * (A * ps ^ (-η)) := by ring

/-- **Discrimination raises total output with constant-elasticity demands.** Let a monopolist
with marginal cost $c > 0$ sell in two markets $w$ and $s$ with constant-elasticity demands
$q_i(p) = A_i p^{-\eta_i}$ for $p > 0$, where $A_i > 0$ and $\eta_w > \eta_s > 1$. Let
$p_i^* = c\eta_i/(\eta_i - 1)$, and let $\bar p > 0$ satisfy the first-order condition for a single
price,

$$\sum_{i \in \{w, s\}} \bigl[q_i(\bar p) + (\bar p - c)\,q_i'(\bar p)\bigr] = 0 .$$

Then:

* each $p_i^*$ is the unique price maximizing $(p - c)\,q_i(p)$ over $p > 0$: every other $p > 0$
  gives $(p - c)\,q_i(p) < (p_i^* - c)\,q_i(p_i^*)$;
* $p_w^* < \bar p < p_s^*$;
* total output is strictly higher with discrimination:
  $q_w(p_w^*) + q_s(p_s^*) > q_w(\bar p) + q_s(\bar p)$.

Here $q_i'(\bar p)$ is the derivative of $q_i$ at $\bar p$, which the values of $q_i$ at positive
prices determine.

Source: [I. Aguirre, S. Cowan and J. Vickers, *Monopoly price discrimination and demand
curvature* (§IV, Proposition 6(i)) (not read; unverified)][aguirre2010monopoly], for the output
comparison. The unique maximizers, the price order and this proof are derived here. -/
theorem discrimination_raises_output_of_constant_elasticity
    {c A_w A_s η_w η_s pbar : ℝ} {q_w q_s : ℝ → ℝ}
    (hc : 0 < c) (hA_w : 0 < A_w) (hA_s : 0 < A_s) (hη_s : 1 < η_s) (hη : η_s < η_w)
    (hq_w : ∀ p, 0 < p → q_w p = A_w * p ^ (-η_w))
    (hq_s : ∀ p, 0 < p → q_s p = A_s * p ^ (-η_s))
    (hpbar : 0 < pbar)
    (hfoc : (q_w pbar + (pbar - c) * deriv q_w pbar) +
      (q_s pbar + (pbar - c) * deriv q_s pbar) = 0) :
    (∀ p, 0 < p → p ≠ c * η_w / (η_w - 1) →
      (p - c) * q_w p < (c * η_w / (η_w - 1) - c) * q_w (c * η_w / (η_w - 1))) ∧
    (∀ p, 0 < p → p ≠ c * η_s / (η_s - 1) →
      (p - c) * q_s p < (c * η_s / (η_s - 1) - c) * q_s (c * η_s / (η_s - 1))) ∧
    c * η_w / (η_w - 1) < pbar ∧ pbar < c * η_s / (η_s - 1) ∧
    q_w pbar + q_s pbar < q_w (c * η_w / (η_w - 1)) + q_s (c * η_s / (η_s - 1)) := by
  have hη_w : 1 < η_w := hη_s.trans hη
  refine ⟨fun p hp hne => profit_lt_of_ne hc hA_w hη_w hq_w hp hne,
    fun p hp hne => profit_lt_of_ne hc hA_s hη_s hq_s hp hne, ?_⟩
  have hw1 : 0 < η_w - 1 := by linarith
  have hs1 : 0 < η_s - 1 := by linarith
  have hc0 : c ≠ 0 := hc.ne'
  have hpbar0 : pbar ≠ 0 := hpbar.ne'
  have hw1' : η_w - 1 ≠ 0 := hw1.ne'
  have hs1' : η_s - 1 ≠ 0 := hs1.ne'
  have hw0 : η_w ≠ 0 := (show (0 : ℝ) < η_w by linarith).ne'
  have hs0 : η_s ≠ 0 := (show (0 : ℝ) < η_s by linarith).ne'
  rw [foc_term_eq hq_w hpbar, foc_term_eq hq_s hpbar] at hfoc
  obtain ⟨kw, hkw⟩ : ∃ k, k = A_w * pbar ^ (-η_w) / pbar := ⟨_, rfl⟩
  obtain ⟨ks, hks⟩ : ∃ k, k = A_s * pbar ^ (-η_s) / pbar := ⟨_, rfl⟩
  rw [← hkw, ← hks] at hfoc
  have hkw_pos : 0 < kw := by
    rw [hkw]
    exact div_pos (mul_pos hA_w (Real.rpow_pos_of_pos hpbar _)) hpbar
  have hks_pos : 0 < ks := by
    rw [hks]
    exact div_pos (mul_pos hA_s (Real.rpow_pos_of_pos hpbar _)) hpbar
  obtain ⟨pw, hpw⟩ : ∃ x, x = c * η_w / (η_w - 1) := ⟨_, rfl⟩
  obtain ⟨ps, hps⟩ : ∃ x, x = c * η_s / (η_s - 1) := ⟨_, rfl⟩
  rw [← hpw, ← hps]
  have hpw_pos : 0 < pw := by
    rw [hpw]
    exact div_pos (mul_pos hc (by linarith)) hw1
  have hps_pos : 0 < ps := by
    rw [hps]
    exact div_pos (mul_pos hc (by linarith)) hs1
  have hpw_lt_ps : pw < ps := by
    rw [hpw, hps, div_lt_div_iff₀ hw1 hs1]
    nlinarith [mul_pos hc (sub_pos.mpr hη)]
  have hlow : pw < pbar := by
    by_contra H
    rw [not_lt] at H
    have H1 : pbar ≤ c * η_w / (η_w - 1) := by rw [← hpw]; exact H
    have H2 : pbar < c * η_s / (η_s - 1) := by rw [← hps]; exact H.trans_lt hpw_lt_ps
    have h1 : pbar * (η_w - 1) ≤ c * η_w := (le_div_iff₀ hw1).mp H1
    have h2 : pbar * (η_s - 1) < c * η_s := (lt_div_iff₀ hs1).mp H2
    have := mul_nonneg hkw_pos.le (show 0 ≤ η_w * c - (η_w - 1) * pbar by linarith)
    have := mul_pos hks_pos (show 0 < η_s * c - (η_s - 1) * pbar by linarith)
    linarith
  have hhigh : pbar < ps := by
    by_contra H
    rw [not_lt] at H
    have H2 : c * η_s / (η_s - 1) ≤ pbar := by rw [← hps]; exact H
    have H1 : c * η_w / (η_w - 1) < pbar := by rw [← hpw]; exact hpw_lt_ps.trans_le H
    have h2 : c * η_s ≤ pbar * (η_s - 1) := (div_le_iff₀ hs1).mp H2
    have h1 : c * η_w < pbar * (η_w - 1) := (div_lt_iff₀ hw1).mp H1
    have := mul_nonpos_of_nonneg_of_nonpos hks_pos.le
      (show η_s * c - (η_s - 1) * pbar ≤ 0 by linarith)
    have := mul_neg_of_pos_of_neg hkw_pos (show η_w * c - (η_w - 1) * pbar < 0 by linarith)
    linarith
  refine ⟨hlow, hhigh, ?_⟩
  have tw := rpow_neg_tangent_lt hpw_pos hpbar hlow.ne hη_w
  have ts := rpow_neg_tangent_lt hps_pos hpbar hhigh.ne' hη_s
  rw [hq_w pbar hpbar, hq_s pbar hpbar, hq_w pw hpw_pos, hq_s ps hps_pos]
  have dw : A_w * pbar ^ (-η_w) * (η_w * (pbar / pw - 1)) =
      -(pbar / c) * (kw * (η_w * c - (η_w - 1) * pbar)) := by
    rw [hkw, hpw]
    field_simp
    ring
  have ds : A_s * pbar ^ (-η_s) * (η_s * (pbar / ps - 1)) =
      -(pbar / c) * (ks * (η_s * c - (η_s - 1) * pbar)) := by
    rw [hks, hps]
    field_simp
    ring
  have hsum : A_w * pbar ^ (-η_w) * (η_w * (pbar / pw - 1)) +
      A_s * pbar ^ (-η_s) * (η_s * (pbar / ps - 1)) = 0 := by
    rw [dw, ds, ← mul_add, hfoc, mul_zero]
  have e1 : A_w * (pbar ^ (-η_w) * (1 + η_w * (pbar / pw - 1))) =
      A_w * pbar ^ (-η_w) + A_w * pbar ^ (-η_w) * (η_w * (pbar / pw - 1)) := by ring
  have e2 : A_s * (pbar ^ (-η_s) * (1 + η_s * (pbar / ps - 1))) =
      A_s * pbar ^ (-η_s) + A_s * pbar ^ (-η_s) * (η_s * (pbar / ps - 1)) := by ring
  have hw := mul_lt_mul_of_pos_left tw hA_w
  have hs := mul_lt_mul_of_pos_left ts hA_s
  rw [e1] at hw
  rw [e2] at hs
  linarith

end Domains.Economics.Monopoly.ConstantElasticityDiscrimination
