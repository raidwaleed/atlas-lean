/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import MathlibExt.Analysis.ODE.BihariLaSalle

@[expose] public section

open Set Real

namespace MathlibExtTest.Analysis.ODE.BihariLaSalle

open MathlibExt.Analysis.ODE

-- With `w = id`, `G(x) = log (x / c)` and the inverse form is Gronwall's inequality
-- `u(t) ≤ c exp (∫ₐᵗ f)`.
example {u f : ℝ → ℝ} {a b c : ℝ} (hu : ContinuousOn u (Icc a b))
    (hu0 : ∀ t ∈ Icc a b, 0 ≤ u t) (hf : ContinuousOn f (Icc a b))
    (hf0 : ∀ t ∈ Icc a b, 0 ≤ f t) (hc : 0 < c)
    (h : ∀ t ∈ Icc a b, u t ≤ c + ∫ s in a..t, f s * id (u s)) :
    ∀ t ∈ Icc a b, u t ≤ c * exp (∫ s in a..t, f s) := by
  intro t ht
  have hx : 0 < c * exp (∫ s in a..t, f s) := by positivity
  refine le_of_integral_inv_eq_of_le_add_integral_mul hu hu0 hf hf0 continuousOn_id
    monotoneOn_id (fun x hx => hx) hc h ht hx ?_
  simp only [id]
  rw [integral_inv_of_pos hc hx, mul_div_cancel_left₀ _ hc.ne', log_exp]

-- The direct form with `w = id`: `log (u t / c) ≤ ∫ₐᵗ f` wherever `u t > 0`.
example {u f : ℝ → ℝ} {a b c : ℝ} (hu : ContinuousOn u (Icc a b))
    (hu0 : ∀ t ∈ Icc a b, 0 ≤ u t) (hf : ContinuousOn f (Icc a b))
    (hf0 : ∀ t ∈ Icc a b, 0 ≤ f t) (hc : 0 < c)
    (h : ∀ t ∈ Icc a b, u t ≤ c + ∫ s in a..t, f s * u s) {t : ℝ} (ht : t ∈ Icc a b)
    (hut : 0 < u t) : log (u t / c) ≤ ∫ s in a..t, f s := by
  have := integral_inv_le_integral_of_le_add_integral_mul (w := id) hu hu0 hf hf0
    continuousOn_id monotoneOn_id (fun x hx => hx) hc h t ht hut
  simpa only [id, integral_inv_of_pos hc hut] using this

-- The hypothesis `f ≥ 0` cannot be dropped: with `f = -1`, `w = id`, `c = 1` and the constant
-- `u = 1 / 2` on `[0, 1]`, the integral hypothesis holds, but the conclusion of the first form
-- fails at `t = 1`.
example :
    (∀ t ∈ Icc (0 : ℝ) 1, (1 / 2 : ℝ) ≤ 1 + ∫ _ in (0 : ℝ)..t, (-1 : ℝ) * (1 / 2)) ∧
      ¬ (∫ s in (1 : ℝ)..(1 / 2), s⁻¹ ≤ ∫ _ in (0 : ℝ)..1, (-1 : ℝ)) := by
  refine ⟨fun t ht => ?_, ?_⟩
  · simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    linarith [ht.2]
  · rw [integral_inv_of_pos one_pos (by norm_num), intervalIntegral.integral_const]
    have h2 : log 2 < 1 := by
      have := log_lt_sub_one_of_pos (x := 2) two_pos (by norm_num)
      linarith
    have h : log (1 / 2 / 1 : ℝ) = -log 2 := by
      rw [div_one, one_div, log_inv]
    rw [h]
    simp only [sub_zero, smul_eq_mul, mul_neg, mul_one, neg_le_neg_iff, not_le]
    exact h2

end MathlibExtTest.Analysis.ODE.BihariLaSalle
