/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.Risk.Riskiness
import Mathlib.Tactic

/-!
# Tests for the riskiness of a gamble

* The gamble that wins $2$ or loses $1$ with probability $1/2$ each has the riskiness
  $1/\log \varphi$, with $\varphi = (1 + \sqrt 5)/2$.
* Its double, which wins $4$ or loses $2$, has the riskiness $2/\log \varphi$.
* An agent with constant absolute risk aversion $1/4$ accepts the gamble at every wealth, one with
  coefficient $1$ rejects it, and the one with coefficient $\log \varphi$ is indifferent.

The gamble is explicit, so every hypothesis of the theorems is proved; no hypothesis is assumed.
-/

namespace DomainsTest.Economics.Risk.Riskiness

open MathlibExt.Economics.Risk MathlibExt.Economics.Risk.Riskiness Real

-- Two equally likely outcomes.
private noncomputable def p : Fin 2 → ℝ := fun _ => 1 / 2

-- Win `2` or lose `1`.
private noncomputable def g : Fin 2 → ℝ := ![2, -1]

private theorem hg : IsGamble p g := by
  refine ⟨fun _ => by norm_num [p], by simp [p], ⟨1, by simp [g]⟩, ?_⟩
  simp [p, g, Fin.sum_univ_two]
  norm_num

-- The golden ratio.
private noncomputable def φ : ℝ := (1 + √5) / 2

private theorem φ_pos : 0 < φ := by
  unfold φ
  positivity

private theorem φ_sq : φ ^ 2 = φ + 1 := by
  unfold φ
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  nlinarith

private theorem φ_lt : φ < 7 / 4 := by
  unfold φ
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  nlinarith [Real.sqrt_nonneg 5]

private theorem one_lt_φ : 1 < φ := by
  unfold φ
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  nlinarith [Real.sqrt_nonneg 5]

private theorem log_φ_pos : 0 < log φ := Real.log_pos one_lt_φ

-- The riskiness of the gamble is `1 / log φ`.
private theorem riskiness_g : riskiness p g = (log φ)⁻¹ := by
  refine ((riskiness_spec hg).2.2 _ (inv_pos.2 log_φ_pos) ?_).symm
  have h2 : exp (-(2 / (log φ)⁻¹)) = (φ ^ 2)⁻¹ := by
    rw [div_inv_eq_mul, exp_neg, show 2 * log φ = log (φ ^ 2) by rw [Real.log_pow]; norm_num,
      exp_log (by have := φ_pos; positivity)]
  have h1 : exp (-(-1 / (log φ)⁻¹)) = φ := by
    rw [div_inv_eq_mul, show -(-1 * log φ) = log φ by ring, exp_log φ_pos]
  simp only [p, g, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, h2, h1]
  have hφ := φ_pos
  rw [φ_sq]
  field_simp
  nlinarith [φ_sq]

example : riskiness p g = 1 / log φ := by
  rw [riskiness_g, one_div]

-- The double of the gamble has twice the riskiness.
example : riskiness p (fun ω => 2 * g ω) = 2 / log φ := by
  rw [(riskiness_mul hg (by norm_num : (0 : ℝ) < 2)).2, riskiness_g, div_eq_mul_inv]

-- An agent with constant absolute risk aversion `1/4` accepts the gamble at every wealth.
example (w : ℝ) : caraUtility (1 / 4) w < ∑ ω, p ω * caraUtility (1 / 4) (w + g ω) := by
  refine (riskiness_eq_inv_cara hg w).2.2.1 _ (by norm_num) ?_
  rw [riskiness_g, inv_inv]
  have h := Real.one_sub_inv_le_log_of_pos φ_pos
  have hinv : φ⁻¹ = φ - 1 := by
    have := φ_pos
    field_simp
    nlinarith [φ_sq]
  rw [hinv] at h
  linarith [φ_lt]

-- An agent with constant absolute risk aversion `1` rejects the gamble at every wealth.
example (w : ℝ) : ∑ ω, p ω * caraUtility 1 (w + g ω) < caraUtility 1 w := by
  refine (riskiness_eq_inv_cara hg w).2.2.2 _ ?_
  rw [riskiness_g, inv_inv]
  have h := Real.log_le_sub_one_of_pos φ_pos
  linarith [φ_lt]

-- The agent with constant absolute risk aversion `log φ` is indifferent at every wealth.
example (w : ℝ) : ∑ ω, p ω * caraUtility (log φ) (w + g ω) = caraUtility (log φ) w := by
  rw [(riskiness_eq_inv_cara hg w).2.1 _ log_φ_pos, riskiness_g, inv_inv]

end DomainsTest.Economics.Risk.Riskiness
