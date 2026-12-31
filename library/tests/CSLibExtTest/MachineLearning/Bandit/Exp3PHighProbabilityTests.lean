/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.Bandit.Exp3PHighProbability

/-!
# Tests for the high-probability weak regret of Exp3.P

* For $K \ge 2$ arms, a horizon $T \ge 1$ and $\delta \in (0, 1)$, the parameters
  $\gamma = \min\{3/5, 2 \sqrt{(3/5) K \ln K / T}\}$ and $\alpha = 2 \sqrt{\ln(KT/\delta)}$ lie in
  $(0, 1]$ and $(0, \infty)$.
* With two arms, horizon $10$ and $\delta = 1/10$, Exp3.P with these parameters has weak regret
  above $4 \sqrt{20 \ln 200} + 4 \sqrt{(100/3) \ln 2} + 8 \ln 200$ with probability at most
  $1/10$, on every reward table with rewards in $[0, 1]$.

The first statement assumes $K \ge 2$ and $\delta \in (0, 1)$; the second, rewards in $[0, 1]$.
-/

namespace CSLibExtTest.MachineLearning.Bandit.Exp3PHighProbability

open Finset Cslib.MachineLearning.Bandit.Adversarial

/-- The parameters lie in their ranges. -/
theorem params_mem {K : ℕ} (hK : 2 ≤ K) (T : ℕ+) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    min (3 / 5) (2 * Real.sqrt (3 / 5 * (K * Real.log K / (T : ℕ)))) ∈ Set.Ioc (0 : ℝ) 1 ∧
      2 * Real.sqrt (Real.log (K * (T : ℕ) / δ)) ∈ Set.Ioi (0 : ℝ) := by
  have hK2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hT1 : (1 : ℝ) ≤ (T : ℕ) := Nat.one_le_cast.2 T.pos
  have hlogK : 0 < Real.log K := Real.log_pos (by linarith)
  have hL : 0 < Real.log (K * (T : ℕ) / δ) :=
    Real.log_pos (by rw [lt_div_iff₀ hδ0]; nlinarith)
  refine ⟨⟨lt_min (by norm_num) (by positivity), (min_le_left _ _).trans (by norm_num)⟩, ?_⟩
  exact mul_pos two_pos (Real.sqrt_pos.2 hL)

/-- Two arms, horizon $10$, $\delta = 1/10$, every table with rewards in $[0, 1]$. -/
example (x : Fin ((10 : ℕ+) : ℕ) → Fin 2 → ℝ) (hx : ∀ t i, x t i ∈ Set.Icc (0 : ℝ) 1) :
    (actionLaw (exp3P (10 : ℕ+) ⟨_, (params_mem le_rfl 10 (by norm_num : (0 : ℝ) < 1 / 10)
        (by norm_num)).2⟩ ⟨_, (params_mem le_rfl 10 (by norm_num : (0 : ℝ) < 1 / 10)
        (by norm_num)).1⟩) x).toOuterMeasure
        {a | 4 * Real.sqrt (((2 : ℕ) : ℝ) * ((10 : ℕ+) : ℕ) *
              Real.log (((2 : ℕ) : ℝ) * ((10 : ℕ+) : ℕ) / (1 / 10))) +
            4 * Real.sqrt (5 / 3 * (((2 : ℕ) : ℝ) * ((10 : ℕ+) : ℕ) * Real.log ((2 : ℕ) : ℝ))) +
            8 * Real.log (((2 : ℕ) : ℝ) * ((10 : ℕ+) : ℕ) / (1 / 10)) <
          univ.sup' univ_nonempty (fun i ↦ ∑ t, x t i) - ∑ t, x t (a t)} ≤
      ENNReal.ofReal (1 / 10) :=
  exp3P_high_probability (10 : ℕ+) _ _ le_rfl (by norm_num) (by norm_num) rfl rfl x hx

end CSLibExtTest.MachineLearning.Bandit.Exp3PHighProbability
