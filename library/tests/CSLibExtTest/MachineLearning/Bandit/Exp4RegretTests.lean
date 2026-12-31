/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.Bandit.Exp4Regret

/-!
# Tests for the expected regret of Exp4

* With three arms, two experts of which one is uniform, and $\gamma = 1/2$, the regret against the
  best expert is at most $(e - 1) \tilde G_{\max} / 2 + 6 \ln 2$.
* With a single expert, which is then the uniform one, the term $K \ln N / \gamma$ vanishes.
* With one expert per arm, who always recommends that arm, the uniform weights give the bound with
  $K \ln K / \gamma$ against the best arm: this is the bound of Exp3.

The examples assume rewards in $[0, 1]$, and the first two an advice family that contains the
uniform expert.
-/

namespace CSLibExtTest.MachineLearning.Bandit.Exp4Regret

open Finset Cslib.MachineLearning.Bandit.Adversarial

/-- Three arms, two experts of which one is uniform, $\gamma = 1/2$. -/
example (ξ : ℕ → Fin 2 → PMF (Fin 3)) (hunif : ∃ i₀, ∀ t j, (ξ t i₀ j).toReal = 1 / 3) {T : ℕ}
    (x : Fin T → Fin 3 → ℝ) (hx : ∀ t j, x t j ∈ Set.Icc (0 : ℝ) 1) :
    univ.sup' univ_nonempty (fun i ↦ ∑ t : Fin T, ∑ j, (ξ t i j).toReal * x t j) -
        (actionLaw (exp4 ⟨1 / 2, by norm_num, by norm_num⟩ ξ) x).expect
          (fun a ↦ ∑ t, x t (a t)) ≤
      (Real.exp 1 - 1) / 2 *
          univ.sup' univ_nonempty (fun i ↦ ∑ t : Fin T, ∑ j, (ξ t i j).toReal * x t j) +
        6 * Real.log 2 := by
  have h := sup_sub_expect_exp4_le ⟨1 / 2, by norm_num, by norm_num⟩ ξ (by simpa using hunif) x hx
  have e : ((3 : ℕ) : ℝ) * Real.log ((2 : ℕ) : ℝ) / (1 / 2 : ℝ) = 6 * Real.log 2 := by
    push_cast
    ring
  rw [e] at h
  linarith

/-- With a single expert the bound is $(e - 1) \gamma \tilde G_{\max}$. -/
example {K : ℕ} [NeZero K] (γ : Set.Ioc (0 : ℝ) 1) (ξ : ℕ → Fin 1 → PMF (Fin K))
    (hunif : ∀ t j, (ξ t 0 j).toReal = 1 / K) {T : ℕ} (x : Fin T → Fin K → ℝ)
    (hx : ∀ t j, x t j ∈ Set.Icc (0 : ℝ) 1) :
    univ.sup' univ_nonempty (fun i ↦ ∑ t : Fin T, ∑ j, (ξ t i j).toReal * x t j) -
        (actionLaw (exp4 γ ξ) x).expect (fun a ↦ ∑ t, x t (a t)) ≤
      (Real.exp 1 - 1) * γ *
        univ.sup' univ_nonempty (fun i ↦ ∑ t : Fin T, ∑ j, (ξ t i j).toReal * x t j) := by
  simpa using sup_sub_expect_exp4_le γ ξ ⟨0, hunif⟩ x hx

/-- With one expert per arm, who always recommends that arm, the regret is at most
$(e - 1) \gamma \tilde G_{\max} + K \ln K / \gamma$. -/
example {K : ℕ} [NeZero K] (γ : Set.Ioc (0 : ℝ) 1) {T : ℕ} (x : Fin T → Fin K → ℝ)
    (hx : ∀ t j, x t j ∈ Set.Icc (0 : ℝ) 1) :
    univ.sup' univ_nonempty (fun i ↦ ∑ t : Fin T, ∑ j, (PMF.pure i j).toReal * x t j) -
        (actionLaw (exp4 γ fun _ ↦ PMF.pure) x).expect (fun a ↦ ∑ t, x t (a t)) ≤
      (Real.exp 1 - 1) * γ *
          univ.sup' univ_nonempty (fun i ↦ ∑ t : Fin T, ∑ j, (PMF.pure i j).toReal * x t j) +
        K * Real.log K / γ :=
  sup_sub_expect_exp4_le_of_sum_eq γ (fun _ ↦ PMF.pure) (α := fun _ ↦ 1 / K)
    (fun _ ↦ by positivity) (by simp [NeZero.ne K])
    (fun _ j ↦ by simp [PMF.pure_apply, apply_ite ENNReal.toReal]) x hx

end CSLibExtTest.MachineLearning.Bandit.Exp4Regret
