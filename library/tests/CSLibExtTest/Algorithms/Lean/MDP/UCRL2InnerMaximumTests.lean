/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.MDP.UCRL2InnerMaximum

/-!
# Tests for the inner maximum of extended value iteration

* For the law $p = (1/2, 1/4, 1/4)$ on three states, the values $V = (0, 1, 2)$ and $\beta = 1/2$,
  the best mean, the supremum of $\sum_s q(s) V(s)$ over the laws $q$ with
  $\sum_s |q(s) - p(s)| \le 1/2$, is $5/4$, attained by moving the mass $1/4$ from the first state
  to the last one.
* For finite nonempty sets of states and actions with decidable equality, $0 < \delta < 1$, a
  history of $t$ steps and every $u$, extended value iteration of UCRL2 has a greedy choice: a
  policy and laws within the transition radii of the empirical laws that attain the best means of
  $u$, the policy maximizing the largest plausible reward plus the best mean.

The second example assumes $0 < \delta < 1$; every other hypothesis is proved.
-/

namespace CSLibExtTest.Algorithms.Lean.MDP.UCRL2InnerMaximum

open Finset Cslib.Algorithms.Lean.MarkovDecision Cslib.Algorithms.Lean.MarkovDecision.UCRL2

/-- For $p = (1/2, 1/4, 1/4)$, $V = (0, 1, 2)$ and $\beta = 1/2$, the supremum of
$\sum_s q(s) V(s)$ over the laws $q$ on three states with $\sum_s |q(s) - p(s)| \le 1/2$ is
$5/4$. -/
example : bestNext (![1 / 2, 1 / 4, 1 / 4] : Fin 3 → ℝ) ![0, 1, 2] (1 / 2) = 5 / 4 := by
  have hr : IsThresholdRemoval (![1 / 2, 1 / 4, 1 / 4] : Fin 3 → ℝ) ![0, 1, 2]
      (min ((1 / 2 : ℝ) / 2) (1 - (![1 / 2, 1 / 4, 1 / 4] : Fin 3 → ℝ) 2)) 0
      ![1 / 4, 0, 0] := by
    refine ⟨fun s ↦ ?_, ?_, fun s hs ↦ ?_, fun s hs ↦ ?_⟩
    · fin_cases s <;> norm_num
    · simp [Fin.sum_univ_three]
      norm_num
    · fin_cases s <;> simp at hs ⊢ <;> norm_num at hs
    · fin_cases s <;> simp at hs ⊢
  have h := (bestNext_eq_of_isThresholdRemoval (s₀ := 2) (fun s ↦ by fin_cases s <;> norm_num)
    (by simp [Fin.sum_univ_three]; norm_num) (by norm_num) ![0, 1, 2]
    (fun s ↦ by fin_cases s <;> norm_num) hr).2.1
  rw [h]
  simp [Fin.sum_univ_three]
  norm_num

/-- For finite nonempty types of states and actions with decidable equality, $0 < \delta < 1$, a
history of $t$ steps and every $u$, there are a policy and laws within the transition radii of the
empirical laws that attain the best means of $u$, the policy maximizing the largest plausible
reward plus the best mean. -/
example {S A : Type} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A] [Nonempty S]
    [Nonempty A] (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) (t : ℕ) (h : History S (A × ℝ) t)
    (u : S → ℝ) :
    ∃ π q, IsEVIChoice (optimisticReward δ t h) (empiricalLaw t h)
      (fun s a ↦ transitionRadius S A δ (t + 1) (visitCount t h s a)) u π q :=
  exists_isEVIChoice_empirical hδ0 hδ1 t h u

end CSLibExtTest.Algorithms.Lean.MDP.UCRL2InnerMaximum
