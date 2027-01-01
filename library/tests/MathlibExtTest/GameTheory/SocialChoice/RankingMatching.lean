/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.SocialChoice.RankingMatching
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for the ranking-matching lemma

There are two voters and two candidates. Voter `0` ranks candidate `0` first and voter `1` ranks
candidate `1` first.

* Some candidate has a domination graph with a perfect matching.
* For voter weights `1 / 2, 1 / 2` and candidate weights `1 / 4, 3 / 4`, candidate `1` admits a
  fractional perfect matching. The proof rules out candidate `0`: voter `1` would have to send
  `1 / 2` to a candidate of weight `1 / 4`.
-/

namespace MathlibExt.GameTheory.SocialChoice.MetricDistortion

open MathlibExt.GameTheory.SocialChoice.ArrowWanted (Profile StrictTotalOrder)

/-- Voter `0` prefers `0` to `1`, and voter `1` prefers `1` to `0`. -/
private def opposite : Profile (Fin 2) (Fin 2) := ![
  StrictTotalOrder.mk (fun a b => a < b) (fun a => lt_irrefl a) (fun h₁ h₂ => h₁.trans h₂)
    fun h => lt_or_gt_of_ne h,
  StrictTotalOrder.mk (fun a b => b < a) (fun a => lt_irrefl a) (fun h₁ h₂ => h₂.trans h₁)
    fun h => (lt_or_gt_of_ne h).symm]

example : ∃ a, ∃ M : (dominationGraph opposite a).Subgraph, M.IsPerfectMatching :=
  (exists_isPerfectMatching_and_exists_fractionalPerfectMatching opposite).1

example : ∃ w : Fin 2 → Fin 2 → ℝ, (∀ v c, 0 ≤ w v c) ∧
    (∀ v c, w v c ≠ 0 → 1 = c ∨ (opposite v).lt 1 c) ∧
    (∀ v, ∑ c, w v c = (![1 / 2, 1 / 2] : Fin 2 → ℝ) v) ∧
    ∀ c, ∑ v, w v c = (![1 / 4, 3 / 4] : Fin 2 → ℝ) c := by
  obtain ⟨a, w, h₁, h₂, h₃, h₄⟩ :=
    (exists_isPerfectMatching_and_exists_fractionalPerfectMatching opposite).2 ![1 / 2, 1 / 2]
      ![1 / 4, 3 / 4] (fun v => by fin_cases v <;> norm_num) (fun c => by fin_cases c <;> norm_num)
      (by norm_num [Fin.sum_univ_two])
  have ha : a = 1 := by
    by_contra hne
    obtain rfl : a = 0 := by omega
    have h₅ : w 1 1 = 0 := by
      by_contra h
      rcases h₂ 1 1 h with h | h
      · exact absurd h (by decide)
      · exact absurd (show (1 : Fin 2) < 0 from h) (by decide)
    have h₆ := h₃ 1
    have h₇ := h₄ 0
    simp only [Fin.sum_univ_two, h₅, Matrix.cons_val_zero, Matrix.cons_val_one] at h₆ h₇
    have h₈ := h₁ 0 0
    norm_num at h₆ h₇
    linarith
  subst ha
  exact ⟨w, h₁, h₂, h₃, h₄⟩

end MathlibExt.GameTheory.SocialChoice.MetricDistortion
