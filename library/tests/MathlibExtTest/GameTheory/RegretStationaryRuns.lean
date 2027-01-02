/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.RegretStationaryRuns
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for swap and internal regret by stationary plays

1. Two actions `0` and `1`, any number of rounds, any losses, and the learner on the ordered pairs
   of distinct actions that always recommends the pair `(0, 1)`: the pair-expert construction has
   a play, and every play of it puts mass `0` on action `0` and mass `1` on action `1` in every
   round.
2. The learner of example 1, one round and the losses `0` of action `0` and `1` of action `1`: every
   play of the pair-expert construction has internal regret `1` over the ordered pairs of distinct
   actions, and the external regret of the learner on the losses it is fed is `1` too.
3. The weights `(1/4, 3/4)` on the actions `0` and `1`, with the mass of action `0` moved to
   action `1`, are `(0, 1)`.
-/

namespace MathlibExtTest.GameTheory.RegretStationaryRuns

open MathlibExt.GameTheory.Regret

-- The pair `(0, 1)`.
private def e01 : ActionSwitch (Fin 2) := ⟨(0, 1), by decide⟩

private theorem isSimplex_single : IsSimplex (fun e : ActionSwitch (Fin 2) =>
    if e = e01 then (1 : ℝ) else 0) :=
  (isSimplex_iff _).2 ⟨fun e => by split_ifs <;> norm_num, by simp⟩

-- The learner that always recommends the pair `(0, 1)`.
private noncomputable def alwaysSwitch (_ : List (ActionSwitch (Fin 2) → ℝ)) :
    Convexity.StdSimplex ℝ (ActionSwitch (Fin 2)) :=
  IsSimplex.toStdSimplex _ isSimplex_single

private theorem play_eq {T : ℕ} {loss x : Fin T → Fin 2 → ℝ}
    (hx : IsPairExpertRun alwaysSwitch loss x) (t : Fin T) : x t 0 = 0 ∧ x t 1 = 1 := by
  have h0 := (hx t).2 0
  have hs := ((isSimplex_iff _).1 (hx t).1).2
  simp only [recommendedPlay, alwaysSwitch, IsSimplex.toStdSimplex_weights, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h0
  rw [moveMass_eq e01.2] at h0
  rw [Fin.sum_univ_two] at hs
  have h00 : x t 0 = 0 := by simpa [e01] using h0
  exact ⟨h00, by linarith⟩

-- Example 1.
example {T : ℕ} (loss : Fin T → Fin 2 → ℝ) :
    (∃ x, IsPairExpertRun alwaysSwitch loss x) ∧
      ∀ x, IsPairExpertRun alwaysSwitch loss x → ∀ t, x t 0 = 0 ∧ x t 1 = 1 :=
  ⟨((swapRegret_and_switchRegret_of_runs loss).2.2.2 alwaysSwitch).1, fun _ hx => play_eq hx⟩

-- One round, in which action `0` loses `0` and action `1` loses `1`.
private def oneLoss : Fin 1 → Fin 2 → ℝ := fun _ => ![0, 1]

private theorem switchRegret_oneLoss {x : Fin 1 → Fin 2 → ℝ}
    (hx : IsPairExpertRun alwaysSwitch oneLoss x) : switchRegret x oneLoss = 1 := by
  obtain ⟨h0, h1⟩ := play_eq hx 0
  rw [switchRegret_eq_sup']
  refine le_antisymm (Finset.sup'_le _ _ ?_) ?_
  · rintro ⟨⟨a, b⟩, hab⟩ -
    fin_cases a <;> fin_cases b <;> simp_all [oneLoss]
  · refine Finset.le_sup'_of_le _
      (Finset.mem_univ (⟨(1, 0), by decide⟩ : ActionSwitch (Fin 2))) ?_
    simp [oneLoss, h1]

-- Example 2.
example (x : Fin 1 → Fin 2 → ℝ) (hx : IsPairExpertRun alwaysSwitch oneLoss x) :
    switchRegret x oneLoss = 1 ∧
      externalRegret (recommendedPlay alwaysSwitch (switchLoss x oneLoss))
        (switchLoss x oneLoss) = 1 :=
  ⟨switchRegret_oneLoss hx, by
    rw [← ((swapRegret_and_switchRegret_of_runs oneLoss).2.2.2 alwaysSwitch).2 x hx]
    exact switchRegret_oneLoss hx⟩

-- Example 3.
example : moveMass 0 1 ![(1 / 4 : ℝ), 3 / 4] = ![0, 1] := by
  funext c
  fin_cases c <;> norm_num [moveMass]

end MathlibExtTest.GameTheory.RegretStationaryRuns
