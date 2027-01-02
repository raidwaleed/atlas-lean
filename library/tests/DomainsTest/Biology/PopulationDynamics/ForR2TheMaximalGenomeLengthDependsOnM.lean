/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationDynamics.ForR2TheMaximalGenomeLengthDependsOnM
import Mathlib.Tactic.NormNum

/-! # Checks for the dependence of the maximal genome length of `R₂` on `M` -/

open ReplicaseProtocell

/-- A lone `A` of `R₂` keeps rate `1`; two of them get the advantage `a`. -/
example : rateA 5 1 = 1 ∧ rateA 5 2 = 5 ∧ rateB 5 1 = 5 ∧ rateB 5 0 = 1 := by
  norm_num [rateA, rateB]

/-- Division of a full cell `(2, 1)` into two: daughter `(1, 1)` is expected `2/3` times. -/
example : offspring .intoTwo 3 2 1 1 1 = 2 / 3 := by
  norm_num [offspring, Nat.choose]

/-- Division of a full cell `(2, 1)` into many gives two lone `A` cells. -/
example : offspring .intoMany 3 2 1 1 0 = 2 := by
  norm_num [offspring]

/-- For division into many, the maximal maintainable `L` is not the same for all `M ≥ 2`. -/
example : ∃ μ a : ℝ, 0 < μ ∧ μ < 1 ∧ 1 < a ∧
    ¬ ∃ n, ∀ M, 2 ≤ M → IsGreatest {L | Maintained .intoMany μ a M L} n := by
  obtain ⟨μ, a, hμ, hμ1, ha, M, M', n, n', hM, hM', hn, hn', hne⟩ :=
    maxMaintainableLength_dependsOn_maxSize .intoMany
  refine ⟨μ, a, hμ, hμ1, ha, fun ⟨k, hk⟩ => hne ?_⟩
  exact (hn.unique (hk M hM)).trans ((hk M' hM').unique hn')

/-- Neither the empty daughter `(0, 0)` nor a daughter `(2, 1)` as full as its parent is a growing
cell for `M = 3`, so a full cell `(2, 1)` yields none of either, in both division modes. -/
example : offspring .intoTwo 3 2 1 0 0 = 0 ∧ offspring .intoTwo 3 2 1 2 1 = 0 ∧
    offspring .intoMany 3 2 1 0 0 = 0 ∧ offspring .intoMany 3 2 1 2 1 = 0 := by
  norm_num [offspring]

/-- For division into two, the maximal maintainable `L` is not the same for all `M ≥ 2`. -/
example : ∃ μ a : ℝ, 0 < μ ∧ μ < 1 ∧ 1 < a ∧
    ¬ ∃ n, ∀ M, 2 ≤ M → IsGreatest {L | Maintained .intoTwo μ a M L} n := by
  obtain ⟨μ, a, hμ, hμ1, ha, M, M', n, n', hM, hM', hn, hn', hne⟩ :=
    maxMaintainableLength_dependsOn_maxSize .intoTwo
  refine ⟨μ, a, hμ, hμ1, ha, fun ⟨k, hk⟩ => hne ?_⟩
  exact (hn.unique (hk M hM)).trans ((hk M' hM').unique hn')
