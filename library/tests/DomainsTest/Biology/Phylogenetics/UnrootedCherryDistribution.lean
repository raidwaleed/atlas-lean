/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Phylogenetics.UnrootedCherryDistribution

namespace DomainsTest.Biology.Phylogenetics.UnrootedCherryDistribution

open WantedExt.Biology.Phylogenetics.UnrootedCherryDistributionWanted
open WantedExt.Biology.ComputationalBiology.CherryDistributionWanted

/-- Positive test for `uniformProb_cherryCount_succ`: at `n = 4, k = 2`, the
recurrence gives `P(B₅ = 2) = P(B₄ = 2) + (2 / 5) * P(B₄ = 1)`. -/
example :
    uniformProb 5 (· = 2) =
      uniformProb 4 (· = 2) + 2 / 5 * uniformProb 4 (· = 1) := by
  have h := uniformProb_cherryCount_succ 4 2 (by norm_num) (by norm_num) (by norm_num)
  norm_num at h
  exact h

/-- Positive test for `uniformProb_cherryCount_strictLogConcave` at `n = 4, k = 2`. -/
example :
    uniformProb 4 (· = 1) * uniformProb 4 (· = 3) < uniformProb 4 (· = 2) ^ 2 :=
  uniformProb_cherryCount_strictLogConcave 4 2 (by norm_num) (by norm_num) (by norm_num)

/-- Positive test for `uniformProb_cherryCount_mode`: at `n = 9`, the mode is at
`k = 3`, so `P(B₉ = 2) < P(B₉ = 3)` and `P(B₉ = 4) < P(B₉ = 3)`. -/
example :
    uniformProb 9 (· = 2) < uniformProb 9 (· = 3) ∧
      uniformProb 9 (· = 4) < uniformProb 9 (· = 3) := by
  obtain ⟨hinc, hdec⟩ := uniformProb_cherryCount_mode 9 (by norm_num)
  exact ⟨hinc 3 (by norm_num) (by norm_num), hdec 3 (by norm_num) (by norm_num)⟩

/-- Negative boundary test for `uniformProb_cherryCount_mode`: the upper bound
`k ≤ (n + 3) / 4` on the increasing branch is sharp. At `n = 9`, `(9 + 3) / 4 = 3`;
at `k = 4`, `2 ≤ 4` holds while `4 ≤ 3` fails, and `P(B₉ = 3) < P(B₉ = 4)` is
false because `P(B₉ = 4) < P(B₉ = 3)`. -/
example : ¬ (uniformProb 9 (· = 3) < uniformProb 9 (· = 4)) := by
  obtain ⟨_, hdec⟩ := uniformProb_cherryCount_mode 9 (by norm_num)
  exact (hdec 3 (by norm_num) (by norm_num)).asymm

end DomainsTest.Biology.Phylogenetics.UnrootedCherryDistribution
