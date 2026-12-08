/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.PAVMarginalContributionsComplete
import Mathlib.Tactic.NormNum

/-! # Tests for `MathlibExt.GameTheory.PAVMarginalContributionsComplete` -/

open MathlibExt.GameTheory.SocialChoice.ApprovalCommittee

namespace MathlibExtTest.GameTheory.PAVMarginalContributionsComplete

/-- Nonzero positive test for `pavScore_marginal_contributions`: with 3 voters (`Fin 3`),
3 candidates (`Fin 3`), committee `W = {0, 1}` of size `k = 2`, and ballots
`A 0 = {0, 1, 2}`, `A 1 = {0, 2}`, `A 2 = ∅`, two voters approve at least one member of `W`
(total removal contribution `= 2 ≤ 3`), and adding `c = 2 ∉ W` increases `pavScore` by
`1 / (2 + 1) + 1 / (1 + 1) = 5 / 6`. -/
example :
    let A : Fin 3 → Finset (Fin 3) :=
      ![({0, 1, 2} : Finset (Fin 3)), {0, 2}, ∅]
    let W : Finset (Fin 3) := {0, 1}
    (∑ w ∈ W, (pavScore A W - pavScore A (W.erase w))) = 2 ∧
      (Finset.univ.filter fun i => (A i ∩ W).Nonempty).card ≤ Fintype.card (Fin 3) ∧
      pavScore A (insert (2 : Fin 3) W) - pavScore A W = 5 / 6 := by
  intro A W
  have hmain := pavScore_marginal_contributions A 2 (by decide) (by decide) W (by decide)
  rcases hmain with ⟨hrem, hle, hadd⟩
  refine ⟨?_, hle, ?_⟩
  · rw [hrem]
    have hcard : (Finset.univ.filter fun i => (A i ∩ W).Nonempty).card = 2 := by decide
    simp [hcard]
  · rw [hadd 2 (by decide)]
    have hfilt : Finset.univ.filter (fun i : Fin 3 => (2 : Fin 3) ∈ A i) = {0, 1} := by
      decide
    rw [hfilt]
    have h0 : (A 0 ∩ W).card = 2 := by decide
    have h1 : (A 1 ∩ W).card = 1 := by decide
    simp only [Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1), h0, h1]
    norm_num

/-- Genuine negative boundary test (dropping `c ∉ W`): on the same 3-voter, 3-candidate
election with `k = 2` and `W = {0, 1}`, all other hypotheses hold (`1 ≤ k ≤ 3`, `W.card = 2`),
yet for `c = 0 ∈ W` the addition formula fails (`pavScore A (insert 0 W) - pavScore A W = 0`,
while the RHS sum over voters approving `0` is `5 / 6 ≠ 0`). -/
example :
    let A : Fin 3 → Finset (Fin 3) :=
      ![({0, 1, 2} : Finset (Fin 3)), {0, 2}, ∅]
    let W : Finset (Fin 3) := {0, 1}
    pavScore A (insert (0 : Fin 3) W) - pavScore A W ≠
      ∑ i ∈ Finset.univ.filter (fun i => (0 : Fin 3) ∈ A i),
        (1 : ℚ) / ((A i ∩ W).card + 1) := by
  intro A W
  have hins : insert (0 : Fin 3) W = W := Finset.insert_eq_of_mem (by decide)
  have hfilt : Finset.univ.filter (fun i : Fin 3 => (0 : Fin 3) ∈ A i) = {0, 1} := by
    decide
  have h0 : (A 0 ∩ W).card = 2 := by decide
  have h1 : (A 1 ∩ W).card = 1 := by decide
  rw [hins, sub_self, hfilt]
  simp only [Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1), h0, h1]
  norm_num

end MathlibExtTest.GameTheory.PAVMarginalContributionsComplete
