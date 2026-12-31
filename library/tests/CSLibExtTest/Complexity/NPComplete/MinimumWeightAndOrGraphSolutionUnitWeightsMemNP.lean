/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MinimumWeightAndOrGraphSolutionUnitWeightsMemNP
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# MINIMUM WEIGHT AND/OR GRAPH SOLUTION with unit weights: NP membership tests

The tests decide a lone or-vertex with no arcs, accepted with bound `1`, and an and-vertex with
two unit arcs, rejected with bound `1`, and they extract the verifier that NP membership
provides: it accepts some short certificate for the first instance and no short certificate for
the second.

The two instances and their decisions follow the examples of the test module
`CSLibExtTest.Complexity.NPComplete.MinimumWeightAndOrGraphSolutionUnitWeightsDefs`, and the
extraction of the verifier follows the last example of
`CSLibExtTest.Complexity.NPComplete.AsymmetricTspMemNP`.
-/

namespace CSLibExtTest.Complexity.NPComplete.MinimumWeightAndOrGraphSolutionUnitWeightsMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.MinimumWeightAndOrGraphSolution
  (MinimumWeightAndOrGraphSolutionInstance MinimumWeightAndOrGraphSolutionFeasible)
open MetaMathlibExt.Complexity.NPComplete.MinimumWeightAndOrGraphSolutionUnitWeights

-- A lone or-vertex `s` with no arcs, bound `1`.
private def lone : MinimumWeightAndOrGraphSolutionInstance := (1, 0, [], [false], 1)

-- An and-vertex `s` with two unit arcs, bound `1`.
private def fork : MinimumWeightAndOrGraphSolutionInstance :=
  (3, 0, [(0, 1, 1), (0, 2, 1)], [true, false, false], 1)

private theorem lone_accepted :
    minimumWeightAndOrGraphSolutionUnitWeightsDec (bitEncode lone) = true := by
  simp only [minimumWeightAndOrGraphSolutionUnitWeightsDec, bitDecode_bitEncode,
    decide_eq_true_eq]
  refine ⟨⟨⟨by decide, by simp [lone], by simp [lone], ⟨id, by simp [lone]⟩, by decide, rfl,
    by decide⟩, by simp [lone]⟩, {0}, ∅, by simp [lone], by simp [lone], by simp, ?_, ?_,
    by simp⟩
  · intro v hv hf
    simp at hv
    simp [hv, lone] at hf
  · intro v _ _ ⟨a, ha, _⟩
    simp [lone] at ha

private theorem fork_rejected :
    minimumWeightAndOrGraphSolutionUnitWeightsDec (bitEncode fork) = false := by
  have hf : ¬ MinimumWeightAndOrGraphSolutionFeasible fork := by
    rintro ⟨V', A', hs, -, -, hand, -, hK⟩
    have h0 : 0 ∈ A' := hand 0 hs rfl 0 (by decide) rfl
    have h1 : 1 ∈ A' := hand 0 hs rfl 1 (by decide) rfl
    have := Finset.sum_le_sum_of_subset_of_nonneg (f := fun k =>
      (([(0, 1, 1), (0, 2, 1)] : List (ℕ × ℕ × ℕ)).getD k (0, 0, 0)).2.2)
      (Finset.insert_subset_iff.2 ⟨h0, Finset.singleton_subset_iff.2 h1⟩)
      (fun _ _ _ => Nat.zero_le _)
    simp [fork] at this hK
    omega
  simp [minimumWeightAndOrGraphSolutionUnitWeightsDec, bitDecode_bitEncode, hf]

example : ∃ (q : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    (∃ w : List Bool, w.length ≤ q.eval (bitEncode lone).length ∧
      R (bitEncode lone, w) = true) ∧
    (∀ w : List Bool, w.length ≤ q.eval (bitEncode fork).length →
      R (bitEncode fork, w) = false) := by
  obtain ⟨q, R, hR, h⟩ := minimumWeightAndOrGraphSolutionUnitWeights_mem_NP
  refine ⟨q, R, hR, (h _).mp lone_accepted, fun w hw => ?_⟩
  cases hr : R (bitEncode fork, w) with
  | false => rfl
  | true =>
    have ha := (h _).mpr ⟨w, hw, hr⟩
    rw [fork_rejected] at ha
    contradiction

end CSLibExtTest.Complexity.NPComplete.MinimumWeightAndOrGraphSolutionUnitWeightsMemNP
