/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GraphTheory.CircularFlowOddRegularGraphs
import Mathlib.Tactic.NormNum

open SimpleGraph MathlibExt.GraphTheory.CircularFlowOddRegularGraphsOpenGardenProblem59997Wanted

namespace CircularFlowTests

-- The public refutation applies to the quantified claim through an ordinary import.
example (h : ∀ (t : ℕ), 1 < t → ∀ (V E : Type) [Fintype V] [Fintype E]
    (M : EdgeIndexedMultigraph V E), IsRGraph M (2 * t + 1) →
      {r : ℝ | HasNowhereZeroFlow M r}.Nonempty ∧
        sInf {r : ℝ | HasNowhereZeroFlow M r} ≤ 2 + 2 / (t : ℝ)) : False :=
  circularFlowOddRegularGraphs_refuted h

example {V E : Type} (M : EdgeIndexedMultigraph V E) (X : Set V) :
    cutSize M X = {e | ∃ u ∈ M.ends e, ∃ w ∈ M.ends e, u ∈ X ∧ w ∉ X}.ncard := rfl

-- The flow bounds are conditions on edges, not a separate lower bound on the parameter.
private theorem edgeless (M : EdgeIndexedMultigraph Empty Empty) :
    IsRGraph M 13 ∧ sInf {r : ℝ | HasNowhereZeroFlow M r} = 0 := by
  have he : {r : ℝ | HasNowhereZeroFlow M r} = Set.univ := by
    apply Set.eq_univ_of_forall
    intro r
    exact ⟨id, Empty.elim, fun e ↦ e.elim, fun e ↦ e.elim, fun v ↦ v.elim⟩
  rw [he, Real.sInf_univ]
  refine ⟨⟨fun v ↦ v.elim, fun X h ↦ ?_⟩, rfl⟩
  have hx : X = ∅ := by ext x; exact x.elim
  simp [hx] at h

-- Negative edge values are allowed: both parallel edges can have the same head.
private theorem signed_parallel (M : EdgeIndexedMultigraph Bool Bool)
    (h : ∀ e, M.ends e = s(false, true)) :
    HasNowhereZeroFlow M 2 := by
  refine ⟨fun _ ↦ true, fun e ↦ if e then -1 else 1, ?_, ?_, ?_⟩
  · intro e; simp [h]
  · intro e; cases e <;> norm_num
  · intro v; cases v <;> simp [h]

end CircularFlowTests
