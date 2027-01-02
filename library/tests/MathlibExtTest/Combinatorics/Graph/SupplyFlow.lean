/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Graph.SupplyFlow
import Mathlib.Tactic.NormNum

namespace MathlibExtTest.Combinatorics.Graph.SupplyFlowTest

open MathlibExt.Combinatorics.Graph.ArcNetwork SupplyFlow
open Sum (inl inr)

private def src (_ : Unit) := false
private def dst (_ : Unit) := true
private def demand (v : Bool) : ℝ := if v then -2 else 2

-- A negative flow of -2 on false → true, between -3 and -1. The original arc has
-- residual capacity 2, but the source at false and sink at true only need one unit.
example : IsGreatest {z : ℝ | ∃ F, IsArcFeasible (auxTail src) (auxHead dst)
    (auxCapacity (fun _ => 2) (fun v => if v then 1 else -1)) (inr false) (inr true) F ∧
    z = ∑ v, F (inr (inl v))} 1 := by
  have hf : IsBoundedFlow src dst (fun _ => -3) (fun _ => -1) demand (fun _ => -2) := by
    refine ⟨fun e => by norm_num, fun e => by norm_num, funext fun v => ?_⟩
    cases v <;> norm_num [incidence_mulVec, Finset.sum_filter, src, dst, demand]
  have hm := (saturated_auxiliary_arcs src dst _ _ demand (hf.1.trans hf.2.1)
    (by norm_num [demand, Fintype.sum_bool])).2.1.mp ⟨_, hf⟩
  have hr : demand - (incidenceMatrix src dst).mulVec (fun _ => -3) =
      fun v => if v then 1 else -1 := by
    funext v
    cases v <;> norm_num [incidence_mulVec, Finset.sum_filter, src, dst, demand]
  have hc : (fun _ : Unit => (-1 : ℝ)) - (fun _ => -3) = fun _ => 2 := by
    funext e
    norm_num
  rw [hr, hc] at hm
  simpa [Finset.sum_filter, Fintype.sum_bool, not_lt_of_ge (zero_le_one : (0 : ℝ) ≤ 1)] using hm

-- With no vertices or arcs, the zero flow attains the required value.
example : IsGreatest {z : ℝ | ∃ F, IsArcFeasible (auxTail (id : Empty → Empty)) (auxHead id)
    (auxCapacity 0 0) (inr false) (inr true) F ∧ z = ∑ v, F (inr (inl v))} 0 := by
  have h := (saturated_auxiliary_arcs (id : Empty → Empty) id 0 0 0 le_rfl (by simp)).2.1
  simpa using h.mp ⟨0, le_rfl, le_rfl, by simp⟩

end MathlibExtTest.Combinatorics.Graph.SupplyFlowTest
