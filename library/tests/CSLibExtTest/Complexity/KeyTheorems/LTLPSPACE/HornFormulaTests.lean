/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.KeyTheorems.LTLPSPACE.HornFormula

/-! Tests for the formulas of rule systems: a fact which holds at time zero spreads to the next
fact, one step later, and this fact implies a third one at the same time. -/

namespace CSLibExtTest.Complexity.KeyTheorems.LTLPSPACEComplete

open MetaMathlibExt.Complexity.KeyTheorems.LTLPSPACEComplete
open Cslib.LTL

private def rules : List Rule := [([[0]], (true, [1])), ([[1]], (false, [2]))]

-- The third fact holds at time one in every model, so it cannot be forbidden.
example : ¬ Satisfiable (fun (s : Set ℕ) a => a ∈ s) (hornFormula ([[0]], (rules, [2]))) := by
  rw [satisfiable_hornFormula]
  rintro ⟨N, h₀, h⟩
  have h₁ : [1] ∈ N 1 := (h 0).1 ([[0]], (true, [1])) (by simp [rules]) (by simpa using h₀)
  have h₂ : [2] ∈ N 1 := (h 1).1 ([[1]], (false, [2])) (by simp [rules]) (by simpa using h₁)
  exact (h 1).2 h₂

-- No rule implies the fact `[3]`.
example : Satisfiable (fun (s : Set ℕ) a => a ∈ s) (hornFormula ([[0]], (rules, [3]))) := by
  rw [satisfiable_hornFormula]
  refine ⟨fun _ => {[0], [1], [2]}, by simp, fun t => ⟨fun r hr _ => ?_, by simp⟩⟩
  simp only [rules, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl <;> simp

end CSLibExtTest.Complexity.KeyTheorems.LTLPSPACEComplete
