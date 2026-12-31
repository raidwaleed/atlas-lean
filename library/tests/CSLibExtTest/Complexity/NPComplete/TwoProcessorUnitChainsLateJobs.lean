/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.TwoProcessorUnitChainsLateJobs
import CSLibExt.Complexity.NPComplete.TwoProcessorUnitChainsLateJobsMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness
import CSLibExt.Computability.Complexity.DenseToBinary

/-! # Tests for the reduction from SAT to two machines with unit chains and late jobs -/

namespace CSLibExtTest.Complexity.NPComplete.TwoProcessorUnitChainsLateJobs

open Cslib.Complexity Cslib.CookLevin
open MetaMathlibExt.Complexity.NPComplete.TwoProcessorUnitChainsLateJobs

-- Membership in NP and the reduction concern the same decision problem.
example : NPComplete twoProcessorUnitChainsLateJobsDec :=
  NPComplete.mk twoProcessorUnitChainsLateJobs_mem_NP
    (NPHard.of_polyManyOneRed CookLevin.Hardness.satDec_npHard
      satDec_polyManyOneRed_twoProcessorUnitChainsLateJobs)

-- One polynomial-time map sends the satisfiable formulas, and no other formula, to
-- yes-instances, and sends a string that encodes no formula to a no-instance.
private theorem exists_map : ∃ f : List Bool → List Bool, IsPolyTime f ∧
    (∀ φ, twoProcessorUnitChainsLateJobsDec (f (encodeCNF φ)) = true ↔ CNFSat φ) ∧
    twoProcessorUnitChainsLateJobsDec (f []) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_twoProcessorUnitChainsLateJobs
  refine ⟨f, hf, fun φ => ?_, ?_⟩
  · rw [← h, DenseSAT.ToBinary.satDec_encodeCNF]
  · rw [← h, DenseSAT.ToBinary.satDec_of_decodeCNF_eq_none (by decide)]

-- The formula `(x ∨ ¬y) ∧ y` is satisfiable; the empty clause and `x ∧ ¬x` are not.
example : ∃ f : List Bool → List Bool, IsPolyTime f ∧
    twoProcessorUnitChainsLateJobsDec
      (f (encodeCNF [[(0, true), (1, false)], [(1, true)]])) = true ∧
    twoProcessorUnitChainsLateJobsDec (f (encodeCNF [[]])) = false ∧
    twoProcessorUnitChainsLateJobsDec
      (f (encodeCNF [[(0, true)], [(0, false)]])) = false := by
  obtain ⟨f, hf, h, -⟩ := exists_map
  refine ⟨f, hf, (h _).2 ⟨fun _ => true, by simp⟩, ?_, ?_⟩ <;>
    rw [Bool.eq_false_iff, ne_eq, h]
  · rintro ⟨v, hv⟩
    simpa using hv [] (by simp)
  · rintro ⟨v, hv⟩
    simp at hv

end CSLibExtTest.Complexity.NPComplete.TwoProcessorUnitChainsLateJobs
