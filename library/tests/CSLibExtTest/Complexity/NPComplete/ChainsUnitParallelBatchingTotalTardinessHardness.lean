/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.ChainsUnitParallelBatchingTotalTardinessHardness
import CSLibExt.Complexity.NPComplete.ChainsUnitParallelBatchingTotalTardinessMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness
import CSLibExt.Computability.Complexity.DenseToBinary

/-! # Tests for the reduction from SAT to parallel batching with chains and total tardiness -/

namespace MetaMathlibExt.Complexity.NPComplete.ChainsUnitParallelBatchingTotalTardiness

open Cslib.Complexity Cslib.CookLevin

-- The reduction goes from SAT to the batching problem.
example : PolyManyOneRed satDec chainsUnitParallelBatchingTotalTardinessDec :=
  satDec_polyManyOneRed_chainsUnitParallelBatchingTotalTardiness

-- With membership in NP, it gives NP-completeness.
example : NPComplete chainsUnitParallelBatchingTotalTardinessDec :=
  .mk chainsUnitParallelBatchingTotalTardiness_mem_NP
    (.of_polyManyOneRed CookLevin.Hardness.satDec_npHard
      satDec_polyManyOneRed_chainsUnitParallelBatchingTotalTardiness)

-- One polynomial-time map decides satisfiability of every encoded formula through the batching
-- problem, and sends a bit string that encodes no formula to a no-instance.
example : ∃ f : List Bool → List Bool, IsPolyTime f ∧
    (∀ φ, chainsUnitParallelBatchingTotalTardinessDec (f (encodeCNF φ)) = true ↔ CNFSat φ) ∧
    chainsUnitParallelBatchingTotalTardinessDec (f [true]) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_chainsUnitParallelBatchingTotalTardiness
  exact ⟨f, hf, fun φ => by rw [← h, DenseSAT.ToBinary.satDec_encodeCNF],
    by rw [← h, DenseSAT.ToBinary.satDec_of_decodeCNF_eq_none rfl]⟩

end MetaMathlibExt.Complexity.NPComplete.ChainsUnitParallelBatchingTotalTardiness
