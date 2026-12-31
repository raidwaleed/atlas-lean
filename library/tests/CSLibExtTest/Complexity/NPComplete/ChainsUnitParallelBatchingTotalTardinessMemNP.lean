/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.ChainsUnitParallelBatchingTotalTardinessMemNP

/-! # Tests for the batching certificate -/

namespace MetaMathlibExt.Complexity.NPComplete.ChainsUnitParallelBatchingTotalTardiness

open MetaMathlibExt.BitstringEncoding (bitEncode)

example : chainsUnitParallelBatchingTotalTardinessDec ∈ Cslib.Complexity.NP :=
  chainsUnitParallelBatchingTotalTardiness_mem_NP

-- Two jobs share the first batch. The third follows job zero and is one unit late.
private abbrev jobs : Instance := ((([(1, 1, 1), (1, 1, 1), (1, 1, 1)], 1), [(0, 2)]), 2)

private theorem accepts : check jobs [0, 0, 1] = true := by decide

example : chainsUnitParallelBatchingTotalTardinessDec (bitEncode jobs) = true := by
  simpa [chainsUnitParallelBatchingTotalTardinessDec] using sound accepts

-- Three jobs do not fit in a batch of two, even without a precedence edge.
example : check ((jobs.1.1, []), 2) [0, 0, 0] = false := by decide

-- The third job cannot start with job zero, although the total tardiness is at most one.
example : check jobs [0, 1, 0] = false := by decide

-- A third job two units late exceeds the bound.
example : check jobs [0, 0, 2] = false := by decide

-- Two jobs one unit late each exceed the bound together.
example : check jobs [0, 1, 1] = false := by decide

-- Every job needs a start time.
example : check jobs [0, 0] = false := by decide

-- The precedence list must include transitive pairs and must not fork.
example : chains [(0, 1), (1, 2), (0, 2)] [0, 1, 2] = true ∧
    chains [(0, 1), (1, 2)] [0, 1, 2] = false ∧ chains [(0, 1), (0, 2)] [0, 1, 2] = false := by
  decide

end MetaMathlibExt.Complexity.NPComplete.ChainsUnitParallelBatchingTotalTardiness
