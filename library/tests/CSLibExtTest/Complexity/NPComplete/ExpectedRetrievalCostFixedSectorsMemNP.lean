/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.ExpectedRetrievalCostFixedSectorsMemNP

namespace MetaMathlibExt.Complexity.NPComplete.ExpectedRetrievalCostFixedSectors

open MetaMathlibExt.BitstringEncoding

example : expectedRetrievalCostFixedSectorsDec 2 ∈ Cslib.Complexity.NP :=
  expectedRetrievalCostFixedSectors_mem_NP 2 le_rfl

-- Two different encodings of a half give equality at the rational bound.
example : check 2 (([(1, 2), (2, 4)], (1, 2)), [0, 1]) = true := by decide +kernel

-- The same assignment fails below the threshold.
example : check 2 (([(1, 2), (2, 4)], (1, 3)), [0, 1]) = false := by decide +kernel

-- A record with mass zero still occupies a sector.
example : check 2 (([(1, 1), (0, 3)], (1, 1)), [0, 1]) = true := by decide +kernel

-- An out-of-range label defaults to zero, leaving the second sector empty.
example : check 2 (([(1, 1), (0, 3)], (1, 1)), [0, 2]) = false := by decide +kernel

-- Zero denominators and truncated inputs are rejected.
example : check 2 (([(1, 1), (0, 0)], (1, 1)), [0, 1]) = false := by decide +kernel

example : (bitDecode (delimit [true] ++ [])).elim false (check 2) = false := by decide

end MetaMathlibExt.Complexity.NPComplete.ExpectedRetrievalCostFixedSectors
