/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all CSLibExt.Complexity.NPComplete.TwoDimensionalBandwidthMemNP

/-!
# Tests of the sparse grid placement verifier
-/

namespace CSLibExtTest.Complexity.NPComplete.TwoDimensionalBandwidthMemNP

open MetaMathlibExt.BitstringEncoding (bitDecode)
open MetaMathlibExt.Complexity.NPComplete.TwoDimensionalBandwidth (check twoDimensionalBandwidthDec)

-- Only the endpoints need records. A repeated vertex may have identical records.
example : check (10, [(1, 0)], 2) [(0, 1, 0), (1, 0, 1), (1, 0, 1)] = true := by decide
example : check (5, [], 0) [] = true := by decide

-- The sum, not the maximum, of the coordinate differences matters.
example : check (2, [(0, 1)], 1) [(0, 0, 0), (1, 1, 1)] = false := by decide
example : check (2, [(0, 1)], 1) [(0, 1, 0), (1, 0, 1)] = false := by decide

-- A collision, including one between nonadjacent vertices, two positions for the same vertex,
-- or a missing endpoint.
example : check (2, [(0, 1)], 1) [(0, 0, 0), (1, 0, 0)] = false := by decide
example : check (3, [(0, 1), (1, 2)], 1) [(0, 0, 0), (1, 1, 0), (2, 0, 0)] = false := by
  decide
example : check (2, [(0, 1)], 1) [(0, 0, 0), (1, 1, 0), (0, 1, 1)] = false := by decide
example : check (2, [(0, 1)], 1) [(0, 0, 0)] = false := by decide

-- Malformed edge list, undecodable input and undecodable certificate.
example : check (2, [(0, 1), (1, 0)], 1) [(0, 0, 0), (1, 1, 0)] = false := by decide
example : twoDimensionalBandwidthDec [] = false := rfl
example : bitDecode (α := List (ℕ × ℕ × ℕ)) [true] = none := rfl

end CSLibExtTest.Complexity.NPComplete.TwoDimensionalBandwidthMemNP
