/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.MatrixCoverMemNP
meta import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Tests for the matrix cover check
-/

namespace CSLibExtTest.Complexity.NPComplete.MatrixCoverMemNP

open MetaMathlibExt.Complexity.NPComplete.MatrixCover

private def sample (K : ℕ × ℕ) : MatrixCoverInstance := (2, [[1, 2], [3, 4]], K)

-- Opposite signs give `1 - 2 - 3 + 4 = 0`; equal signs give `1 + 2 + 3 + 4 = 10`.
#guard check (sample (0, 0)) [0, 1]
#guard !check (sample (0, 0)) [0, 0]
#guard check (sample (10, 0)) [1, 1]
#guard !check (sample (9, 0)) [1, 1]

-- The bound `K = 0 - 1 = -1` is below both values.
#guard !check (sample (0, 1)) [1, 0]
#guard check (sample (1, 1)) [1, 0]

-- A sign other than `0` or `1`, or a certificate of the wrong length, is rejected.
#guard !check (sample (10, 0)) [0, 2]
#guard !check (sample (10, 0)) [0]
#guard !check (sample (10, 0)) [0, 0, 0]

-- A matrix that is not `n × n` is rejected.
#guard !check (2, [[1, 2], [3]], (10, 0)) [0, 0]
#guard !check (1, [[1, 2]], (10, 0)) [0]

-- The empty matrix has form `0`.
#guard check (0, [], (0, 0)) []
#guard !check (0, [], (0, 1)) []

end CSLibExtTest.Complexity.NPComplete.MatrixCoverMemNP
