/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.PancakeFlippingBinaryStringsMemNP
meta import MathlibExt.Computability.PancakeFlipping

/-!
# Tests for binary prefix reversal certificates
-/

namespace CSLibExtTest.Complexity.NPComplete.PancakeFlippingBinaryStringsMemNP

open MetaMathlibExt.Complexity.NPComplete.PancakeFlippingBinaryStrings

-- Reverse the first two letters of 010, then all three of 100.
#guard check (([0, 1, 0], [0, 0, 1], 2), [2, 3])
#guard !check (([0, 1, 0], [0, 0, 1], 1), [2, 3])
#guard !check (([0, 1, 0], [1, 0, 0], 2), [2, 3])

-- The same flips do not give 010.
#guard !check (([0, 1, 0], [0, 1, 0], 2), [2, 3])

-- No flips, a zero budget, a missing symbol, and a nonbinary target.
#guard check (([0, 1], [0, 1], 2 ^ 40), [])
#guard !check (([0, 1], [0, 1], 0), [])
#guard !check (([1, 1], [1, 1], 2), [])
#guard !check (([0, 1], [0, 2], 2), [])

-- A nonbinary source, a flip longer than the word, and a forbidden length-zero flip.
#guard !check (([0, 1, 2], [0, 1, 2], 2), [])
#guard !check (([0, 1], [1, 0], 1), [3])
#guard !check (([0, 1], [0, 1], 1), [0])

end CSLibExtTest.Complexity.NPComplete.PancakeFlippingBinaryStringsMemNP
