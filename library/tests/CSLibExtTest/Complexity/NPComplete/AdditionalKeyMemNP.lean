/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.AdditionalKeyMemNP

/-!
# ADDITIONAL KEY verifier tests

The examples run the check on decoded instances. They exercise a dependency chain in reverse order,
a repeated attribute, minimality and known keys.
-/

namespace MetaMathlibExt.Complexity.NPComplete.AdditionalKey

example : additionalKeyDec ∈ Cslib.Complexity.NP := additionalKey_mem_NP

-- The first dependency only fires on a later round. Repeating 0 does not change the key.
private def chain : AdditionalKeyInstance := (3, [([1], [2]), ([0], [1])], [0, 2], [])

example : check (chain, [0, 0]) = true := by decide

-- The full scheme determines itself but is not minimal.
example : check (chain, [0, 2]) = false := by decide

-- A different listing of the same set is not a new key.
example : check ((2, [], [0, 1], [[1, 0]]), [0, 1]) = false := by decide

-- Without dependencies, the full scheme is a key.
example : check ((3, [], [2], []), [2]) = true := by decide

end MetaMathlibExt.Complexity.NPComplete.AdditionalKey
