/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.TwoProcessorOpenShopChainsMemNP

/-!
# Two-processor open-shop certificate tests

Zero durations allow starts at the deadline and empty intervals within another task, but do
not relax the machine injectivity or acyclicity requirements.
-/

namespace MetaMathlibExt.Complexity.NPComplete.TwoProcessorOpenShopChains

private def shop (es : List (ℕ × ℕ)) : TwoProcessorOpenShopChainsInstance :=
  ((2, [[2, 0], [0, 0]], 2), es)

private def times : List Row := [((0, 2), (1, 1)), ((2, 2), (2, 2))]

example : Checks (shop [(0, 1)]) times := by decide

-- Equal starts on the second machine fail, even though both tasks there have length zero.
example : ¬ Checks (shop []) [((0, 2), (1, 1)), ((2, 2), (1, 1))] := by decide

-- The all-zero job meets its own finish inequalities, but cannot precede itself.
example : ¬ Checks (shop [(1, 1)]) times := by decide

example : ¬ Checks (shop [(0, 1), (0, 1)]) times := by decide

example : twoProcessorOpenShopChainsDec [true] = false := rfl

example : twoProcessorOpenShopChainsDec ∈ Cslib.Complexity.NP := twoProcessorOpenShopChains_mem_NP

end MetaMathlibExt.Complexity.NPComplete.TwoProcessorOpenShopChains
