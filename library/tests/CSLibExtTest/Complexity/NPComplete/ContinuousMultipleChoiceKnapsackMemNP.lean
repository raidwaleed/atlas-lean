/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.ContinuousMultipleChoiceKnapsackMemNP

namespace MetaMathlibExt.Complexity.NPComplete.ContinuousMultipleChoiceKnapsack

example : continuousMultipleChoiceKnapsackDec ∈ Cslib.Complexity.NP :=
  continuousMultipleChoiceKnapsack_mem_NP

-- One whole item and one third of an item larger than the capacity.
example : valid ([[(1, 4)], [(3, 6), (1, 1)]], 2, 6) (3, [(3, 12), (3, 6)]) := by decide

-- Overstating the value at the same weight fails the block check.
example : ¬validBlock 3 (3, 7) [(3, 6), (1, 1)] := by decide

-- Zero weight still requires a choice, and an unchosen malformed item invalidates its block.
example : ¬validBlock 1 (0, 0) [] ∧ ¬validBlock 1 (1, 1) [(1, 1), (0, 1)] := by decide

-- Zipping alone would miss an unmatched block or an extra certificate entry.
example : ¬valid ([[(1, 1)], [(1, 1)]], 1, 1) (1, [(1, 1)]) := by decide
example : ¬valid ([[(1, 1)]], 1, 1) (1, [(1, 1), (0, 0)]) := by decide

end MetaMathlibExt.Complexity.NPComplete.ContinuousMultipleChoiceKnapsack
