/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.KidneyExchangeMemNP

/-!
# Tests for the KIDNEY EXCHANGE verifier
-/

namespace MetaMathlibExt.Complexity.NPComplete.KidneyExchange

open MetaMathlibExt BitstringEncoding

example : kidneyExchangeDec ∈ Cslib.Complexity.NP := kidneyExchange_mem_NP

-- No arcs are needed on an empty vertex set.
example : Valid (0, [], 3) ([], []) := by decide

private def triangle : List (ℕ × ℕ) := [(0, 1), (1, 2), (2, 0)]

private def triangleCert : Certificate := (triangle, [[1, 2], [2, 0], [0, 1]])

-- The first returns use exactly the allowed three steps.
example : Valid (3, triangle, 3) triangleCert := by decide

-- Twice around is still a walk but exceeds the length bound.
example : ¬ Valid (3, triangle, 3) (triangle, [[1, 2, 0, 1, 2], [2, 0], [0, 1]]) := by decide

-- Two different encodings of the same arc (0, 2) must not pass the distinctness check.
example : (bitDecode (α := List (ℕ × ℕ)) (delimit (delimit [] ++ [false]) ++
    delimit (delimit [] ++ [false, true]))).map (fun es =>
      decide (Valid (3, es ++ triangle, 3) triangleCert)) = some false := by decide

-- The same tail can occur in the input but not twice in the selected arcs.
example :
    let es : List (ℕ × ℕ) := [(0, 1), (0, 2)]
    let i : KidneyExchangeInstance := (3, es ++ [(1, 2), (2, 0), (1, 0)], 3)
    Valid i triangleCert ∧ ¬ Valid i (es ++ [(1, 0)], [[1], [1], [0]]) := by decide

end MetaMathlibExt.Complexity.NPComplete.KidneyExchange
