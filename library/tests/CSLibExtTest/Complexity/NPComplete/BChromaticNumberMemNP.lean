/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all CSLibExt.Complexity.NPComplete.BChromaticNumberMemNP

/-!
# Tests of the sparse b-colouring certificate
-/

namespace CSLibExtTest.Complexity.NPComplete.BChromaticNumberMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.BChromaticNumber

-- The empty graph can use no colours. A nonempty edgeless graph needs one representative.
example : check (0, [], 0) (0, [], []) = true := by decide
example : check (1, [], 0) (0, [], []) = false := by decide
example : check (1000000, [], 1) (1, [], [(0, 999999)]) = true := by decide
example : check (0, [], 1) (1, [], [(0, 0)]) = false := by decide

-- One edge witnesses both directions. The palette may exceed the threshold.
example : check (3, [(1, 0)], 1) (2, [(0, 1)], [(0, 1), (1, 0)]) = true := by decide

-- An isolated vertex cannot stand in for the first representative.
example : check (3, [(1, 0)], 2) (2, [(0, 1)], [(0, 2), (1, 0)]) = false := by decide

-- Repeating a colour cannot hide the absence of another class.
example : check (2, [(0, 1)], 2) (2, [(0, 1)], [(0, 0), (0, 0)]) = false := by decide

-- A proper three-colouring of a path need not be a b-colouring.
example : check (3, [(0, 1), (1, 2)], 3)
    (3, [(0, 1), (1, 2)], [(0, 0), (1, 1), (2, 2)]) = false := by decide

-- The shared verifier rejects an undecodable instance regardless of the certificate.
example (w : List Bool) :
    (bitDecode (α := BChromaticNumberInstance × Certificate) (delimit [true] ++ w)).elim
      false (fun z => check z.1 z.2) = false := by rfl

-- The decoded check rejects a reversed duplicate edge.
example : check (2, [(0, 1), (1, 0)], 2)
    (2, [(0, 1), (1, 0)], [(0, 0), (1, 1)]) = false := by decide

end CSLibExtTest.Complexity.NPComplete.BChromaticNumberMemNP
