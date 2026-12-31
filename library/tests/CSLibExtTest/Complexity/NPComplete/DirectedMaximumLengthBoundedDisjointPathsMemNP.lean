/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all CSLibExt.Complexity.NPComplete.DirectedMaximumLengthBoundedDisjointPathsMemNP

/-!
# Tests for certificates of length-bounded directed paths

The empty row represents the direct path, not a missing path. Distinct rows must not
share internal vertices. Equality of vertices and arcs is by value rather than encoding.
-/

namespace CSLibExtTest.Complexity.NPComplete.DirectedMaximumLengthBoundedDisjointPathsMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.DirectedMaximumLengthBoundedDisjointPaths

private def graph (k : ℕ) : DirectedMaximumLengthBoundedDisjointPathsInstance :=
  (4, [(0, 3), (0, 1), (1, 3), (1, 2), (2, 3)], 0, 3, 2, k)

private def accepts (k : ℕ) (paths : List (List ℕ)) := check (graph k, paths)

example : accepts 2 [[], [1]] = true := by decide +kernel
example : accepts 1 [[], [1]] = false := by decide +kernel
example : accepts 2 [[], []] = false := by decide +kernel
example : accepts 3 [[1], [1, 2]] = false := by decide +kernel
example : accepts 2 [[1]] = false := by decide +kernel
example : accepts 2 [[], [2]] = false := by decide +kernel

-- Two codes for vertex 2 give two spellings of the same arc from 0.
example : (bitDecode (α := List (ℕ × ℕ))
    (delimit (delimit [] ++ [false]) ++ delimit (delimit [] ++ [false, true]))).map
    (fun E => check ((3, E, 0, 2, 1, 1), [[]])) = some false := by decide +kernel

-- The shared verifier decodes the pair before running the typed check.
private def verify (x w : List Bool) := (bitDecode (delimit x ++ w)).elim false check

example : verify (bitEncode ((3, [(0, 2)], 0, 2, 1, 1) : Input))
    (bitEncode ([[]] : List (List ℕ))) = true := by decide +kernel
example : verify [true] [] = false := by decide +kernel
example : verify (bitEncode (graph 2)) [true] = false := by decide +kernel

end CSLibExtTest.Complexity.NPComplete.DirectedMaximumLengthBoundedDisjointPathsMemNP
