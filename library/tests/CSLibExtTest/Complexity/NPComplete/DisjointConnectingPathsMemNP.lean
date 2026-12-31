/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.DisjointConnectingPathsMemNP

/-!
# Checks for the DISJOINT CONNECTING PATHS verifier
-/

namespace MetaMathlibExt.Complexity.NPComplete.DisjointConnectingPaths

open MetaMathlibExt.BitstringEncoding

-- The first path uses both orientations of listed edges. Vertex 2 is internal to it.
private abbrev fork : DisjointConnectingPathsInstance :=
  (5, [(2, 0), (2, 1), (3, 2), (2, 4), (3, 4)], [(0, 1), (3, 4)])

example : check fork [[0, 2, 1], [3, 4]] = true := by decide

-- Both walks connect their endpoints, but both use vertex 2.
example : check fork [[0, 2, 1], [3, 2, 4]] = false := by decide

-- The two encodings of vertex 2 give different frames for the same edge (0, 2).
private def shortEdge : List Bool := delimit (delimit [] ++ [false])

private def fullEdge : List Bool := delimit (bitEncode ((0, 2) : ℕ × ℕ))

example : shortEdge ≠ fullEdge ∧
    (bitDecode shortEdge).map (fun E => check (3, E, []) []) = some true ∧
    (bitDecode (shortEdge ++ fullEdge)).map (fun E => check (3, E, []) []) = some false := by
  decide

-- The instance lacks a terminating delimiter, even with a valid empty certificate.
example : (bitDecode (α := DisjointConnectingPathsInstance × List (List ℕ))
    (delimit [true] ++ [])).elim false (fun z => check z.1 z.2) = false := by decide

example : disjointConnectingPathsDec ∈ Cslib.Complexity.NP := disjointConnectingPaths_mem_NP

end MetaMathlibExt.Complexity.NPComplete.DisjointConnectingPaths
