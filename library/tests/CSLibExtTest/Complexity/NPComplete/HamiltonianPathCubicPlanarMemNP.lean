/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all CSLibExt.Complexity.NPComplete.HamiltonianPathCubicPlanarMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.HamiltonianPathCubicPlanar
open MetaMathlibExt.Complexity.NPComplete.HamiltonianPathUndirected

namespace CSLibExtTest.Complexity.NPComplete.HamiltonianPathCubicPlanarMemNP

-- The path and both rank tables together certify the complete graph on four vertices.
private abbrev four : HamiltonianPathUndirectedInstance :=
  (4, [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)])

private theorem check_four : check (four, [0, 1, 2, 3], [0, 1, 2, 3], [0, 3, 2, 1]) = true := by
  decide

example : hamiltonianPathCubicPlanarDec (bitEncode four) = true := by
  simpa [hamiltonianPathCubicPlanarDec] using sound check_four

-- The very same graph and path fail with left-to-right insertion: 02 hides 1 from 3.
example : drawing four.2 [0, 1, 2, 3] [0, 1, 2, 3] [0, 1, 2, 3] = false := by decide

example : check (four, [0, 1, 2, 3], [0, 1, 2, 3], [0, 1, 2, 3]) = false := by decide

-- A path need not return to its starting vertex; both orientations of an edge count.
private def pathInput : ℕ × List (ℕ × ℕ) := (3, [(1, 0), (1, 2)])

example : chain pathInput.2 [0, 1, 2] = true := by decide

example : chain pathInput.2 [1, 0, 2] = false := by decide

-- A missing rank defaults to zero and collides with an actual zero rank.
example : drawing [] [0] [0, 1] [0, 1] = false := by decide

-- An empty instance is malformed, and an undecodable bit string is a no-instance.
example : check ((0, []), [], [], []) = false := by decide

example : hamiltonianPathCubicPlanarDec [] = false := by
  simp [hamiltonianPathCubicPlanarDec,
    show bitDecode (α := HamiltonianPathUndirectedInstance) [] = none from rfl]

end CSLibExtTest.Complexity.NPComplete.HamiltonianPathCubicPlanarMemNP
