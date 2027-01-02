/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.HamiltonianCircuitLocallyConnectedMemNP

/-!
# Certificate tests for HAMILTONIAN CIRCUIT on locally connected graphs
-/

namespace MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitLocallyConnected

private def triangle : List (ℕ × ℕ) := [(0, 1), (1, 2), (2, 0)]
private def square : List (ℕ × ℕ) := [(0, 1), (1, 2), (2, 3), (3, 0)]

-- In each neighbourhood of the triangle the lower-numbered neighbour can be the root.
private def table : List (List ℕ) := List.replicate 3 [0, 1, 2]

-- Edge (2, 0) closes the path. Edge (0, 1) has the wrong endpoints, and index 3 is out of range.
example : check (3, triangle) (2, [2, 1, 0], table) = true := by decide +kernel
example : check (3, triangle) (0, [2, 1, 0], table) = false := by decide +kernel
example : check (3, triangle) (3, [2, 1, 0], table) = false := by decide +kernel

-- Equal ranks do not witness descent, even on a locally connected graph.
example : check (3, triangle) (2, [2, 1, 0], []) = false := by decide +kernel

private def table4 : List (List ℕ) := List.replicate 4 [0, 1, 2, 3]

-- The diagonal connects the square's neighbourhoods but does not supply the step (3, 1).
example : check (4, square) (3, [3, 2, 1, 0], table4) = false := by decide +kernel
example : check (4, square ++ [(0, 2)]) (3, [3, 2, 1, 0], table4) = true := by decide +kernel
example : check (4, square ++ [(0, 2)]) (3, [3, 1, 2, 0], table4) = false := by decide +kernel

example : hamiltonianCircuitLocallyConnectedDec [] = false := by rfl

end MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitLocallyConnected
