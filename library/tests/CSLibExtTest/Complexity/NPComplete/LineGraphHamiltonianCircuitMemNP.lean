/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.LineGraphHamiltonianCircuitMemNP

/-!
# Tests for the line graph Hamiltonian circuit verifier

On the 4-cycle, check both tour directions with labels from a root 4-cycle, then vary the
edge list, labels or tour. Test a malformed encoding of the label list separately.
-/

namespace MetaMathlibExt.Complexity.NPComplete.LineGraphHamiltonianCircuit

open MetaMathlibExt.BitstringEncoding

example : lineGraphHamiltonianCircuitDec ∈ Cslib.Complexity.NP :=
  lineGraphHamiltonianCircuit_mem_NP

-- The 4-cycle `0 – 1 – 2 – 3 – 0`.
private abbrev square : HamiltonianCycleUndirected.HamiltonianCycleUndirectedInstance :=
  (4, [(0, 1), (1, 2), (2, 3), (3, 0)])

private abbrev tour : List ℕ := [0, 1, 2, 3, 0]

-- The edges `{0, 1}`, `{1, 2}`, `{2, 3}`, `{0, 3}` of a root 4-cycle label the vertices.
private abbrev labels : List (ℕ × ℕ) := [(0, 1), (1, 2), (2, 3), (0, 3)]

example : check (square, tour, labels) = true := by decide
example : check (square, [0, 3, 2, 1, 0], labels) = true := by decide

-- Listing an edge in both directions makes the instance malformed.
example : check ((4, (1, 0) :: square.2), tour, labels) = false := by decide

-- Vertices `0` and `2` are not adjacent, but their labels share `1`.
example : check (square, tour, [(0, 1), (1, 2), (1, 3), (0, 3)]) = false := by decide

-- Vertices `0` and `1` are adjacent, but their labels share nothing.
example : check (square, tour, [(0, 1), (2, 3), (1, 2), (0, 3)]) = false := by decide

-- Two vertices with the same label.
example : check (square, tour, [(0, 1), (1, 2), (0, 1), (0, 3)]) = false := by decide

-- A label listed in decreasing order, all meetings otherwise right.
example : check (square, tour, [(1, 0), (1, 2), (2, 3), (0, 3)]) = false := by decide

-- Too few labels.
example : check (square, tour, [(0, 1), (1, 2), (2, 3)]) = false := by decide

-- A string that does not decode.
example : bitDecode (α := List (ℕ × ℕ)) [true] = none := by decide

-- A closed walk repeating a vertex, a tour using a non-edge and a walk that does not close.
example : check (square, [0, 1, 2, 1, 0], labels) = false := by decide
example : check (square, [0, 2, 1, 3, 0], labels) = false := by decide
example : check (square, [2, 1, 2, 3, 0], labels) = false := by decide

end MetaMathlibExt.Complexity.NPComplete.LineGraphHamiltonianCircuit
