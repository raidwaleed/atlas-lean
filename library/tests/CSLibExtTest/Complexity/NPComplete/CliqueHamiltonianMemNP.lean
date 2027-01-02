/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.CliqueHamiltonianMemNP

/-!
# Tests for the CLIQUE verifier on Hamiltonian graphs
-/

namespace CSLibExtTest.Complexity.NPComplete.CliqueHamiltonianMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.CliqueHamiltonian
open MetaMathlibExt.Complexity.NPComplete.GraphColoring (GraphColoringInstance)

example : cliqueHamiltonianDec ∈ Cslib.Complexity.NP := cliqueHamiltonian_mem_NP

private abbrev square : GraphColoringInstance := (4, [(0, 1), (1, 2), (2, 3), (3, 0)], 2)

-- The reverse tour and a clique using the closing edge.
example : check (square, [0, 3, 2, 1], [0, 3]) = true := by decide

-- The diagonal is missing, even though the tour passes.
example : check (square, [0, 1, 2, 3], [0, 2]) = false := by decide

-- A closed walk of the right length can miss a vertex.
example : check (square, [0, 1, 2, 1], [0, 1]) = false := by decide

-- Repeating an edge in reverse invalidates an otherwise successful certificate.
private abbrev repeated : GraphColoringInstance := (4, (1, 0) :: square.2.1, 2)

example : check (repeated, [0, 1, 2, 3], [0, 1]) = false := by decide

-- A spanning path need not close.
private abbrev path : GraphColoringInstance := (3, [(0, 1), (1, 2)], 2)

example : check (path, [0, 1, 2], [0, 1]) = false := by decide

-- Two distinct frames can both decode to vertex 2. They cannot count as a two-vertex clique.
example : vertices (bitEncode 4) (bitEncode 2)
    (delimit [false] ++ delimit [false, true]) = false := by decide

-- The same noncanonical payload is allowed in the input edge list.
example : edge (delimit (delimit [] ++ [false])) (bitEncode 2) (bitEncode 0) = true := by decide

-- Malformed input is rejected before the decoded check.
example : cliqueHamiltonianDec [true] = false := by rfl

end CSLibExtTest.Complexity.NPComplete.CliqueHamiltonianMemNP
