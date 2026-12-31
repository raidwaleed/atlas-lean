/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all CSLibExt.Complexity.NPComplete.BipartiteLineGraphHamiltonianCircuitMemNP

/-!
# Certificate tests for HAMILTONIAN CIRCUIT on line graphs of bipartite graphs
-/

namespace MetaMathlibExt.Complexity.NPComplete.BipartiteLineGraphHamiltonianCircuit

example : bipartiteLineGraphHamiltonianCircuitDec ∈ Cslib.Complexity.NP :=
  bipartiteLineGraphHamiltonianCircuit_mem_NP

-- The three edges of a star give a triangle, traversed here in reverse order.
example : check 3 [(0, 1), (1, 2), (2, 0)] [2, 1, 0] [(0, 0), (0, 1), (0, 2)] = true := by
  decide +kernel

-- A repeated label pair would identify two different vertices with the same root edge.
example : check 3 [(0, 1), (1, 2), (2, 0)] [2, 1, 0] [(0, 0), (0, 1), (0, 1)] = false := by
  decide +kernel

-- The labels realise the path, but the last edge of the tour does not close.
example : check 3 [(0, 1), (1, 2)] [0, 1, 2] [(0, 0), (0, 1), (1, 1)] = false := by
  decide +kernel

-- A reversed duplicate edge is malformed even when the underlying graph is a triangle.
example : check 3 [(0, 1), (1, 2), (2, 0), (0, 2)] [0, 1, 2] [(0, 0), (0, 1), (0, 2)] =
    false := by decide +kernel

-- A walk around one edge twice is not a tour of all four vertices.
example : check 4 [(0, 1), (1, 2), (2, 3), (3, 0)] [0, 1, 0, 1]
    [(0, 0), (0, 1), (1, 1), (1, 0)] = false := by decide +kernel

example : bipartiteLineGraphHamiltonianCircuitDec [] = false := by rfl

end MetaMathlibExt.Complexity.NPComplete.BipartiteLineGraphHamiltonianCircuit
