/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all CSLibExt.Complexity.NPComplete.BipartiteLineGraphHamiltonianPathMemNP
meta import CSLibExt.Complexity.NPComplete.BanksWinnerMemNP
meta import MathlibExt.Computability.BinaryNatEncoding

/-!
# Certificates for HAMILTONIAN PATH on line graphs of bipartite graphs
-/

namespace MetaMathlibExt.Complexity.NPComplete.BipartiteLineGraphHamiltonianPath

open BitstringEncoding

example : bipartiteLineGraphHamiltonianPathDec ∈ Cslib.Complexity.NP :=
  bipartiteLineGraphHamiltonianPath_mem_NP

private def path := bitEncode (3, [(1, 0), (1, 2)])

private def certificate (order : List ℕ) := bitEncode (order, [0, 0, 1], [0, 1, 1])

-- No closing edge is needed, and either orientation of an input edge is accepted.
#guard verify (path, certificate [2, 1, 0])
#guard verify (path, certificate [0, 1, 2])

-- A singleton and a single edge both have paths, but the empty instance is malformed.
#guard verify (bitEncode (1, ([] : List (ℕ × ℕ))), bitEncode ([0], [0], [0]))
#guard verify (bitEncode (2, [(0, 1)]), bitEncode ([0, 1], [0, 0], [0, 1]))
#guard !verify (bitEncode (0, ([] : List (ℕ × ℕ))), bitEncode (([], [], []) :
  List ℕ × List ℕ × List ℕ))

-- Missing intermediate edge, repeated vertex, and out-of-range sentinel in the path.
#guard !verify (path, certificate [1, 0, 2])
#guard !verify (path, certificate [0, 1, 0])
#guard !verify (path, certificate [0, 3, 2])

-- A spurious edge and a repeated label pair both invalidate the proposed root.
#guard !verify (path, bitEncode ([0, 1, 2], [0, 0, 0], [0, 1, 2]))
#guard !verify (path, bitEncode ([0, 1, 2], [0, 0, 0], [0, 1, 1]))

-- Reversed duplicate, loop, undecodable input, and missing certificate.
#guard !verify (bitEncode (3, [(0, 1), (1, 2), (1, 0)]), certificate [0, 1, 2])
#guard !verify (bitEncode (3, [(0, 1), (1, 2), (1, 1)]), certificate [0, 1, 2])
#guard !verify ([], certificate [0, 1, 2])
#guard !verify (path, [])

end MetaMathlibExt.Complexity.NPComplete.BipartiteLineGraphHamiltonianPath
