/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.HamiltonianCircuitGirthNineMemNP
meta import CSLibExt.Complexity.NPComplete.HamiltonianPathBetweenTwoPointsMemNP
meta import CSLibExt.Complexity.NPComplete.ThreeColorabilityGirthNineMemNP

/-! # Certificate tests for HAMILTONIAN CIRCUIT on graphs of girth at least 9 -/

namespace CSLibExtTest.Complexity.NPComplete.HamiltonianCircuitGirthNineMemNP

open MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitGirthNine
open MetaMathlibExt.Complexity.NPComplete.HamiltonianCycleUndirected
  (HamiltonianCycleUndirectedInstance)

private def pathEdges (n : ℕ) : List (ℕ × ℕ) := (List.range (n - 1)).map fun j => (j, j + 1)

private def cycle (n : ℕ) : HamiltonianCycleUndirectedInstance :=
  (n, pathEdges n ++ [(0, n - 1)])

private def certificate (n : ℕ) : Certificate := ((0, n - 1), List.range n, List.range n)

-- The edge closing the path is listed with the same endpoint order as the certificate.
#guard check (cycle 9, certificate 9)

-- The same type of certificate describes a circuit, but its graph has a short cycle.
#guard !check (cycle 8, certificate 8)

-- An acyclic graph passes the girth check, but a spanning path alone does not close.
#guard !check ((9, pathEdges 9), certificate 9)

-- Adding the reverse of a listed edge makes the instance malformed.
#guard !check ((9, (cycle 9).2 ++ [(1, 0)]), certificate 9)

#print axioms hamiltonianCircuitGirthNine_mem_NP

end CSLibExtTest.Complexity.NPComplete.HamiltonianCircuitGirthNineMemNP
