/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.CircleGraphHamiltonianCircuitMemNP

/-!
# Certificate tests for HAMILTONIAN CIRCUIT on circle graphs

The verifier's test runs on decoded instances and certificates. Three pairwise crossing chords form
a triangle: the test accepts its vertices in the orders `0, 1, 2` and `2, 1, 0`, and rejects a list
that repeats a vertex and a list that misses one. It rejects the order `0, 1, 2` on three disjoint
chords, which form no edge, and on three chords whose first and last do not cross, and the list
`0, 1` on two crossing chords, which are too few. Four chords whose consecutive pairs cross form a
4-cycle: the test accepts it, and rejects it once two non-consecutive chords share an endpoint.
-/

namespace CSLibExtTest.Complexity.NPComplete.CircleGraphHamiltonianCircuitMemNP

open MetaMathlibExt Complexity.NPComplete CircleGraphHamiltonianCircuit

private def triangle : CircleGraphHamiltonianCircuitInstance := [(0, 3), (1, 4), (2, 5)]

example : check (triangle, [0, 1, 2]) = true := by decide +kernel
example : check (triangle, [2, 1, 0]) = true := by decide +kernel
example : check (triangle, [0, 1, 1]) = false := by decide +kernel
example : check (triangle, [0, 1]) = false := by decide +kernel

private def apart : CircleGraphHamiltonianCircuitInstance := [(0, 1), (2, 3), (4, 5)]

example : check (apart, [0, 1, 2]) = false := by decide +kernel

private def path : CircleGraphHamiltonianCircuitInstance := [(0, 2), (1, 4), (3, 5)]

example : check (path, [0, 1, 2]) = false := by decide +kernel

private def pair : CircleGraphHamiltonianCircuitInstance := [(0, 2), (1, 3)]

example : check (pair, [0, 1]) = false := by decide +kernel

private def square : CircleGraphHamiltonianCircuitInstance := [(1, 5), (3, 7), (6, 9), (4, 8)]

private def squareShared : CircleGraphHamiltonianCircuitInstance :=
  [(1, 5), (3, 7), (5, 9), (4, 8)]

example : check (square, [0, 1, 2, 3]) = true := by decide +kernel
example : check (squareShared, [0, 1, 2, 3]) = false := by decide +kernel

end CSLibExtTest.Complexity.NPComplete.CircleGraphHamiltonianCircuitMemNP
