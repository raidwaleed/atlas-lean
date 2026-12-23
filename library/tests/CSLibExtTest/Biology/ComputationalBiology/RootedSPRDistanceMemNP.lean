/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Biology.ComputationalBiology.RootedSPRDistanceMemNP

/-!
# Tests for the rooted subtree prune and regraft verifier
-/

namespace WantedExt.Biology.ComputationalBiology.RootedSPRAgreementForestWanted

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.TBRDistance

-- The same six vertices with two labellings, displaying 01|23 and 02|13 respectively.
private def quartet (leaves : List ℕ) : TreeData :=
  (6, [(0, 4), (1, 4), (4, 5), (2, 5), (3, 5)], leaves)

private def leftTree := quartet [0, 1, 2, 3]
private def rightTree := quartet [0, 2, 1, 3]

private def matrix : Table :=
  let rows : List (List ℕ) := [[0, 2, 3, 3, 1, 2], [2, 0, 3, 3, 1, 2], [3, 3, 0, 2, 2, 1],
    [3, 3, 2, 0, 2, 1], [1, 1, 2, 2, 0, 1], [2, 2, 1, 1, 1, 0]]
  rows.zipIdx.flatMap fun r => r.1.zipIdx.map fun d => (r.2, d.2, d.1)

private def input (t : TreeData) (k : ℕ) : RSPRDistanceInstance := (3, leftTree, t, k)

private def witness (steps : List State) : Cert := (matrix, matrix, steps)

#guard checkPair (input leftTree 0, witness [])
#guard !checkPair (input rightTree 0, witness [])
#guard checkPair (input rightTree 1, witness [(rightTree, matrix)])
#guard !checkPair (input rightTree 0, witness [(rightTree, matrix)])
#guard !checkPair (input rightTree 1, witness [(rightTree, matrix.tail)])
#guard !checkPair (input (quartet [0, 0, 1, 3]) 1, witness [(rightTree, matrix)])

example (w : List Bool) : verify ([], w) = false := by
  simp [Bool.eq_false_iff, verify_iff, show bitDecode (α := RSPRDistanceInstance) [] = none by rfl]

example (x : List Bool) : verify (x, []) = false := by
  simp [Bool.eq_false_iff, verify_iff, show bitDecode (α := Cert) [] = none by rfl]

example : rsprDistanceDec ∈ Cslib.Complexity.NP := rsprDistance_mem_NP

end WantedExt.Biology.ComputationalBiology.RootedSPRAgreementForestWanted
