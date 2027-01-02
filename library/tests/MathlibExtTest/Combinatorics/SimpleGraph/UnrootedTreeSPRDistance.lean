/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SimpleGraph.UnrootedTreeSPRDistance
import MathlibExtTest.Combinatorics.Enumerative.UnrootedBinaryTreeCount

/-!
# Tests for the SPR distance between unrooted binary phylogenetic trees
-/

open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount
open MathlibExtTest.Biology.Phylogenetics.UnrootedTreeCount renaming star → starTree

-- A tree is at SPR distance `0` from itself.
example : starTree.sprEdist starTree = 0 :=
  UnrootedBinaryTree.sprEdist_eq_zero_iff.2 ⟨SimpleGraph.Iso.refl, fun _ => rfl⟩

-- The distance is finite as soon as one sequence of moves exists, here the empty one.
example : starTree.sprEdist starTree ≠ ⊤ :=
  UnrootedBinaryTree.sprEdist_ne_top_iff.2
    ⟨0, fun _ => starTree, rfl, ⟨SimpleGraph.Iso.refl, fun _ => rfl⟩, fun i => i.elim0⟩

-- Isomorphic trees, and only those, are at distance zero, for every pair.
example {X : Type} (T T' : UnrootedBinaryTree X) (h : T.sprEdist T' = 0) : T.Iso T' :=
  UnrootedBinaryTree.sprEdist_eq_zero_iff.1 h
