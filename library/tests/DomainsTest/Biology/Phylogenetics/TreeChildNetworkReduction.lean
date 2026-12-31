/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.TreeChildNetworkReduction
public import DomainsTest.Biology.Phylogenetics.TreeChildNetworkGeneration

/-!
# Tests of the inverse and the unique-generation bijections

The marked arc tables distinguish all four cases. The four-leaf example also exercises
reconstruction and preservation of normality without assuming its generation history.

Source: [ATLAS, *Unique generation of tree-child and normal networks by leaf and reticulation
insertion* (tree-child and normal generation)][atlasTreeChildGeneration].
-/

namespace DomainsTest.Biology.Phylogenetics.TreeChildNetworkReduction

open Domains.Biology.Phylogenetics.TreeChildNetworkReduction
open Domains.Biology.Phylogenetics.TreeChildNetworkGeneration
open WantedExt.Biology.TreeChildNetworkGrowthWanted

-- A leaf fork splits (0,1); a single-edge move has adjacent parents 2 and 3.
example : (2, 5) ∈ (Move.fork 0 1 2).arcs (5 : ℕ) ∧
    (2, 3) ∈ (Move.one 0 1 2 3 4 false).arcs (5 : ℕ) ∧
    (4, 5) ∈ (Move.one 0 1 2 3 4 false).arcs (5 : ℕ) ∧
    (3, 5) ∈ (Move.one 0 1 2 3 4 true).arcs (5 : ℕ) ∧
    (4, 1) ∈ (Move.one 0 1 2 3 4 true).arcs (5 : ℕ) := by
  simp [Move.arcs]

-- Code the old vertices of the roadmap tree by 0,1,2,3,4,5 (root,a,b,1,2,3).
-- The rotated sites are (a,3) and (b,1); the inserted vertices are 6,7,8,9.
example : (6, 9) ∈ (Move.pair 1 5 2 3 6 7 8 true).arcs (9 : ℕ) ∧
    (8, 5) ∈ (Move.pair 1 5 2 3 6 7 8 true).arcs (9 : ℕ) ∧
    (7, 3) ∈ (Move.pair 1 5 2 3 6 7 8 true).arcs (9 : ℕ) ∧
    (8, 9) ∉ (Move.pair 1 5 2 3 6 7 8 true).arcs (9 : ℕ) := by
  simp [Move.arcs]

/-- **Exact reconstruction of a normal four-leaf rotation.** A normal member of
$\mathrm{TCN}_1(4)$ with the new leaf beside a reticulation on two different edges has a matching
deletion whose smaller graph is an admissible normal input and whose expansion returns the
original labelled adjacency relation.

Source: [ATLAS, *Unique generation of tree-child and normal networks by leaf and reticulation
insertion* (four-leaf example and Theorem (normal networks))][atlasTreeChildGeneration]. -/
public theorem fourLeaf_normal_reconstruction :
    ∃ N : LeafLabelledPresentation 4 1, Separated N.val.1 ∧
      Fits N.val.1 (N.val.2 (Fin.last 3)) .straddling ∧
      ∃ s : Move (Names 3 0), s.Matches N.val.1 (N.val.2 (Fin.last 3)) ∧
        s.NormalInput none N.val.2 0 (s.reduce N.val.1 (N.val.2 (Fin.last 3))) ∧
        s.expand (N.val.2 (Fin.last 3)) (s.reduce N.val.1 (N.val.2 (Fin.last 3))) = N.val.1 := by
  obtain ⟨N, normal, rotatedCase⟩ := TreeChildNetworkGeneration.fourLeaf_normal_straddling
  obtain ⟨s, hm, _, reinsertion, normalInput, _⟩ := delete_largest (n := 3) (k := 0) N
  exact ⟨N, normal, rotatedCase, s, hm, normalInput normal, reinsertion⟩

end DomainsTest.Biology.Phylogenetics.TreeChildNetworkReduction
