/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Phylogenetics.LabeledTreeModel

/-!
# Edit distance on node-labeled trees

The same hierarchy represents a rooted tree on `L` and an unrooted tree with one more
leaf, the reference taxon attached to the root. In the unrooted interpretation **every**
cluster indexes one edge, by its side away from that taxon. In particular `L` indexes the
reference taxon's pendant edge. Internal vertices in both interpretations are precisely
the nonsingleton clusters, including `L` when it is not a singleton.
-/

@[expose] public section

namespace WantedExt.Biology.Phylogenetics.LabeledRobinsonFoulds

open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount (UnrootedBinaryTree IsBinaryHierarchy
  clusterSet)
open Cslib.Bioinformatics.Phylogenetics.Splits (IsHierarchy rfDist)
open Domains.Biology.Phylogenetics.RobinsonFouldsLCA (internalClusters)
open scoped ENat

variable {X Λ : Type} [DecidableEq X] {L : Finset X}

namespace Tree

/-- **Internal vertices.** The number of internal vertices is $|\{C\in H:|C|\ge 2\}|$, including
the root if it is internal.

Source: [S. Briand et al., *A generalized Robinson–Foulds distance for labeled trees*
(Definition 1 and Lemmas 1–5) (not read; unverified)][briand2020labeledRF]. -/
def internalCount (T : Tree L Λ) : ℕ :=
  (T.clusters.filter fun C => 2 ≤ C.card).card

end Tree

open Tree (δ)

/-- Briand et al. give the following claims for finite phylogenetic trees with a fixed leaf
set and a finite alphabet of internal labels. A hierarchy on $L$ represents either a rooted
tree without unary nodes or an unrooted tree with an extra reference leaf. Each edit costs
one: merge equal-labeled internal neighbors, split off a new equally labeled child carrying
at least two but not all children, or change one internal label.

* Within either type the minimum edit length is finite and is a metric. With a single
  possible label it is the clade symmetric difference, equivalently the split symmetric
  difference with the extra leaf, in particular the ordinary Robinson–Foulds distance on
  unrooted binary trees.
* In unrooted trees an edge is bad if the other tree lacks its split. For each maximal
  subtree with bad internal and shared terminal edges, its terminal splits span a unique
  subtree in the other tree, again maximal of this kind with the same terminal splits.
* With two possible labels, contracting any bad edge with equally labeled ends in the first
  unrooted tree reduces the distance by one. For two unrooted trees with $n$ internal nodes
  each and $e,e'$ internal bad edges respectively, the distance is at most $e+e'+n$.
  For binary trees $e=e'$.
* A shortest path can lose a split shared by its endpoints.

Source: [S. Briand, C. Dessimoz, N. El-Mabrouk, M. Lafond and G. Lobinska,
*A generalized Robinson–Foulds distance for labeled trees* (Definition 1 and Lemmas 1–5)
(not read; unverified)][briand2020labeledRF]. -/
theorem_wanted labeledTreeEditDistance :
    (∀ {X Λ : Type} [DecidableEq X] [Finite Λ] {L : Finset X} (T U V : Tree L Λ),
      δ T U ≠ ⊤ ∧ (δ T U = 0 ↔ T = U) ∧ δ T U = δ U T ∧ δ T V ≤ δ T U + δ U V) ∧
    (∀ {X : Type} [DecidableEq X] {L : Finset X} (T U : Tree L Unit),
      δ T U = Domains.Biology.Phylogenetics.RobinsonFouldsLCA.rfDist L T.clusters U.clusters) ∧
    (∀ {X : Type} [Fintype X] [DecidableEq X] (a : X) (T U : UnrootedBinaryTree X)
      (R S : Tree (Finset.univ.erase a) Unit), R.clusters = clusterSet T a →
      S.clusters = clusterSet U a → δ R S = rfDist a T U) ∧
    (∀ {X Λ : Type} [DecidableEq X] [Finite Λ] {L : Finset X} (T U : Tree L Λ) S,
      Maximal (T.BadSubtree U) S →
      ∃! R, IsLeast {W | U.Subtree W ∧ S ∩ U.clusters ⊆ W} R ∧
        Maximal (U.BadSubtree T) R ∧ R ∩ T.clusters = S ∩ U.clusters) ∧
    (∀ {X Λ : Type} [DecidableEq X] [Fintype Λ] {L : Finset X}, Fintype.card Λ = 2 →
      (∀ (T U V : Tree L Λ) C, C ∈ T.badEdges U → T.Contracts C V → δ T U = δ V U + 1) ∧
      (∀ T U : Tree L Λ, T.internalCount = U.internalCount →
        δ T U ≤ ↑((T.badEdges U).card + (U.badEdges T).card + T.internalCount)) ∧
      (∀ T U : Tree L Λ, IsBinaryHierarchy L T.clusters → IsBinaryHierarchy L U.clusters →
        (T.badEdges U).card = (U.badEdges T).card)) ∧
    (∃ (m k : ℕ) (T U V : Tree (Finset.univ : Finset (Fin m)) (Fin k)),
      ¬ T.clusters ∩ U.clusters ⊆ V.clusters ∧ δ T U = δ T V + δ V U)

end WantedExt.Biology.Phylogenetics.LabeledRobinsonFoulds
