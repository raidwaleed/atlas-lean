/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.TreeDecomposition

/-!
# Nice tree-decompositions

A rooted tree-decomposition of a graph `G` is a tree-decomposition `(T, (B_t))` of `G`
(`SimpleGraph.TreeDecomposition`: a finite tree `T` with bags satisfying (T1)–(T3)) together with a
chosen root node of `T`. The children of a node `t` are the neighbours of `t` in `T` that are
farther from the root than `t`.

A rooted tree-decomposition is nice if its root bag is empty and every node `t` is of one of four
kinds:

* a **leaf**: `t` has no children and `B_t = ∅`;
* an **introduce** node: `t` has exactly one child `t'` and `B_t = B_{t'} ∪ {v}` for some
  `v ∉ B_{t'}`;
* a **forget** node: `t` has exactly one child `t'` and `B_t = B_{t'} \ {v}` for some
  `v ∈ B_{t'}`;
* a **join** node: `t` has exactly two children `t₁ ≠ t₂` and `B_t = B_{t₁} = B_{t₂}`.

## Main definitions

* `SimpleGraph.RootedTreeDecomposition`: a tree-decomposition with a chosen root node.
* `SimpleGraph.RootedTreeDecomposition.children`: the children of a node.
* `SimpleGraph.RootedTreeDecomposition.IsLeafNode`, `IsIntroduceNode`, `IsForgetNode`,
  `IsJoinNode`: the four kinds of nodes.
* `SimpleGraph.RootedTreeDecomposition.IsNice`: nice tree-decompositions.

The conversion of tree-decompositions into nice ones is not formalised here.

## References

* T. Kloks, *Treewidth: Computations and Approximations*, Lecture Notes in Computer Science 842,
  Springer, 1994 (not read; unverified).
* M. Cygan, F. V. Fomin, L. Kowalik, D. Lokshtanov, D. Marx, M. Pilipczuk, M. Pilipczuk and
  S. Saurabh, *Parameterized Algorithms*, Springer, 2015 (not read; unverified).
-/

@[expose] public section

namespace SimpleGraph

universe u

variable {V : Type u}

/-- **Rooted tree-decomposition.** A rooted tree-decomposition of a graph `G` is a
tree-decomposition of `G` (a finite tree `T` on the node type `ι` with bags `bag t ⊆ V`
satisfying (T1)–(T3), `SimpleGraph.TreeDecomposition`) together with a chosen root node `root`
of `T`. -/
structure RootedTreeDecomposition (G : SimpleGraph V) extends G.TreeDecomposition where
  /-- The root node of the decomposition tree. -/
  root : ι

namespace RootedTreeDecomposition

variable {G : SimpleGraph V} (D : G.RootedTreeDecomposition)

/-- **Children of a node.** In a rooted tree-decomposition, the children of a node `t` are the
neighbours `s` of `t` in the decomposition tree `T` that are farther from the root than `t`
(`dist root t < dist root s`, distances in `T`).

Because `T` is a tree, these are all the neighbours of `t` other than its parent, the neighbour
closer to the root; the root has no parent. This remark is not part of the formal definition and is
not proved here. -/
def children (t : D.ι) : Set D.ι :=
  {s | D.T.Adj t s ∧ D.T.dist D.root t < D.T.dist D.root s}

/-- **Leaf node.** A node `t` of a rooted tree-decomposition is a leaf node if it has no
children and its bag is empty. -/
def IsLeafNode (t : D.ι) : Prop :=
  D.children t = ∅ ∧ D.bag t = ∅

/-- **Introduce node.** A node `t` of a rooted tree-decomposition is an introduce node if it has
exactly one child `t'` and `bag t = bag t' ∪ {v}` for some vertex `v ∉ bag t'`. -/
def IsIntroduceNode (t : D.ι) : Prop :=
  ∃ t', D.children t = {t'} ∧ ∃ v ∉ D.bag t', D.bag t = D.bag t' ∪ {v}

/-- **Forget node.** A node `t` of a rooted tree-decomposition is a forget node if it has
exactly one child `t'` and `bag t = bag t' \ {v}` for some vertex `v ∈ bag t'`. -/
def IsForgetNode (t : D.ι) : Prop :=
  ∃ t', D.children t = {t'} ∧ ∃ v ∈ D.bag t', D.bag t = D.bag t' \ {v}

/-- **Join node.** A node `t` of a rooted tree-decomposition is a join node if it has exactly two
children `t₁ ≠ t₂` and `bag t = bag t₁ = bag t₂`. -/
def IsJoinNode (t : D.ι) : Prop :=
  ∃ t₁ t₂, t₁ ≠ t₂ ∧ D.children t = {t₁, t₂} ∧ D.bag t = D.bag t₁ ∧ D.bag t = D.bag t₂

/-- **Nice tree-decomposition.** A rooted tree-decomposition of a graph `G` is nice if every
node is a leaf node (no children, empty bag), an introduce node (one child `t'`,
`bag t = bag t' ∪ {v}` with `v ∉ bag t'`), a forget node (one child `t'`,
`bag t = bag t' \ {v}` with `v ∈ bag t'`) or a join node (two children `t₁ ≠ t₂`,
`bag t = bag t₁ = bag t₂`), and the root bag is empty. Children are taken with respect to the
chosen root (`RootedTreeDecomposition.children`). -/
def IsNice : Prop :=
  (∀ t, D.IsLeafNode t ∨ D.IsIntroduceNode t ∨ D.IsForgetNode t ∨ D.IsJoinNode t) ∧
    D.bag D.root = ∅

end RootedTreeDecomposition

end SimpleGraph
