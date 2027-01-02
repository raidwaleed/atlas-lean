/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

@[expose] public section

namespace WantedExt.ComputerScience.SubtreeIntersectionGraphWanted

/-- **Subtree intersection graph.** The inputs are a finite nonempty undirected tree $T$,
a finite, possibly empty index set $I$, and a family of nonempty vertex sets $T_i$ that
induce connected subgraphs of $T$. The intersection graph is the simple undirected graph
on $I$ in which $i$ and $j$ are adjacent exactly when $i \ne j$ and
$(T_i \cap T_j) \ne \varnothing$. Distinct indices give distinct vertices even when
their subtrees coincide, and an empty index set gives a graph with no vertices.

Source: F. Bouchez, A. Darte, and F. Rastello, “On the Complexity of Spill Everywhere
under SSA Form,” LCTES 2007; locations in arXiv:0710.3642v1, §2 and §3, proof of Theorem 6. -/
def_wanted subtreeIntersectionGraph {V : Type*} {I : Type*}
    [_finiteV : Finite V] [_nonemptyV : Nonempty V] [_finiteI : Finite I]
    (T : SimpleGraph V) (_hTree : T.IsTree) (S : I → Set V)
    (_hNonempty : ∀ i : I, (S i).Nonempty)
    (_hConnected : ∀ i : I, (T.induce (S i)).Connected) :
    {G : SimpleGraph I // ∀ i j : I, G.Adj i j ↔ i ≠ j ∧ (S i ∩ S j).Nonempty}

end WantedExt.ComputerScience.SubtreeIntersectionGraphWanted
