/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Phylogenetics.UniversalTreeBasedNetworks

/-! # Infinitely many universal binary tree-based networks -/

@[expose] public section

namespace WantedExt.Biology.UniversalTreeBasedNetworksWanted

open Domains.Biology.Phylogenetics.TreeOfBlobs
open MathlibExt.Biology.Phylogenetics.TreeCount

/-- **Infinitely many universal binary tree-based networks.** For every `n > 1` there are
infinitely many universal tree-based networks on a set of `n` leaves without parallel arcs:
networks on the taxa `Fin n`, no two of whose arcs have the same tail and the same head, of which
every rooted binary phylogenetic tree is a base tree. This is Theorem 3.1 of Hayamizu (2016) for
the networks of her Definition 1.1, read with no parallel arcs since the arcs of a graph `(V, A)`
there form a set `A`; `infinite_universal_treeBasedNetworks` drops that condition. The trees
ranged over are the `(2 * n - 3)‼` rooted binary phylogenetic trees counted by
`MathlibExt.Biology.Phylogenetics.TreeCount.nat_card_rootedBinaryTree`. Definition 1.1 also allows
a root of out-degree `1`, whereas a `RootedBinaryNetwork` has a root of out-degree `2`. The source
does not say that a universal network's root has out-degree `2`; it does, as the root of each of
its base trees has out-degree `2` and no linking arc meets the root. Networks are counted as
labelled networks, with vertices in `Fin a` and edges in `Fin b`. Theorem 3.1 answers in the
affirmative the question of Francis and Steel, who had exhibited a universal tree-based network
for `n = 3`.

Source: [M. Hayamizu, *On the existence of infinitely many universal tree-based networks*
(Definitions 1.1–1.3 and Theorem 3.1)][hayamizu2016universal]. -/
public theorem_wanted infinite_universal_treeBasedNetworks_noParallelArcs (n : ℕ) (hn : 1 < n) :
  Infinite {p : (Σ a b : ℕ, RootedBinaryNetwork (Fin n) (Fin a) (Fin b)) //
    (∀ e₁ e₂, p.2.2.src e₁ = p.2.2.src e₂ → p.2.2.tgt e₁ = p.2.2.tgt e₂ → e₁ = e₂) ∧
      Universal n p.2.2}

end WantedExt.Biology.UniversalTreeBasedNetworksWanted
