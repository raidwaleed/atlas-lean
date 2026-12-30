/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Phylogenetics.UndirectedOrchards

/-!
# Undirected orchards via orchard orientations

An undirected binary phylogenetic network is an orchard, reducible to a single vertex by undirected
cherry and 2-chain reductions, exactly when it has an orchard orientation. This module states that
result as a wanted statement; the notions are defined in
`Domains.Biology.Phylogenetics.UndirectedOrchards`.
-/

public section

namespace WantedExt.Biology.Phylogenetics.UndirectedOrchardsWanted

open Domains.Biology.Phylogenetics.UndirectedOrchards WantedExt.Biology.OrchardNetworksWanted

/-- **Undirected orchards are the networks with an orchard orientation.** An undirected binary
phylogenetic network `U` is an orchard (some sequence of cherry, 2-chain and single-edge reductions,
each followed by suppressing vertices of degree $2$, reduces it to a single vertex) if and only if
it has an orchard orientation: an orientation, which subdivides an edge with a new vertex $v$, adds
a root $\rho$ and the arc $(\rho, v)$ and directs all edges (for the single-vertex network, adds a
root $\rho$ and the arc from $\rho$ to the vertex), that is a rooted binary orchard network.

Source: as stated on the repository page `graph/roadmap/Biology/phylogenetics/`
`phylogenetic-networks/orchard-phylogenetic-networks/`
`undirected-orchards-via-orchard-orientations.md`, which credits [J. Dempsey, L. van Iersel,
M. Jones, Y. Murakami and N. Zeh, *A wild sheep chase through an orchard* (Section 2, Theorem
2.1)][dempseyWildSheepChaseArxiv] (not read; unverified); [published as *Journal of Computer and
System Sciences* 165 (2027), 103879][dempsey2027wild] (not read; unverified). -/
theorem_wanted isUndirectedOrchard_iff_exists_isOrchardOrientation {V X : Type*} [Fintype V]
    (U : UNetworkData V X) (hU : IsUndirectedBinaryNetwork U) :
    IsUndirectedOrchard U hU ↔ ∃ N : NetworkData (V ⊕ Fin 2) X, IsOrchardOrientation U hU N

end WantedExt.Biology.Phylogenetics.UndirectedOrchardsWanted
