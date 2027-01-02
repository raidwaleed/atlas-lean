/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
import Mathlib.Combinatorics.SimpleGraph.Matching

/-!
# Hamiltonian graphs and connected two-factors

A graph with at least three vertices is Hamiltonian exactly when it has a connected spanning
subgraph in which every vertex has two neighbours (`isHamiltonian_iff_exists_two_factor`). So a
graph can be shown to be Hamiltonian, or not to be, without a cyclic order of its vertices.
-/

public section

namespace MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitPlanarRegular.Internal

open SimpleGraph

/- Isomorphic graphs are Hamiltonian together. -/
theorem isHamiltonian_iff_of_iso {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V]
    [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.IsHamiltonian ↔ H.IsHamiltonian := by
  constructor <;> intro h hc
  · obtain ⟨a, p, hp⟩ := h (by rwa [Fintype.card_congr e.toEquiv])
    exact ⟨e a, p.map e.toHom, hp.map (f := e.toHom) e.bijective⟩
  · obtain ⟨a, p, hp⟩ := h (by rwa [← Fintype.card_congr e.toEquiv])
    exact ⟨e.symm a, p.map e.symm.toHom, hp.map (f := e.symm.toHom) e.symm.bijective⟩

theorem isHamiltonian_iff_exists_two_factor {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hV : 3 ≤ Fintype.card V) :
    G.IsHamiltonian ↔ ∃ H ≤ G, H.Connected ∧ ∀ v, (H.neighborSet v).ncard = 2 := by
  constructor
  · intro hG
    obtain ⟨a, p, hp⟩ := hG (by omega)
    have hs : p.toSubgraph.IsSpanning := fun v => by simp [hp.mem_support v]
    have hc : p.toSubgraph.spanningCoe.Connected :=
      (p.toSubgraph.spanningCoeEquivCoeOfSpanning hs).connected_iff.mpr
        (Subgraph.connected_iff'.mp p.toSubgraph_connected)
    have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    exact ⟨_, p.toSubgraph.spanningCoe_le, hc, fun v =>
      hp.isCycle.isCycles_spanningCoe_toSubgraph (hc.preconnected.exists_adj_of_nontrivial v)⟩
  · rintro ⟨H, hH, hc, h2⟩
    refine IsHamiltonian.mono hH fun _ => ?_
    obtain ⟨v⟩ := hc.nonempty
    obtain ⟨p, hp, hv⟩ := IsCycles.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp
      (c := H.connectedComponentMk v) (fun v _ => h2 v) rfl
      (Set.nonempty_of_ncard_ne_zero (by rw [h2]; decide))
    refine ⟨v, p, Walk.isHamiltonianCycle_iff_isCycle_and_forall_mem_support.mpr ⟨hp, fun w => ?_⟩⟩
    rw [← Walk.mem_verts_toSubgraph, hv]
    exact ConnectedComponent.sound (hc.preconnected w v)

end MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitPlanarRegular.Internal
