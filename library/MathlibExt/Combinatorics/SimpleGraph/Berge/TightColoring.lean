/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.BergeGraph
public import MathlibExt.Combinatorics.SimpleGraph.PerfectGraph

/-! # Colourings with as many colours as a clique

We call a finite graph tight if its chromatic number equals its clique number. A graph is perfect if
all its induced subgraphs are tight. So if all proper induced subgraphs of a graph are already
perfect, only the graph itself remains to be tested, and by the theorem of Lovász this assumption
passes to the complement.

The files on decompositions use this form. Each of them shows that a graph with a certain structure
is tight if the smaller graphs are perfect, so that a smallest imperfect Berge graph does not have
the structure.
-/

@[expose] public section

universe u

namespace SimpleGraph.Berge

namespace Internal
end Internal

open SimpleGraph.Berge.Internal

open MathlibExt.Combinatorics.SimpleGraph.PerfectGraphWanted
  (IsPerfect lovasz_weak_perfect_graph_general)

/-- A finite clique whose size suffices to colour the entire graph. -/
def Tight {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ Q : Finset V, G.IsClique (↑Q) ∧ G.Colorable Q.card

/-- Perfection on every proper induced subgraph. -/
def ProperPerfect {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop := by
  classical
  exact ∀ s : Set V, s ≠ Set.univ → IsPerfect (G.induce s)

/- For a finite graph, tightness means that the chromatic and clique numbers coincide. -/
theorem Tight.iff_eq {V : Type*} [Finite V] {G : SimpleGraph V} :
    Tight G ↔ G.chromaticNumber = (G.cliqueNum : ℕ∞) := by
  constructor
  · rintro ⟨Q, hQ, hc⟩
    exact le_antisymm (hc.chromaticNumber_le.trans (Nat.cast_le.mpr hQ.card_le_cliqueNum))
      cliqueNum_le_chromaticNumber
  · intro h
    obtain ⟨Q, hQ⟩ := G.exists_isNClique_cliqueNum
    exact ⟨Q, hQ.isClique, chromaticNumber_le_iff_colorable.mp (by rw [h, hQ.card_eq])⟩

/- Graph isomorphisms transport tightness. -/
theorem Tight.transfer {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (h : Tight G) (e : G ≃g H) : Tight H := by
  obtain ⟨Q, hQ, hc⟩ := h
  refine ⟨Q.map e.toEquiv.toEmbedding, ?_, ?_⟩
  · intro x hx y hy hxy
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hy
    exact e.map_adj_iff.mpr (hQ ha hb fun he => hxy (congrArg _ he))
  · rw [Finset.card_map, ← chromaticNumber_le_iff_colorable, ← chromaticNumber_congr e]
    exact hc.chromaticNumber_le

/- Every finite perfect graph is tight. -/
theorem Internal.tight_of_perfect {V : Type*} [Fintype V] {G : SimpleGraph V}
    (h : IsPerfect G) : Tight G :=
  (Tight.iff_eq.mpr (h Set.univ)).transfer G.induceUnivIso

/- Perfection of all proper induced subgraphs passes to the complement of a finite graph. -/
theorem ProperPerfect.compl {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hp : ProperPerfect G) : ProperPerfect Gᶜ := by
  classical
  intro s hs
  have e : Gᶜ.induce s = (G.induce s)ᶜ := by
    ext x y
    simp [SimpleGraph.comap_adj, SimpleGraph.compl_adj, Subtype.ext_iff]
  rw [e]
  exact (lovasz_weak_perfect_graph_general _).mp (hp s hs)

/- A finite tight graph is perfect if all its proper induced subgraphs are perfect. -/
theorem ProperPerfect.perfect_of_tight {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hp : ProperPerfect G) (ht : Tight G) : IsPerfect G := by
  classical
  intro s
  apply Tight.iff_eq.mp
  by_cases hs : s = Set.univ
  · subst s
    exact ht.transfer G.induceUnivIso.symm
  exact tight_of_perfect (hp s hs)

/-- Every Berge graph with fewer vertices than `V` admits a colouring matching a clique in size. -/
def Smaller (V : Type u) [Fintype V] : Prop :=
  ∀ {W : Type u} [Fintype W] {H : SimpleGraph W}, Fintype.card W < Fintype.card V →
    IsBerge H → Tight H

end SimpleGraph.Berge
