/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Chemistry.ChemicalGraphTheory.SzegedWienerIndexInequality

/-!
# Tests for Szeged ≥ Wiener Index Inequality & Tree Equality

Positive nonzero tests on the 3-vertex path `P_3` and negative boundary tests on the 4-cycle
`C_4` (where the graph is connected, `Set.univ` is a non-clique block, `IsTree` fails, and
`szegedIndexOfGraph C_4 = 16 ≠ 8 = wienerIndex C_4 Finset.univ`).
-/

namespace DomainsTest.Chemistry.ChemicalGraphTheory.SzegedWienerIndexInequality

open WantedExt.Chemistry.ChemicalGraphTheory
open Domains.Chemistry.ChemicalGraphTheory
open MetaMathlibExt.Complexity.NPComplete.MinimumWienerConnector (wienerIndex)

private def path3 : SimpleGraph (Fin 3) := SimpleGraph.pathGraph 3

private instance : DecidableRel path3.Adj := by
  intro a b
  dsimp [path3, SimpleGraph.pathGraph]
  infer_instance

private lemma path3_connected : path3.Connected := by
  refine { preconnected := ?_, nonempty := ⟨0⟩ }
  have h01 : path3.Adj 0 1 := by decide
  have h12 : path3.Adj 1 2 := by decide
  have r01 : path3.Reachable 0 1 := h01.reachable
  have r12 : path3.Reachable 1 2 := h12.reachable
  have r02 : path3.Reachable 0 2 := r01.trans r12
  intro a b
  fin_cases a <;> fin_cases b
  · exact SimpleGraph.Reachable.refl 0
  · exact r01
  · exact r02
  · exact r01.symm
  · exact SimpleGraph.Reachable.refl 1
  · exact r12
  · exact r02.symm
  · exact r12.symm
  · exact SimpleGraph.Reachable.refl 2

private lemma path3_isTree : path3.IsTree := by
  refine ⟨path3_connected, ?_⟩
  intro v c hc
  have hsub : c.edges.toFinset ⊆ path3.edgeFinset := by
    intro e he
    rw [List.mem_toFinset] at he
    rw [SimpleGraph.mem_edgeFinset]
    exact c.edges_subset_edgeSet he
  have hcard := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup hc.isTrail.edges_nodup, SimpleGraph.Walk.length_edges] at hcard
  have hlen := hc.three_le_length
  have h2 : path3.edgeFinset.card = 2 := by decide
  omega

/-- Positive nonzero test for `wienerIndex_le_szegedIndexOfGraph` on `P_3` (`W = Sz = 4`). -/
example :
    wienerIndex path3 Finset.univ ≤ szegedIndexOfGraph path3 ∧
      (szegedIndexOfGraph path3 = wienerIndex path3 Finset.univ ↔
        ∀ B : Set (Fin 3), IsBlockVertexSet path3 B →
          ∀ x ∈ B, ∀ y ∈ B, x ≠ y → path3.Adj x y) :=
  wienerIndex_le_szegedIndexOfGraph 3 path3 path3_connected

/-- Positive nonzero test for `szegedIndexOfGraph_eq_wienerIndex_of_isTree` on `P_3`. -/
example : szegedIndexOfGraph path3 = wienerIndex path3 Finset.univ :=
  szegedIndexOfGraph_eq_wienerIndex_of_isTree 3 path3 path3_isTree

/-- On `P_3`, the Wiener index and Szeged index are both nonzero (`= 4`). -/
example : szegedIndexOfGraph path3 = 4 ∧ wienerIndex path3 Finset.univ = 4 := by
  have h01 : path3.dist 0 1 = 1 := by
    have hle : path3.dist 0 1 ≤ (SimpleGraph.Walk.cons (by decide : path3.Adj 0 1) .nil).length :=
      path3.dist_le _
    have hne : path3.dist 0 1 ≠ 0 := by
      intro h0
      exact (by decide : (0 : Fin 3) ≠ 1) ((path3_connected 0 1).dist_eq_zero_iff.mp h0)
    simp at hle; omega
  have h12 : path3.dist 1 2 = 1 := by
    have hle : path3.dist 1 2 ≤ (SimpleGraph.Walk.cons (by decide : path3.Adj 1 2) .nil).length :=
      path3.dist_le _
    have hne : path3.dist 1 2 ≠ 0 := by
      intro h0
      exact (by decide : (1 : Fin 3) ≠ 2) ((path3_connected 1 2).dist_eq_zero_iff.mp h0)
    simp at hle; omega
  have h02 : path3.dist 0 2 = 2 := by
    have hle : path3.dist 0 2 ≤
        (SimpleGraph.Walk.cons (by decide : path3.Adj 0 1)
          (SimpleGraph.Walk.cons (by decide : path3.Adj 1 2) .nil)).length :=
      path3.dist_le _
    have hne0 : path3.dist 0 2 ≠ 0 := by
      intro h0
      exact (by decide : (0 : Fin 3) ≠ 2) ((path3_connected 0 2).dist_eq_zero_iff.mp h0)
    have hne1 : path3.dist 0 2 ≠ 1 := by
      intro h1
      exact (by decide : ¬ path3.Adj 0 2) (SimpleGraph.dist_eq_one_iff_adj.mp h1)
    simp at hle; omega
  have hind_dist : ∀ u v : Fin 3,
      (path3.induce (Finset.univ : Finset (Fin 3))).dist ⟨u, Finset.mem_univ u⟩
        ⟨v, Finset.mem_univ v⟩ = path3.dist u v := by
    intro u v
    refine le_antisymm ?_ ?_
    · obtain ⟨w, hw⟩ := (path3_connected u v).exists_walk_length_eq_dist
      let f : path3 →g path3.induce (Finset.univ : Finset (Fin 3)) :=
        ⟨fun x => ⟨x, Finset.mem_univ x⟩, fun h => h⟩
      have hle := (path3.induce (Finset.univ : Finset (Fin 3))).dist_le (w.map f)
      have hlen : (w.map f).length = path3.dist u v := by simp [hw]
      exact hle.trans hlen.le
    · have hconn : (path3.induce (Finset.univ : Finset (Fin 3))).Connected := by
        refine { preconnected := ?_, nonempty := ⟨⟨0, Finset.mem_univ 0⟩⟩ }
        rintro ⟨a, _⟩ ⟨b, _⟩
        obtain ⟨w⟩ := path3_connected a b
        let f : path3 →g path3.induce (Finset.univ : Finset (Fin 3)) :=
          ⟨fun x => ⟨x, Finset.mem_univ x⟩, fun h => h⟩
        exact ⟨w.map f⟩
      obtain ⟨w, hw⟩ :=
        (hconn ⟨u, Finset.mem_univ u⟩ ⟨v, Finset.mem_univ v⟩).exists_walk_length_eq_dist
      let g : path3.induce (Finset.univ : Finset (Fin 3)) →g path3 := ⟨Subtype.val, fun h => h⟩
      have hle := path3.dist_le (w.map g)
      have hlen : (w.map g).length =
          (path3.induce (Finset.univ : Finset (Fin 3))).dist ⟨u, Finset.mem_univ u⟩
            ⟨v, Finset.mem_univ v⟩ := by simp [hw]
      exact hle.trans hlen.le
  have hw : wienerIndex path3 Finset.univ = 4 := by
    dsimp [wienerIndex]
    have hinner : ∀ u : (Finset.univ : Finset (Fin 3)),
        (∑ v ∈ Finset.univ.attach,
          if u.1 < v.1 then (path3.induce (Finset.univ : Finset (Fin 3))).dist u v else 0) =
        ∑ v : Fin 3, if u.1 < v then path3.dist u.1 v else 0 := by
      intro u
      have : (∑ v ∈ Finset.univ.attach,
          if u.1 < v.1 then (path3.induce (Finset.univ : Finset (Fin 3))).dist u v else 0) =
          ∑ v ∈ Finset.univ.attach, if u.1 < v.1 then path3.dist u.1 v.1 else 0 := by
        refine Finset.sum_congr rfl fun v _ => ?_
        split_ifs
        · exact hind_dist u.1 v.1
        · rfl
      rw [this]
      exact Finset.sum_attach (Finset.univ : Finset (Fin 3))
        (fun v => if u.1 < v then path3.dist u.1 v else 0)
    rw [Finset.sum_congr rfl fun u _ => hinner u,
        Finset.sum_attach (Finset.univ : Finset (Fin 3))
          (fun u => ∑ v : Fin 3, if u < v then path3.dist u v else 0)]
    simp only [Fin.sum_univ_three, Fin.isValue, Fin.reduceLT, ↓reduceIte, lt_self_iff_false]
    rw [h01, h02, h12]
    decide
  exact ⟨(szegedIndexOfGraph_eq_wienerIndex_of_isTree 3 path3 path3_isTree).trans hw, hw⟩

private def cycle4 : SimpleGraph (Fin 4) where
  Adj u v := (u.1 + 1) % 4 = v.1 ∨ (v.1 + 1) % 4 = u.1
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ hu => by rcases hu with h | h <;> omega⟩

private instance : DecidableRel cycle4.Adj := by
  intro a b
  dsimp [cycle4]
  infer_instance

private lemma cycle4_connected : cycle4.Connected := by
  refine { preconnected := ?_, nonempty := ⟨0⟩ }
  have h01 : cycle4.Adj 0 1 := by decide
  have h12 : cycle4.Adj 1 2 := by decide
  have h23 : cycle4.Adj 2 3 := by decide
  have r01 : cycle4.Reachable 0 1 := h01.reachable
  have r12 : cycle4.Reachable 1 2 := h12.reachable
  have r23 : cycle4.Reachable 2 3 := h23.reachable
  have r02 : cycle4.Reachable 0 2 := r01.trans r12
  have r03 : cycle4.Reachable 0 3 := r02.trans r23
  have r13 : cycle4.Reachable 1 3 := r12.trans r23
  intro a b
  fin_cases a <;> fin_cases b
  · exact SimpleGraph.Reachable.refl 0
  · exact r01
  · exact r02
  · exact r03
  · exact r01.symm
  · exact SimpleGraph.Reachable.refl 1
  · exact r12
  · exact r13
  · exact r02.symm
  · exact r12.symm
  · exact SimpleGraph.Reachable.refl 2
  · exact r23
  · exact r03.symm
  · exact r13.symm
  · exact r23.symm
  · exact SimpleGraph.Reachable.refl 3

/-- Negative boundary test: `C_4` is connected, has a non-clique block `Set.univ` (and fails
`IsTree`), and strictly violates equality (`wienerIndex C_4 < szegedIndexOfGraph C_4`). -/
example :
    ¬ cycle4.IsTree ∧
      wienerIndex cycle4 Finset.univ < szegedIndexOfGraph cycle4 := by
  have hnot_tree : ¬ cycle4.IsTree := by
    intro hT
    have h01 : cycle4.Adj 0 1 := by decide
    have h12 : cycle4.Adj 1 2 := by decide
    have h23 : cycle4.Adj 2 3 := by decide
    have h30 : cycle4.Adj 3 0 := by decide
    let c : cycle4.Walk 0 0 :=
      .cons h01 (.cons h12 (.cons h23 (.cons h30 .nil)))
    have hc : c.IsCycle := by
      rw [SimpleGraph.Walk.isCycle_def]
      refine ⟨?_, ?_, ?_⟩
      · simp [c]
      · simp [c]
      · simp [c]
    exact hT.isAcyclic c hc
  have hlt : wienerIndex cycle4 Finset.univ < szegedIndexOfGraph cycle4 := by
    have hle := (wienerIndex_le_szegedIndexOfGraph 4 cycle4 cycle4_connected).1
    have hne : szegedIndexOfGraph cycle4 ≠ wienerIndex cycle4 Finset.univ := by
      intro heq
      have hclique := (wienerIndex_le_szegedIndexOfGraph 4 cycle4 cycle4_connected).2.mp heq
      have hnonsep : IsNonseparableVertexSet cycle4 (Set.univ : Set (Fin 4)) := by
        refine ⟨?_, ?_⟩
        · refine { preconnected := ?_, nonempty := ⟨⟨0, Set.mem_univ 0⟩⟩ }
          rintro ⟨a, _⟩ ⟨b, _⟩
          obtain ⟨w⟩ := cycle4_connected a b
          let toUniv : cycle4 →g cycle4.induce Set.univ :=
            ⟨fun u => ⟨u, Set.mem_univ u⟩, fun h => h⟩
          exact ⟨w.map toUniv⟩
        · intro x _ _
          refine { preconnected := ?_, nonempty := ?_ }
          · rintro ⟨a, ha⟩ ⟨b, hb⟩
            have ha' : a ≠ x := by simpa using ha
            have hb' : b ≠ x := by simpa using hb
            let S : Set (Fin 4) := (Set.univ : Set (Fin 4)) \ {x}
            have hr : ∀ {u v : Fin 4} (hu : u ≠ x) (hv : v ≠ x),
                cycle4.Adj u v →
                (cycle4.induce S).Reachable ⟨u, ⟨Set.mem_univ u, hu⟩⟩ ⟨v, ⟨Set.mem_univ v, hv⟩⟩ :=
              fun hu hv h => SimpleGraph.Adj.reachable h
            have hadj_x : ∀ u v : Fin 4, (hu : u ≠ x) → (hv : v ≠ x) →
                (cycle4.induce S).Reachable
                  ⟨u, ⟨Set.mem_univ u, hu⟩⟩ ⟨v, ⟨Set.mem_univ v, hv⟩⟩ := by
              intro u v hu hv
              fin_cases x <;> fin_cases u <;> fin_cases v <;>
                first
                | exact absurd rfl hu
                | exact absurd rfl hv
                | exact SimpleGraph.Reachable.refl _
                | exact hr hu hv (by decide)
                | exact (hr hu (by decide : (0 : Fin 4) ≠ _) (by decide)).trans
                    (hr (by decide) hv (by decide))
                | exact (hr hu (by decide : (1 : Fin 4) ≠ _) (by decide)).trans
                    (hr (by decide) hv (by decide))
                | exact (hr hu (by decide : (2 : Fin 4) ≠ _) (by decide)).trans
                    (hr (by decide) hv (by decide))
                | exact (hr hu (by decide : (3 : Fin 4) ≠ _) (by decide)).trans
                    (hr (by decide) hv (by decide))
            exact hadj_x a b ha' hb'
          · fin_cases x
            · exact ⟨⟨1, ⟨Set.mem_univ 1, by simp⟩⟩⟩
            · exact ⟨⟨0, ⟨Set.mem_univ 0, by simp⟩⟩⟩
            · exact ⟨⟨0, ⟨Set.mem_univ 0, by simp⟩⟩⟩
            · exact ⟨⟨0, ⟨Set.mem_univ 0, by simp⟩⟩⟩
      have hblock : IsBlockVertexSet cycle4 (Set.univ : Set (Fin 4)) :=
        ⟨hnonsep, fun B' _ _ => Set.eq_univ_of_univ_subset ‹_›⟩
      exact (by decide : ¬ cycle4.Adj 0 2)
        (hclique Set.univ hblock 0 (Set.mem_univ 0) 2 (Set.mem_univ 2) (by decide))
    omega
  exact ⟨hnot_tree, hlt⟩

end DomainsTest.Chemistry.ChemicalGraphTheory.SzegedWienerIndexInequality
