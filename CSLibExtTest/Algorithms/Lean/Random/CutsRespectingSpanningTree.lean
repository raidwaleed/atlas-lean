/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Random.CutsRespectingSpanningTree
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases

/-!
# Tests for `CSLibExt.Algorithms.Lean.Random.CutsRespectingSpanningTree`

1. Positive nonzero test (`test_treeCut_characterization_path3`):
   3-vertex path $P_3$ on `Fin 3` (`0 — 1 — 2`) with spanning tree $T = \top$, verifying all
   hypotheses of `treeCut_characterization` and extracting the unique 2-respecting middle-component
   cut for $F = \{s(0, 1), s(1, 2)\}$ (nonzero boundary size $2$, middle component $\{1\}$).
2. Genuine negative boundary test (`test_boundary_cycle_breaks_single_edge_cut`):
   drops only acyclicity (`IsSpanningTree T`) by taking $G = K_3$ with $T = \top$ (a 3-cycle),
   showing that the 1-edge set $F = \{s(0, 1)\} \subseteq E(T)$ is NOT the tree boundary of any
   cut $X : \mathrm{Fin}\,3 \to \mathrm{Bool}$.
-/

open Cslib.Algorithms.Lean.Karger
open MathlibExt.ComputerScience.CutsRespectingSpanningTreeWanted

namespace CSLibExtTest.Algorithms.Lean.Random.CutsRespectingSpanningTree

/-- The 3-vertex path graph `0 — 1 — 2` on `Fin 3`. -/
private def path3 : SimpleGraph (Fin 3) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1)
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

private lemma path3_connected : path3.Connected := by
  constructor
  intro u v
  have h01 : path3.Reachable 0 1 := SimpleGraph.Adj.reachable (by simp [path3])
  have h12 : path3.Reachable 1 2 := SimpleGraph.Adj.reachable (by simp [path3])
  fin_cases u <;> fin_cases v
  · exact SimpleGraph.Reachable.refl _
  · exact h01
  · exact h01.trans h12
  · exact h01.symm
  · exact SimpleGraph.Reachable.refl _
  · exact h12
  · exact (h01.trans h12).symm
  · exact h12.symm
  · exact SimpleGraph.Reachable.refl _

private instance : DecidableRel path3.Adj := fun u v => by
  unfold path3; infer_instance

private lemma path3_acyclic : path3.IsAcyclic := by
  intro v p hp
  have hlen : 3 ≤ p.length := hp.three_le_length
  have hnd : p.support.tail.Nodup := hp.support_nodup
  have hcard : p.support.tail.length ≤ Fintype.card (Fin 3) := by
    simpa [List.toFinset_card_of_nodup hnd] using Finset.card_le_univ p.support.tail.toFinset
  have hlen_eq : p.support.tail.length = p.length := by
    simp [SimpleGraph.Walk.length_support]
  have hlen3 : p.length = 3 := by
    simp only [Fintype.card_fin] at hcard
    omega
  -- A 3-cycle in `Fin 3` must contain all 3 vertices, hence an edge between `0` and `2`.
  cases p with
  | nil => simp at hlen3
  | @cons _ b _ hab p1 =>
    cases p1 with
    | nil => simp at hlen3
    | @cons _ c _ hbc p2 =>
      cases p2 with
      | nil => simp at hlen3
      | @cons _ d _ hcd p3 =>
        cases p3 with
        | nil =>
          have htri : ∀ x y z : Fin 3, path3.Adj x y → path3.Adj y z → path3.Adj z x → False := by
            decide
          exact htri v b c hab hbc hcd
        | cons _ _ => simp at hlen3

/-- Positive nonzero test: `treeCut_characterization` on the 3-vertex path `0 — 1 — 2` with
$F = \{s(0, 1), s(1, 2)\}$ produces a 2-respecting cut whose `true`-side is `{1}`. -/
theorem test_treeCut_characterization_path3 :
    let st : State (Fin 3) := ⟨[0, 1, 2], [(0, 1), (1, 2)]⟩
    let T : path3.Subgraph := ⊤
    let F : Finset (Sym2 (Fin 3)) := {s(0, 1), s(1, 2)}
    ∃ X : Fin 3 → Bool,
      KRespects st T 2 X ∧
      boundary T.spanningCoe X = F ∧
      (boundary T.spanningCoe X).card = 2 := by
  intro st T F
  have hspan : T.IsSpanning := fun _ => trivial
  have htree_coe : T.coe.IsTree := by
    let iso : path3 ≃g T.coe :=
      { toFun := fun v => ⟨v, trivial⟩
        invFun := fun v => v.1
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_rel_iff' := Iff.rfl }
    have : Nonempty T.verts := ⟨⟨0, trivial⟩⟩
    refine ⟨⟨fun u v => by
      have hu : iso u.1 = u := Subtype.ext rfl
      have hv : iso v.1 = v := Subtype.ext rfl
      rw [← hu, ← hv]
      exact (path3_connected u.1 v.1).map iso.toHom⟩, fun u p hp => ?_⟩
    exact path3_acyclic (p.map iso.symm.toHom) (hp.map iso.symm.injective)
  have hvalid : st.Valid := by
    refine ⟨by decide, ?_⟩
    intro e he
    simp only [st, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> decide
  have hverts : ∀ v : Fin 3, v ∈ st.verts := fun v => by fin_cases v <;> decide
  have hedges : ∀ u v : Fin 3, path3.Adj u v ↔ (u, v) ∈ st.edges ∨ (v, u) ∈ st.edges := by
    intro u v
    fin_cases u <;> fin_cases v <;> simp [path3, st]
  have hres := treeCut_characterization path3 path3_connected T ⟨hspan, htree_coe⟩
    st hvalid hverts hedges
  have hFsub : (↑F : Set (Sym2 (Fin 3))) ⊆ T.edgeSet := by
    intro e he
    simp only [F, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at he
    rcases he with rfl | rfl
    · exact SimpleGraph.Subgraph.top_adj.mpr (show path3.Adj 0 1 by decide)
    · exact SimpleGraph.Subgraph.top_adj.mpr (show path3.Adj 1 2 by decide)
  have hFcard : F.card = 2 := by decide
  obtain ⟨X, hXcut, hXbd, _, _⟩ := hres.2.2 F hFsub (Or.inr hFcard)
  refine ⟨X, ⟨hXcut, by omega, by rw [hXbd, hFcard]; omega⟩, hXbd, by rw [hXbd, hFcard]⟩

/-- Negative boundary test: dropping only acyclicity (`IsSpanningTree T`) on the triangle $K_3$
($T = \top$) breaks the 1-edge cut characterization: no cut crosses only `s(0, 1)`. -/
theorem test_boundary_cycle_breaks_single_edge_cut :
    let G : SimpleGraph (Fin 3) := ⊤
    let T : G.Subgraph := ⊤
    let F : Finset (Sym2 (Fin 3)) := {s(0, 1)}
    (↑F : Set (Sym2 (Fin 3))) ⊆ T.edgeSet ∧
    F.card = 1 ∧
    ∀ X : Fin 3 → Bool, boundary T.spanningCoe X ≠ F := by
  intro G T F
  refine ⟨?_, by decide, ?_⟩
  · intro e he
    simp only [F, Finset.coe_singleton, Set.mem_singleton_iff] at he
    subst he
    simp [T, G]
  · intro X hbd
    have h01 : s((0 : Fin 3), 1) ∈ boundary T.spanningCoe X := by rw [hbd]; simp [F]
    have h02 : s((0 : Fin 3), 2) ∉ boundary T.spanningCoe X := by rw [hbd]; decide
    have h12 : s((1 : Fin 3), 2) ∉ boundary T.spanningCoe X := by rw [hbd]; decide
    classical
    simp only [boundary, Finset.mem_filter, SimpleGraph.mem_edgeFinset,
      SimpleGraph.mem_edgeSet] at h01 h02 h12
    have hne01 : X 0 ≠ X 1 := by
      obtain ⟨_, a, b, heq, hne⟩ := h01
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hne
      · exact hne.symm
    have heq02 : X 0 = X 2 := by
      by_contra hne
      exact h02 ⟨by simp [T, G], 0, 2, rfl, hne⟩
    have heq12 : X 1 = X 2 := by
      by_contra hne
      exact h12 ⟨by simp [T, G], 1, 2, rfl, hne⟩
    exact hne01 (heq02.trans heq12.symm)

end CSLibExtTest.Algorithms.Lean.Random.CutsRespectingSpanningTree
