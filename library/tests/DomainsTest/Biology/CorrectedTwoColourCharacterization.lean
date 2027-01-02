/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.CorrectedTwoColourCharacterization

/-!
# Tests for the corrected two-colour characterization of best match graphs

The tests apply `isBestMatchGraph_iff_twoColour_ahoTree_explains` to two connected digraphs. A
three-coloured best match graph on four leaves has the tree with cherries `{0, 1}` and `{2, 3}`
as its least resolved tree, and the theorem recovers it from the two-colour induced digraphs. A
two-coloured digraph with a sink is excluded by the sink-freeness of the pairwise condition.
-/

namespace DomainsTest.Biology.CorrectedTwoColourCharacterization

open Cslib.Bioinformatics.Phylogenetics.Splits
open WantedExt.Biology.AhoTreeCharacterizationWanted
open WantedExt.Biology.CorrectedTwoColourCharacterizationWanted

/-! ### A three-coloured best match graph -/

private def leafColour (x : Fin 4) : Fin 3 := if x = 0 then 0 else if x = 3 then 2 else 1

private def cherryTree : Finset (Finset (Fin 4)) :=
  insert Finset.univ ({{0, 1}, {2, 3}} ∪ Finset.univ.image ({·}))

private def cherryGraph : Digraph (Fin 4) where
  Adj x y := (x = 0 ∧ (y = 1 ∨ y = 3)) ∨ (x = 1 ∧ (y = 0 ∨ y = 3)) ∨
    (x = 2 ∧ (y = 0 ∨ y = 3)) ∨ (x = 3 ∧ (y = 0 ∨ y = 2))

private instance instDecidableRelCherryGraphAdj : DecidableRel cherryGraph.Adj := fun x y =>
  inferInstanceAs (Decidable ((x = 0 ∧ (y = 1 ∨ y = 3)) ∨ (x = 1 ∧ (y = 0 ∨ y = 3)) ∨
    (x = 2 ∧ (y = 0 ∨ y = 3)) ∨ (x = 3 ∧ (y = 0 ∨ y = 2))))

private theorem leafColour_surjective : Function.Surjective leafColour := by
  decide

-- Best matches as a decidable condition on the clusters.
private theorem arc_iff {H : Finset (Finset (Fin 4))} {x y : Fin 4} :
    (bestMatchGraph H leafColour).Adj x y ↔ leafColour x ≠ leafColour y ∧
      ∀ y', leafColour y' = leafColour y → ∀ z, (∀ C ∈ H, x ∈ C → y ∈ C → z ∈ C) →
        ∀ C ∈ H, x ∈ C → y' ∈ C → z ∈ C := by
  simp [bestMatchGraph, lcaCluster, Finset.subset_iff]

private theorem cherryTree_leastResolved : LeastResolved cherryTree cherryGraph leafColour := by
  refine ⟨⟨isHierarchy_completion Finset.univ_nonempty (by decide) (by decide), ?_⟩, ?_⟩
  · apply Digraph.ext
    funext x y
    apply propext
    rw [arc_iff]
    revert x y
    decide
  · intro C hC hcard hroot heq
    have hcherry : ∀ D ∈ cherryTree, 1 < D.card → D ≠ Finset.univ →
        D = {0, 1} ∨ D = {2, 3} := by
      decide
    -- Contracting either cherry adds an arc.
    rcases hcherry C hC hcard hroot with rfl | rfl
    · have harc : (bestMatchGraph (cherryTree.erase {0, 1}) leafColour).Adj 0 2 := by
        rw [arc_iff]
        decide
      rw [heq] at harc
      exact absurd harc (by decide)
    · have harc : (bestMatchGraph (cherryTree.erase {2, 3}) leafColour).Adj 3 1 := by
        rw [arc_iff]
        decide
      rw [heq] at harc
      exact absurd harc (by decide)

private theorem cherryGraph_isBestMatchGraph : IsBestMatchGraph cherryGraph leafColour :=
  ⟨cherryTree, cherryTree_leastResolved.1⟩

private theorem cherryGraph_connected : (SimpleGraph.fromRel cherryGraph.Adj).Connected := by
  refine (SimpleGraph.connected_iff_exists_forall_reachable _).mpr ⟨0, fun y => ?_⟩
  by_cases h : 0 = y
  · exact h ▸ .refl _
  · refine SimpleGraph.Adj.reachable ((SimpleGraph.fromRel_adj _ _ _).mpr ⟨h, ?_⟩)
    revert y
    decide

-- BUILD on the pairwise triples returns the tree with the two cherries, the only least resolved
-- tree of the digraph.
example : ahoTree (pairwiseLeastResolvedTriples cherryGraph leafColour) = some cherryTree ∧
    ∀ H, LeastResolved H cherryGraph leafColour → H = cherryTree := by
  obtain ⟨H, hH, -, huniq⟩ := ((isBestMatchGraph_iff_twoColour_ahoTree_explains (Fin 4) 3
    cherryGraph leafColour leafColour_surjective).1 cherryGraph_connected).2
      cherryGraph_isBestMatchGraph
  obtain rfl := huniq cherryTree cherryTree_leastResolved
  exact ⟨hH, huniq⟩

-- The informative triples and the pairwise triples have the same Aho tree.
example : ahoTree (informativeTriples cherryGraph leafColour) =
    ahoTree (pairwiseLeastResolvedTriples cherryGraph leafColour) := by
  obtain ⟨H, hH, hH'⟩ := (isBestMatchGraph_iff_twoColour_ahoTree_explains (Fin 4) 3
    cherryGraph leafColour leafColour_surjective).2.1 cherryGraph_isBestMatchGraph
  exact hH.trans hH'.symm

-- The arc inclusion, with the hypotheses supplied by the characterization.
example : ∃ H, ahoTree (pairwiseLeastResolvedTriples cherryGraph leafColour) = some H ∧
    ∀ x y, (bestMatchGraph H leafColour).Adj x y → cherryGraph.Adj x y := by
  have h := isBestMatchGraph_iff_twoColour_ahoTree_explains (Fin 4) 3
    cherryGraph leafColour leafColour_surjective
  obtain ⟨hpairs, hcons, -⟩ :=
    (h.1 cherryGraph_connected).1.mp cherryGraph_isBestMatchGraph
  exact h.2.2.2 (by decide) hpairs hcons

/-! ### A digraph with a sink -/

private def sinkColour (x : Fin 3) : Fin 2 := if x = 0 then 0 else 1

private def sinkGraph : Digraph (Fin 3) where
  Adj x y := (x = 0 ∧ y ≠ 0) ∨ (x = 1 ∧ y = 0)

private instance instDecidableRelSinkGraphAdj : DecidableRel sinkGraph.Adj := fun x y =>
  inferInstanceAs (Decidable ((x = 0 ∧ y ≠ 0) ∨ (x = 1 ∧ y = 0)))

private theorem sinkGraph_connected : (SimpleGraph.fromRel sinkGraph.Adj).Connected := by
  refine (SimpleGraph.connected_iff_exists_forall_reachable _).mpr ⟨0, fun y => ?_⟩
  by_cases h : 0 = y
  · exact h ▸ .refl _
  · refine SimpleGraph.Adj.reachable ((SimpleGraph.fromRel_adj _ _ _).mpr ⟨h, ?_⟩)
    revert y
    decide

-- The vertex `2` has no out-neighbour, so the pairwise condition fails.
example : ¬ IsBestMatchGraph sinkGraph sinkColour := by
  intro hG
  obtain ⟨hpairs, -, -⟩ := ((isBestMatchGraph_iff_twoColour_ahoTree_explains (Fin 3) 2
    sinkGraph sinkColour (by decide)).1 sinkGraph_connected).1.mp hG
  obtain ⟨y, hy⟩ := (hpairs 0 1 (by decide)).1 ⟨2, by decide⟩
  exact absurd hy (by generalize y.val = z; revert z; decide)

end DomainsTest.Biology.CorrectedTwoColourCharacterization
