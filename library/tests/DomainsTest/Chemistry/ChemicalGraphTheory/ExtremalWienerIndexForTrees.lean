/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Chemistry.ChemicalGraphTheory.ExtremalWienerIndexForTrees

/-!
# Tests for Entringer–Jackson–Snyder extremal Wiener index theorem for trees
-/

namespace DomainsTest.Chemistry.ChemicalGraphTheory.ExtremalWienerIndexForTrees

open MetaMathlibExt.Complexity.NPComplete.MinimumWienerConnector (wienerIndex)
open WantedExt.Chemistry.ChemicalGraphTheory

/-- Positive test of `wienerIndex_starGraph`: $W(K_{1,4}) = (5 - 1)^2 = 16$. -/
theorem wienerIndex_starGraph_five :
    wienerIndex (SimpleGraph.starGraph (0 : Fin 5)) Finset.univ = 16 := by
  rw [wienerIndex_starGraph 5 0]
  decide

/-- Positive test of `wienerIndex_pathGraph`: $W(P_5) = \binom{6}{3} = 20$ and
$6 \binom{6}{3} = 4 \cdot 5 \cdot 6 = 120$. -/
theorem wienerIndex_pathGraph_five :
    wienerIndex (SimpleGraph.pathGraph 5) Finset.univ = 20 ∧
      6 * (5 + 1).choose 3 = 120 := by
  obtain ⟨h1, h2⟩ := wienerIndex_pathGraph 5
  exact ⟨by rw [h1]; decide, h2⟩

/-- Positive test of `extremal_wienerIndex_of_isTree` on the path $P_4$:
$9 \le W(P_4) \le 10$, $W(P_4) = 10$, and $P_4$ is not isomorphic to any star on `Fin 4`. -/
theorem extremal_pathGraph_four :
    9 ≤ wienerIndex (SimpleGraph.pathGraph 4) Finset.univ ∧
      wienerIndex (SimpleGraph.pathGraph 4) Finset.univ = 10 ∧
      ¬∃ c : Fin 4, Nonempty (SimpleGraph.pathGraph 4 ≃g SimpleGraph.starGraph c) := by
  have hT : (SimpleGraph.pathGraph 4).IsTree := SimpleGraph.isTree_pathGraph.mpr (by decide)
  have h := extremal_wienerIndex_of_isTree 4 (SimpleGraph.pathGraph 4) hT
  have hval : wienerIndex (SimpleGraph.pathGraph 4) Finset.univ = 10 := by
    rw [(wienerIndex_pathGraph 4).1]; decide
  refine ⟨by have := h.1; omega, hval, ?_⟩
  intro hstar
  have heq9 := (h.2.2.1 (by decide)).mpr hstar
  omega

/-- Negative boundary test when `hT : T.IsTree` is dropped: the complete graph $K_4$ on `Fin 4`
has Wiener index $6 < (4 - 1)^2 = 9$, violating the tree lower bound $(n - 1)^2 \le W(T)$. -/
theorem completeGraph_four_below_tree_lower_bound :
    ¬(4 - 1) ^ 2 ≤ wienerIndex (⊤ : SimpleGraph (Fin 4)) Finset.univ := by
  have hdist : ∀ u v : {x : Fin 4 // x ∈ (Finset.univ : Finset (Fin 4))},
      u.1 < v.1 → ((⊤ : SimpleGraph (Fin 4)).induce
        ((Finset.univ : Finset (Fin 4)) : Set (Fin 4))).dist u v = 1 := fun u v hlt ↦
    SimpleGraph.dist_eq_one_iff_adj.mpr (ne_of_lt hlt)
  have hval : wienerIndex (⊤ : SimpleGraph (Fin 4)) Finset.univ = 6 := by
    unfold wienerIndex
    have hcongr : (∑ u ∈ (Finset.univ : Finset (Fin 4)).attach,
        ∑ v ∈ (Finset.univ : Finset (Fin 4)).attach,
          if u.1 < v.1 then
            ((⊤ : SimpleGraph (Fin 4)).induce
              ((Finset.univ : Finset (Fin 4)) : Set (Fin 4))).dist
                ⟨u.1, Finset.mem_coe.2 u.2⟩ ⟨v.1, Finset.mem_coe.2 v.2⟩
          else 0) =
        ∑ u ∈ (Finset.univ : Finset (Fin 4)).attach,
          ∑ v ∈ (Finset.univ : Finset (Fin 4)).attach,
            if u.1 < v.1 then 1 else 0 :=
      Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by
        split_ifs with hlt
        · exact hdist ⟨u.1, Finset.mem_coe.2 u.2⟩ ⟨v.1, Finset.mem_coe.2 v.2⟩ hlt
        · rfl
    rw [hcongr]
    decide
  omega

end DomainsTest.Chemistry.ChemicalGraphTheory.ExtremalWienerIndexForTrees
