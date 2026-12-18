/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Chemistry.ChemicalGraphTheory.HosoyaZIndexTreeExtremality

/-!
# Tests for Hosoya's $Z$-index tree extremality theorem
-/

namespace DomainsTest.Chemistry.ChemicalGraphTheory.HosoyaZIndexTreeExtremality

open Domains.Chemistry.ChemicalGraphTheory
open WantedExt.Chemistry.ChemicalGraphTheory

/-- Positive test of `hosoyaMatchingIndex_starGraph`: $Z(K_{1,4}) = 5$. -/
theorem starGraph_five :
    hosoyaMatchingIndex (SimpleGraph.starGraph (0 : Fin 5)) = 5 :=
  hosoyaMatchingIndex_starGraph 5 0

/-- Positive test of `hosoyaMatchingIndex_pathGraph`: $Z(P_5) = F_6 = 8$. -/
theorem pathGraph_five :
    hosoyaMatchingIndex (SimpleGraph.pathGraph 5) = 8 := by
  rw [hosoyaMatchingIndex_pathGraph 5]
  decide

/-- Positive test of `extremal_hosoyaMatchingIndex_of_isTree` on the path $P_4$:
$4 \le Z(P_4) \le F_5 = 5$, and $Z(P_4) = 5$ witnesses the path-extremality equivalence. -/
theorem extremal_pathGraph_four :
    4 ≤ hosoyaMatchingIndex (SimpleGraph.pathGraph 4) ∧
      hosoyaMatchingIndex (SimpleGraph.pathGraph 4) = 5 ∧
      ¬∃ c : Fin 4, Nonempty (SimpleGraph.pathGraph 4 ≃g SimpleGraph.starGraph c) := by
  have hT : (SimpleGraph.pathGraph 4).IsTree := SimpleGraph.isTree_pathGraph.mpr (by decide)
  have h := extremal_hosoyaMatchingIndex_of_isTree 4 (SimpleGraph.pathGraph 4) hT
  have hval : hosoyaMatchingIndex (SimpleGraph.pathGraph 4) = 5 := by
    rw [hosoyaMatchingIndex_pathGraph 4]; decide
  refine ⟨h.1, hval, ?_⟩
  intro hstar
  have heq4 := (h.2.2.1 (by decide)).mpr hstar
  omega

/-- Negative boundary test when `hT : T.IsTree` is dropped: the complete graph $K_4$ on `Fin 4`
has Hosoya index $10 > F_5 = 5$, violating the tree upper bound $Z(T) \le F_{n+1}$. -/
theorem completeGraph_four_exceeds_tree_upper_bound :
    ¬hosoyaMatchingIndex (⊤ : SimpleGraph (Fin 4)) ≤ Nat.fib 5 := by
  decide

end DomainsTest.Chemistry.ChemicalGraphTheory.HosoyaZIndexTreeExtremality
