/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Chemistry.ChemicalGraphTheory.HansenVukicevicZagrebIndex

namespace WantedExt.Chemistry.ChemicalGraphTheory.Test

open Domains.Chemistry.ChemicalGraphTheory

/-- The path `0 - 1 - 2 - 3` on four vertices. -/
private def path4 : SimpleGraph (Fin 4) :=
  SimpleGraph.fromRel fun u v : Fin 4 ↦ v.val = u.val + 1

private instance : DecidableRel path4.Adj :=
  inferInstanceAs <| DecidableRel (SimpleGraph.fromRel fun u v : Fin 4 ↦ v.val = u.val + 1).Adj

/-- The star `K_{1,3}` with centre `0`. -/
private def star4 : SimpleGraph (Fin 4) :=
  SimpleGraph.fromRel fun u v : Fin 4 ↦ u.val = 0 ∧ v.val ≠ 0

private instance : DecidableRel star4.Adj :=
  inferInstanceAs <| DecidableRel (SimpleGraph.fromRel fun u v : Fin 4 ↦ u.val = 0 ∧ v.val ≠ 0).Adj

/-- Positive test for `zagrebFirstIndex_div_le_zagrebSecondIndex_div_of_degree_le_four` on the
path with four vertices, where `M_1 = 10`, `M_2 = 8` and `m = 3`: it yields `10 / 4 ≤ 8 / 3`. -/
example : (10 : ℝ) / 4 ≤ 8 / 3 := by
  have h := zagrebFirstIndex_div_le_zagrebSecondIndex_div_of_degree_le_four 4 path4
    (by norm_num) (by decide +kernel) (by decide +kernel)
  have h1 : zagrebFirstIndex path4 = 10 := by decide +kernel
  have h2 : zagrebSecondIndex path4 = 8 := by decide +kernel
  have h3 : path4.edgeFinset.card = 3 := by decide +kernel
  rw [h1, h2, h3] at h
  exact_mod_cast h

/-- Positive test for `zagrebFirstIndex_div_eq_zagrebSecondIndex_div_of_isRegularOfDegree` on the
triangle `K_3`, which is `2`-regular with `M_1 = M_2 = 12`, `n = m = 3`. -/
example : (zagrebFirstIndex (⊤ : SimpleGraph (Fin 3)) : ℝ) / 3 =
    (zagrebSecondIndex (⊤ : SimpleGraph (Fin 3)) : ℝ) / 3 ∧
      zagrebFirstIndex (⊤ : SimpleGraph (Fin 3)) = 12 := by
  have h := zagrebFirstIndex_div_eq_zagrebSecondIndex_div_of_isRegularOfDegree 3 ⊤ _
    (by norm_num) (by decide +kernel) SimpleGraph.IsRegularOfDegree.top
  have h3 : (⊤ : SimpleGraph (Fin 3)).edgeFinset.card = 3 := by decide +kernel
  rw [h3] at h
  exact ⟨by exact_mod_cast h, by decide +kernel⟩

/-- Positive test for `zagrebFirstIndex_div_eq_zagrebSecondIndex_div_of_semiregular_bipartite` on
the star `K_{1,3}` with `A = {0}`, `a = 3`, `b = 1`, where `M_1 = 12`, `M_2 = 9` and `m = 3`: it
yields `12 / 4 = 9 / 3`. -/
example : (12 : ℝ) / 4 = 9 / 3 := by
  have h := zagrebFirstIndex_div_eq_zagrebSecondIndex_div_of_semiregular_bipartite 4 star4 3 1
    {v | v = 0} (by norm_num) (by decide +kernel)
    (by
      intro v hv
      rw [Set.mem_ofPred_eq] at hv
      subst hv
      decide +kernel)
    (by
      intro v hv
      rw [Set.mem_ofPred_eq] at hv
      fin_cases v
      · exact absurd rfl hv
      all_goals decide +kernel)
    (by
      simp only [Set.mem_ofPred_eq]
      decide +kernel)
  have h1 : zagrebFirstIndex star4 = 12 := by decide +kernel
  have h2 : zagrebSecondIndex star4 = 9 := by decide +kernel
  have h3 : star4.edgeFinset.card = 3 := by decide +kernel
  rw [h1, h2, h3] at h
  exact_mod_cast h

/-- Positive test for `zagrebSecondIndex_div_lt_zagrebFirstIndex_div_starK15UnionTriangleGraph`:
it yields `37 / 8 < 42 / 9`. -/
example : (37 : ℝ) / 8 < 42 / 9 := by
  obtain ⟨h1, h2, h3, -, h⟩ :=
    zagrebSecondIndex_div_lt_zagrebFirstIndex_div_starK15UnionTriangleGraph
  rw [h1, h2, h3] at h
  exact_mod_cast h

/-- Negative boundary test for `zagrebFirstIndex_div_le_zagrebSecondIndex_div_of_degree_le_four`:
for `K_{1,5} ∪ K_3`, which has `n = 9 ≥ 1` and `m = 8 ≥ 1` but a vertex of degree `5`, the
conclusion `M_1 / n ≤ M_2 / m` fails, so the degree bound cannot be dropped. -/
example : ¬ ((zagrebFirstIndex starK15UnionTriangleGraph : ℝ) / 9 ≤
    (zagrebSecondIndex starK15UnionTriangleGraph : ℝ) /
      starK15UnionTriangleGraph.edgeFinset.card) := by
  obtain ⟨-, -, -, -, h⟩ :=
    zagrebSecondIndex_div_lt_zagrebFirstIndex_div_starK15UnionTriangleGraph
  exact not_le.mpr h

end WantedExt.Chemistry.ChemicalGraphTheory.Test
