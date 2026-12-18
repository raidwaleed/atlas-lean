/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Chemistry.ChemicalGraphTheory.BollobasErdosExtremalRandicIndex

namespace WantedExt.Chemistry.ChemicalGraphTheory.Test

open Domains.Chemistry.ChemicalGraphTheory

/-- The path `0 - 1 - 2 - 3` on four vertices. -/
private def path4 : SimpleGraph (Fin 4) :=
  SimpleGraph.fromRel fun u v : Fin 4 ↦ v.val = u.val + 1

private instance : DecidableRel path4.Adj :=
  inferInstanceAs <| DecidableRel (SimpleGraph.fromRel fun u v : Fin 4 ↦ v.val = u.val + 1).Adj

/-- A single edge `0 - 1` together with the isolated vertex `2`. -/
private def edgeWithIsolated : SimpleGraph (Fin 3) :=
  SimpleGraph.fromRel fun u v : Fin 3 ↦ u.val = 0 ∧ v.val = 1

private instance : DecidableRel edgeWithIsolated.Adj :=
  inferInstanceAs <|
    DecidableRel (SimpleGraph.fromRel fun u v : Fin 3 ↦ u.val = 0 ∧ v.val = 1).Adj

/-- Positive test for `sqrt_sub_one_le_randicConnectivityIndex` (lower bound) on the path with
four vertices: `√3 ≤ R(P_4)`. -/
example : Real.sqrt 3 ≤ randicConnectivityIndex path4 := by
  have h := (sqrt_sub_one_le_randicConnectivityIndex 4 path4 (by norm_num)
    (by decide +kernel)).1
  norm_num at h
  exact h

/-- Positive test for `sqrt_sub_one_le_randicConnectivityIndex` (equality case) on the star
`K_{1,3}` centred at `0`: `R(K_{1,3}) = √3`. -/
example : randicConnectivityIndex (SimpleGraph.starGraph (0 : Fin 4)) = Real.sqrt 3 := by
  have h := ((sqrt_sub_one_le_randicConnectivityIndex 4 (SimpleGraph.starGraph (0 : Fin 4))
    (by norm_num) (by decide +kernel)).2).2 ⟨0, ⟨SimpleGraph.Iso.refl⟩⟩
  norm_num at h
  exact h

/-- Negative boundary test for `sqrt_sub_one_le_randicConnectivityIndex`: the graph on three
vertices with one edge `0 - 1` and the isolated vertex `2` satisfies `n = 3 ≥ 2` but has a
vertex of degree `0`; its Randić index is `1 < √2`, so the bound fails without the degree
hypothesis. -/
example : ¬ Real.sqrt ((3 : ℕ) - 1 : ℝ) ≤ randicConnectivityIndex edgeWithIsolated := by
  have h0 : edgeWithIsolated.degree 0 = 1 := by decide +kernel
  have h1 : edgeWithIsolated.degree 1 = 1 := by decide +kernel
  have hR : randicConnectivityIndex edgeWithIsolated = 1 := by
    simp +decide [randicConnectivityIndex, Fin.sum_univ_three, h0, h1]
  rw [hR, not_le]
  norm_num
  rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

end WantedExt.Chemistry.ChemicalGraphTheory.Test
