/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Geometry.ConvexTangentsComplete
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for logarithmic tangent search on convex polygons

* Positive nonzero test: a concrete CCW square `[(0, 0), (2, 0), (2, 2), (0, 2)]` with exterior
  query `p = (-2, -1)` exercises `exists_logarithmic_tangent_tree` to produce distinct supporting
  tangents within `C * (1 + Nat.clog 2 4)` queries.
* Negative boundary test: keeping the same strictly convex polygon (`IsCyclicConvex` holds) and
  dropping only `IsExterior p` by placing `p = (1, 1)` in the interior makes `IsAnswer p i j`
  impossible for all `i, j : Fin 4`.
-/

namespace CSLibExtTest.Algorithms.Lean.Geometry.ConvexTangentsComplete

open Cslib (FreeM)
open Cslib.Algorithms.Lean.Geometry

private def unitSquare : TangentPolygon ℝ 4 :=
  #v[((0 : ℝ), (0 : ℝ)), (2, 0), (2, 2), (0, 2)]

private lemma unitSquare_isCyclicConvex : unitSquare.IsCyclicConvex := by
  refine ⟨by norm_num, ?_, Or.inl ?_⟩
  · intro i j h
    fin_cases i <;> fin_cases j <;> simp [unitSquare] at h ⊢
  · intro i j hji hjn
    fin_cases i <;> fin_cases j <;>
      simp [unitSquare, direction, cross] at hji hjn ⊢

/-- Positive nonzero test: for `unitSquare` and exterior point `(-2, -1)`,
`exists_logarithmic_tangent_tree` yields a fixed `FreeM` program returning valid distinct
tangents in at most `C * (1 + Nat.clog 2 4)` queries. -/
example :
    ∃ C : Nat, ∃ search : FreeM (TangentQuery 4) (Option (Fin 4 × Fin 4)),
      (∃ i j, search.eval (tangentOracle unitSquare (-2, -1)) = some (i, j) ∧
        unitSquare.IsAnswer (-2, -1) i j) ∧
      search.countQueries (tangentOracle unitSquare (-2, -1)) ≤ C * (1 + Nat.clog 2 4) := by
  obtain ⟨C, hC⟩ := exists_logarithmic_tangent_tree
  obtain ⟨search, hsearch⟩ := hC 4 (by norm_num)
  have hExt : unitSquare.IsExterior (-2, -1) := by
    intro hmem
    have hsub : (Set.range fun i : Fin 4 => unitSquare[i]) ⊆ {q : ℝ × ℝ | (0 : ℝ) ≤ q.1} := by
      rintro _ ⟨i, rfl⟩
      fin_cases i <;> simp [unitSquare]
    have hconv : Convex ℝ {q : ℝ × ℝ | (0 : ℝ) ≤ q.1} := by
      rw [convex_iff_add_mem]
      intro x hx y hy a b ha hb _
      exact add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)
    have h0 : (0 : ℝ) ≤ (-2 : ℝ) := convexHull_min hsub hconv hmem
    norm_num at h0
  exact ⟨C, search, hsearch unitSquare (-2, -1) unitSquare_isCyclicConvex hExt⟩

/-- Negative boundary test: dropping only `IsExterior p` (choosing the interior point `p = (1, 1)`
of `unitSquare`) makes `IsAnswer p i j` unsatisfiable for every pair `(i, j)`. -/
example :
    unitSquare.IsCyclicConvex ∧
    ¬ unitSquare.IsExterior (1, 1) ∧
    ¬ ∃ i j : Fin 4, unitSquare.IsAnswer (1, 1) i j := by
  refine ⟨unitSquare_isCyclicConvex, ?_, ?_⟩
  · intro hExt
    apply hExt
    have h0 : ((0 : ℝ), (0 : ℝ)) ∈ _root_.convexHull ℝ (Set.range fun i : Fin 4 => unitSquare[i]) :=
      subset_convexHull ℝ _ ⟨0, rfl⟩
    have h2 : ((2 : ℝ), (2 : ℝ)) ∈ _root_.convexHull ℝ (Set.range fun i : Fin 4 => unitSquare[i]) :=
      subset_convexHull ℝ _ ⟨2, rfl⟩
    have hmid := (convex_convexHull ℝ _) h0 h2 (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have heq : ((1 / 2 : ℝ) • ((0 : ℝ), (0 : ℝ)) + (1 / 2 : ℝ) • ((2 : ℝ), (2 : ℝ))) =
        ((1 : ℝ), (1 : ℝ)) := by
      ext <;> norm_num
    exact heq ▸ hmid
  · rintro ⟨i, _, ⟨_, hL⟩, _, _⟩
    fin_cases i
    · have := hL 3; simp [unitSquare, direction, cross] at this; norm_num at this
    · have := hL 0; simp [unitSquare, direction, cross] at this; norm_num at this
    · have := hL 1; simp [unitSquare, direction, cross] at this; norm_num at this
    · have := hL 2; simp [unitSquare, direction, cross] at this; norm_num at this

end CSLibExtTest.Algorithms.Lean.Geometry.ConvexTangentsComplete
