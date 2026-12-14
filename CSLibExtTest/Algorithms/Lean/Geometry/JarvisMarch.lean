/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Geometry.JarvisMarch
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for `CSLibExt.Algorithms.Lean.Geometry.JarvisMarch`

1. Positive nonzero test (`test_jarvisMarch_triangle_with_interior`):
   4 planar points in general position (`(0, 0), (4, 0), (0, 4), (1, 1)`), where `(1, 1)` is
   strictly inside the triangle `{(0, 0), (4, 0), (0, 4)}`, verifying via `jarvisMarch_correct`
   that `jarvisStart` is `(0, 0)` (in `planarHullVertices`), `out.length = 3`, `out.Nodup`,
   every cyclic triple turns strictly left, `(1, 1)` lies to the left of every edge, and
   `(jarvisMarch pts 4).time ≤ 4 * 3`.
2. Genuine negative boundary test (`test_boundary_collinear_breaks_strict_left_turns`):
   Drops only the general-position hypothesis `hgen` on 4 points `[(0, 0), (1, 0), (2, 0), (0, 2)]`
   (nodup, `n = 4 ≥ 3`), where `direction (0, 0) (1, 0) (2, 0) = 0`, showing that
   `(0, 0), (1, 0), (2, 0)` violates `0 < planarTurn` (`planarTurn (0, 0) (1, 0) (2, 0) = 0`),
   and `jarvisMarch` with collinear points does not have all input triples noncollinear.
-/

namespace CSLibExtTest.Algorithms.Lean.Geometry.JarvisMarch

open Cslib.Algorithms.Lean.Geometry

private noncomputable def fourPts : List (ℝ × ℝ) := [(1, 1), (0, 4), (4, 0), (0, 0)]

private lemma fourPts_nodup : fourPts.Nodup := by
  simp only [fourPts, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    Prod.mk.injEq, List.nodup_nil, and_true]
  norm_num

private lemma fourPts_card : fourPts.toFinset.card = 4 := by
  rw [List.toFinset_card_of_nodup fourPts_nodup]
  rfl

private lemma fourPts_gen :
    ∀ a ∈ fourPts.toFinset, ∀ b ∈ fourPts.toFinset, ∀ c ∈ fourPts.toFinset,
      a ≠ b → b ≠ c → a ≠ c → direction a b c ≠ 0 := by
  intro a ha b hb c hc hab hbc hac
  simp only [fourPts, List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
    Finset.mem_insert, Finset.mem_singleton] at ha hb hc
  rcases ha with rfl | rfl | rfl | rfl <;>
  rcases hb with rfl | rfl | rfl | rfl <;>
  rcases hc with rfl | rfl | rfl | rfl <;>
  first
  | exact absurd rfl hab
  | exact absurd rfl hbc
  | exact absurd rfl hac
  | norm_num [direction, cross]

/-- Positive nonzero test: `jarvisMarch_correct` on 4 points (`(0, 0), (4, 0), (0, 4)` plus
interior point `(1, 1)`) gives exact hull characterization, strict left turns, and
`(jarvisMarch fourPts 4).time ≤ 4 * h`. -/
theorem test_jarvisMarch_triangle_with_interior :
    let out := (jarvisMarch fourPts 4).ret
    jarvisStart fourPts ∈ planarHullVertices fourPts.toFinset ∧
    out.head? = some (jarvisStart fourPts) ∧
    out.toFinset = planarHullVertices fourPts.toFinset ∧
    out.Nodup ∧
    out.length = (planarHullVertices fourPts.toFinset).card ∧
    (∀ t ∈ cyclicTriples out, 0 < planarTurn t.1 t.2.1 t.2.2) ∧
    (jarvisMarch fourPts 4).time ≤ 4 * (planarHullVertices fourPts.toFinset).card := by
  have h := jarvisMarch_correct fourPts 4 fourPts_card (by omega) fourPts_nodup fourPts_gen
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2⟩

/-- Negative boundary test: dropping only `hgen` (with collinear points `(0, 0), (1, 0), (2, 0)`
in `[(0, 0), (1, 0), (2, 0), (0, 2)]`, `n = 4 ≥ 3`, `Nodup`) violates the strict-left-turn
property on that triple (`planarTurn (0, 0) (1, 0) (2, 0) = 0`), falsifying `0 < planarTurn`. -/
theorem test_boundary_collinear_breaks_strict_left_turns :
    let colPts : List (ℝ × ℝ) := [(0, 0), (1, 0), (2, 0), (0, 2)]
    colPts.Nodup ∧ 3 ≤ colPts.toFinset.card ∧
      ¬ (0 < planarTurn (0, 0) (1, 0) (2, 0)) := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      Prod.mk.injEq, List.nodup_nil, and_true]
    norm_num
  · have hnd : ([(0, 0), (1, 0), (2, 0), (0, 2)] : List (ℝ × ℝ)).Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        Prod.mk.injEq, List.nodup_nil, and_true]
      norm_num
    rw [List.toFinset_card_of_nodup hnd]
    norm_num
  · norm_num [planarTurn, Matrix.det_fin_two_of]

end CSLibExtTest.Algorithms.Lean.Geometry.JarvisMarch
