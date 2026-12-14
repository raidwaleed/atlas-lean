/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Geometry.SortingReducesToPlanarConvexHull
import Mathlib.Tactic.NormNum

/-!
# Tests for `sortingReducesToPlanarConvexHull`

Positive nonzero test instantiates `sortingReducesToPlanarConvexHull` on the unsorted 3-element
input `xs = [3, 1, 2]` with a rotated hull-cycle oracle `[(2, 4), (3, 9), (1, 1)]` reporting cost
`7`, verifying that `sortViaHull` returns `[1, 2, 3]` with cost at most `7 + 8 * 3 = 31`. The
negative boundary test drops only `xs.Nodup` on `xs = [1, 1, 2, 3]` (`xs.toFinset.card = 3 ≥ 3`),
where every `IsHullCycle` has length `3` and therefore cannot project to `xs.mergeSort` of
length `4`.
-/

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.Geometry.SortingReducesToPlanarConvexHullTest

/-- Positive nonzero test on `xs = [3, 1, 2]` ($n = 3$) with a rotated hull-cycle oracle
reporting cost $7$: `sortViaHull` recovers `[1, 2, 3]` with cost $\le 7 + 8 \cdot 3 = 31$. -/
example :
    let xs : List ℝ := [3, 1, 2]
    let pts := xs.map fun x => (x, x ^ 2)
    let P := pts.toFinset
    let V := planarHullVertices P
    V = P ∧
    ∃ (out : List (ℝ × ℝ)) (a : ℝ × ℝ),
      a ∈ V ∧ (∀ p ∈ V, a.1 ≤ p.1) ∧
      out.head? = some a ∧ IsHullCycle V (convexHull ℝ (↑P : Set (ℝ × ℝ))) out ∧
      out.length = 3 ∧ out.map Prod.fst = xs.mergeSort (· ≤ ·) := by
  have hxs_nd : ([3, 1, 2] : List ℝ).Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
      and_true]
    exact ⟨⟨by norm_num, by norm_num⟩, by norm_num⟩
  have hcard : ([3, 1, 2] : List ℝ).toFinset.card = 3 := by
    rw [List.toFinset_card_of_nodup hxs_nd]
    rfl
  have hmain := sortingReducesToPlanarConvexHull [3, 1, 2] 3 hcard (by omega) hxs_nd
  obtain ⟨hVP, h2, ⟨out, a, haV, hamin, hhead, hcyc, hlen⟩, _⟩ := hmain
  exact ⟨hVP, out, a, haV, hamin, hhead, hcyc, hlen, (h2 out a haV hamin hhead hcyc).2⟩

/-- Negative boundary test dropping only `xs.Nodup`: for `xs = [1, 1, 2, 3]`,
`xs.toFinset.card = 3` and `3 ≤ 3`, yet every `IsHullCycle` has length $3 \ne 4$, so no hull
cycle can project to `xs.mergeSort (· ≤ ·)`. -/
example :
    let xs : List ℝ := [1, 1, 2, 3]
    let pts := xs.map fun x => (x, x ^ 2)
    let P := pts.toFinset
    let V := planarHullVertices P
    let K := convexHull ℝ (↑P : Set (ℝ × ℝ))
    xs.toFinset.card = 3 ∧ 3 ≤ 3 ∧ ¬ xs.Nodup ∧
    ∀ out : List (ℝ × ℝ), IsHullCycle V K out →
      out.map Prod.fst ≠ xs.mergeSort (· ≤ ·) := by
  classical
  dsimp only
  have h12 : (1 : ℝ) ≠ 2 := by norm_num
  have h13 : (1 : ℝ) ≠ 3 := by norm_num
  have hcard : ([1, 1, 2, 3] : List ℝ).toFinset.card = 3 := by
    have hset : ([1, 1, 2, 3] : List ℝ).toFinset = {1, 2, 3} := by
      ext x
      simp
    rw [hset]
    simp [h12, h13]
  have hnot_nd : ¬ ([1, 1, 2, 3] : List ℝ).Nodup := by
    simp
  refine ⟨hcard, by omega, hnot_nd, ?_⟩
  intro out hcyc heq
  have hlen_out : out.length ≤ 3 := by
    have h1 : out.length = out.toFinset.card := (List.toFinset_card_of_nodup hcyc.1).symm
    have hsub : planarHullVertices (([1, 1, 2, 3] : List ℝ).map fun x => (x, x ^ 2)).toFinset ⊆
        (([1, 1, 2, 3] : List ℝ).map fun x => (x, x ^ 2)).toFinset := Finset.filter_subset _ _
    have h2 : out.toFinset.card ≤
        (([1, 1, 2, 3] : List ℝ).map fun x => (x, x ^ 2)).toFinset.card := by
      rw [hcyc.2.1]
      exact Finset.card_le_card hsub
    have h3 : (([1, 1, 2, 3] : List ℝ).map fun x => (x, x ^ 2)).toFinset.card ≤ 3 := by
      have hmap : (([1, 1, 2, 3] : List ℝ).map fun x => (x, x ^ 2)).toFinset =
          ([1, 1, 2, 3] : List ℝ).toFinset.image (fun x => (x, x ^ 2)) := by
        ext p
        simp
      rw [hmap]
      exact Finset.card_image_le.trans_eq hcard
    omega
  have hlen_eq : (out.map Prod.fst).length =
      (([1, 1, 2, 3] : List ℝ).mergeSort (· ≤ ·)).length :=
    congrArg List.length heq
  rw [List.length_map,
    (List.mergeSort_perm ([1, 1, 2, 3] : List ℝ) (· ≤ ·)).length_eq] at hlen_eq
  simp at hlen_eq
  omega

end Cslib.Algorithms.Lean.Geometry.SortingReducesToPlanarConvexHullTest
