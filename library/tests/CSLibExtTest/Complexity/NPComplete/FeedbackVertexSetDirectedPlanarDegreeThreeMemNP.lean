/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.FeedbackVertexSetDirectedPlanarDegreeThreeMemNP
import MathlibExt.Combinatorics.SimpleGraph.PlanarDegreeSum
import MathlibExt.Combinatorics.SimpleGraph.VisibleOrder

/-!
# Tests for FEEDBACK VERTEX SET on planar digraphs with in- and out-degree at most three

Two opposite arcs have a short certificate on two or more vertices. A regular tournament on five
vertices has none, although it meets every condition except planarity. Four arcs that leave a vertex
or end at it have none either, although they form no directed cycle, and neither has a bit string
that encodes no instance.
-/

namespace CSLibExtTest.Complexity.NPComplete.FeedbackVertexSetDirectedPlanarDegreeThreeMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetDirectedPlanarDegreeThree
open MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetDirectedDegreeTwo
  (FeedbackVertexSetDirectedInstance SimpleArcs DegreeAtMost Arc FeedbackVertexSetDirectedFeasible)

/-- Two opposite arcs on `n + 2` vertices. -/
private abbrev twoCycle (n : ℕ) : FeedbackVertexSetDirectedInstance := (n + 2, [(0, 1), (1, 0)], 1)

/-- A regular tournament on five vertices. -/
private abbrev tournament : FeedbackVertexSetDirectedInstance :=
  (5, [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0), (0, 2), (1, 3), (2, 4), (3, 0), (4, 1)], 5)

private abbrev outStar : FeedbackVertexSetDirectedInstance :=
  (5, [(0, 1), (0, 2), (0, 3), (0, 4)], 1)

private abbrev inStar : FeedbackVertexSetDirectedInstance :=
  (5, [(1, 0), (2, 0), (3, 0), (4, 0)], 1)

private theorem adj_iff {i : FeedbackVertexSetDirectedInstance} {u v : Fin i.1} :
    (UnderlyingGraph i).Adj u v ↔ u ≠ v ∧ ((u.val, v.val) ∈ i.2.1 ∨ (v.val, u.val) ∈ i.2.1) :=
  SimpleGraph.fromRel_adj _ _ _

private theorem accepted_iff {i : FeedbackVertexSetDirectedInstance} :
    feedbackVertexSetDirectedPlanarDegreeThreeDec (bitEncode i) = true ↔
      WellFormed i ∧ FeedbackVertexSetDirectedFeasible i := by
  simp only [feedbackVertexSetDirectedPlanarDegreeThreeDec, bitDecode_bitEncode, decide_eq_true_eq]

-- No vertex lies strictly between the ends `0` and `1` of the only edge.
private theorem twoCycle_isPlanar (n : ℕ) : (UnderlyingGraph (twoCycle n)).IsPlanar := by
  refine SimpleGraph.VisibleOrder.planar (x := Fin.val) (y := Fin.val)
    ⟨Fin.val_injective, Fin.val_injective, fun a b c d hab _ hac hcb => ?_⟩
  have := (adj_iff.mp hab).2
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at this
  omega

private theorem twoCycle_accepted (n : ℕ) :
    feedbackVertexSetDirectedPlanarDegreeThreeDec (bitEncode (twoCycle n)) = true := by
  refine accepted_iff.mpr ⟨⟨by simp [SimpleArcs], twoCycle_isPlanar n, fun v _ =>
    ⟨(List.length_filter_le _ _).trans (by simp), (List.length_filter_le _ _).trans (by simp)⟩,
    by simp⟩, {0}, by simp, fun m f hf => ?_⟩
  have h := hf.2 0
  simp only [Arc, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨h, -⟩ | ⟨-, h⟩
  · exact ⟨_, Finset.mem_singleton.mpr (Fin.ext h)⟩
  · exact ⟨_, Finset.mem_singleton.mpr (Fin.ext h)⟩

private theorem tournament_not_isPlanar : ¬(UnderlyingGraph tournament).IsPlanar := by
  have h : UnderlyingGraph tournament = ⊤ := by
    ext u v
    rw [adj_iff]
    revert u v
    decide
  rw [h]
  intro h
  have := (SimpleGraph.IsPlanar.degree_sum_bounds _ h (by simp)).1
  simp at this

-- Without the planarity condition `tournament` is a yes-instance.
example : SimpleArcs tournament ∧ DegreeAtMost tournament 3 ∧
    FeedbackVertexSetDirectedFeasible tournament :=
  ⟨by unfold SimpleArcs; decide, by unfold DegreeAtMost; decide,
    Finset.univ, by simp, fun _ _ _ => ⟨0, Finset.mem_univ _⟩⟩

example : ∃ (p : Polynomial ℕ) (V : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime V ∧
    (∀ n, ∃ w : List Bool, w.length ≤ p.eval (bitEncode (twoCycle n)).length ∧
      V (bitEncode (twoCycle n), w) = true) ∧
    ∀ x ∈ [bitEncode tournament, bitEncode outStar, bitEncode inStar, [true]],
      ∀ w : List Bool, w.length ≤ p.eval x.length → V (x, w) = false := by
  obtain ⟨p, V, hV, hv⟩ := feedbackVertexSetDirectedPlanarDegreeThree_mem_NP
  refine ⟨p, V, hV, fun n => (hv _).mp (twoCycle_accepted n), fun x hx w hw =>
    Bool.eq_false_iff.mpr fun h => ?_⟩
  have h := (hv x).mpr ⟨w, hw, h⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact tournament_not_isPlanar (accepted_iff.mp h).1.2.1
  · exact absurd ((accepted_iff.mp h).1.2.2.1 0 (by decide)).2 (by decide)
  · exact absurd ((accepted_iff.mp h).1.2.2.1 0 (by decide)).1 (by decide)
  · exact absurd h (by decide)

end CSLibExtTest.Complexity.NPComplete.FeedbackVertexSetDirectedPlanarDegreeThreeMemNP
