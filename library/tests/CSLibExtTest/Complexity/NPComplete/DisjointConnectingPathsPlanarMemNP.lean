/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.DisjointConnectingPathsPlanarMemNP
import MathlibExt.Combinatorics.SimpleGraph.PlanarDegreeSum
import MathlibExt.Combinatorics.SimpleGraph.VisibleOrder

/-!
# Tests for DISJOINT CONNECTING PATHS on planar graphs

A single edge has a short certificate on two or more vertices. The complete graph on five
vertices has none although the paths exist. A bit string that encodes no instance has none either.
-/

namespace CSLibExtTest.Complexity.NPComplete.DisjointConnectingPathsPlanarMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.DisjointConnectingPathsPlanar
open MetaMathlibExt.Complexity.NPComplete.DisjointConnectingPaths
  (DisjointConnectingPathsInstance DisjointConnectingPathsFeasible Graph disjointConnectingPathsDec)

/-- The pair `(0, 1)` is joined by an edge, and `es` lists the other edges. -/
private abbrev instanceOf (n : ℕ) (es : List (ℕ × ℕ)) : DisjointConnectingPathsInstance :=
  (n + 2, (0, 1) :: es, [(0, 1)])

private abbrev k5 : DisjointConnectingPathsInstance :=
  instanceOf 3 [(0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4)]

private theorem adj_iff {i : DisjointConnectingPathsInstance} {u v : Fin i.1} :
    (Graph i).Adj u v ↔ u ≠ v ∧ ((u.val, v.val) ∈ i.2.1 ∨ (v.val, u.val) ∈ i.2.1) :=
  SimpleGraph.fromRel_adj _ _ _

private theorem feasible (n : ℕ) (es : List (ℕ × ℕ)) :
    DisjointConnectingPathsFeasible (instanceOf n es) := by
  have h : (Graph (instanceOf n es)).Adj 0 1 := adj_iff.mpr ⟨zero_ne_one, .inl (by simp)⟩
  refine ⟨fun _ => ⟨0, 1, .cons h .nil⟩, fun ⟨j, hj⟩ => ?_, fun ⟨j, hj⟩ ⟨l, hl⟩ hjl => ?_⟩
  · obtain rfl : j = 0 := by simpa using hj
    simp
  · obtain rfl : j = 0 := by simpa using hj
    obtain rfl : l = 0 := by simpa using hl
    exact (hjl rfl).elim

-- No vertex lies strictly between the ends `0` and `1` of the only edge.
private theorem edge_isPlanar (n : ℕ) : (Graph (instanceOf n [])).IsPlanar := by
  refine SimpleGraph.VisibleOrder.planar (x := Fin.val) (y := Fin.val)
    ⟨Fin.val_injective, Fin.val_injective, fun a b c d hab _ hac hcb => ?_⟩
  have := (adj_iff.mp hab).2
  simp only [List.mem_singleton, Prod.mk.injEq] at this
  omega

private theorem k5_not_isPlanar : ¬(Graph k5).IsPlanar := by
  have h : Graph k5 = ⊤ := by
    ext u v
    rw [adj_iff]
    revert u v
    decide
  rw [h]
  intro h
  have := (SimpleGraph.IsPlanar.degree_sum_bounds _ h (by simp)).1
  simp at this

-- Without the planarity condition `k5` is a yes-instance.
example : disjointConnectingPathsDec (bitEncode k5) = true := by
  simp only [disjointConnectingPathsDec, bitDecode_bitEncode, decide_eq_true_eq]
  exact ⟨by unfold MetaMathlibExt.Complexity.NPComplete.DisjointConnectingPaths.WellFormed; decide,
    feasible _ _⟩

example : ∃ (p : Polynomial ℕ) (V : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime V ∧
    (∀ n, ∃ w : List Bool, w.length ≤ p.eval (bitEncode (instanceOf n [])).length ∧
      V (bitEncode (instanceOf n []), w) = true) ∧
    (∀ w : List Bool, w.length ≤ p.eval (bitEncode k5).length → V (bitEncode k5, w) = false) ∧
    ∀ w : List Bool, w.length ≤ p.eval 1 → V ([true], w) = false := by
  obtain ⟨p, V, hV, hv⟩ := disjointConnectingPathsPlanar_mem_NP
  have reject {x : List Bool} (hx : disjointConnectingPathsPlanarDec x = false) (w : List Bool)
      (hw : w.length ≤ p.eval x.length) : V (x, w) = false :=
    Bool.eq_false_iff.mpr fun h => by simp [(hv x).mpr ⟨w, hw, h⟩] at hx
  refine ⟨p, V, hV, fun n => (hv _).mp ?_, reject ?_, reject (x := [true]) (by rfl)⟩
  · simp only [disjointConnectingPathsPlanarDec, bitDecode_bitEncode, decide_eq_true_eq]
    exact ⟨⟨by simp [MetaMathlibExt.Complexity.NPComplete.DisjointConnectingPaths.WellFormed],
      edge_isPlanar n⟩, feasible n []⟩
  · simp only [disjointConnectingPathsPlanarDec, bitDecode_bitEncode, decide_eq_false_iff_not]
    exact fun h => k5_not_isPlanar h.1.2

end CSLibExtTest.Complexity.NPComplete.DisjointConnectingPathsPlanarMemNP
