/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.SimpleMaxCutApexMemNP
import CSLibExtTest.Complexity.NPComplete.CompleteGraphFourPlanar
import MathlibExt.Combinatorics.SimpleGraph.PlanarDegreeSum

/-!
# Tests for SIMPLE MAX CUT on apex graphs

The complete graph on five vertices is not planar, but it has a short certificate, as it is planar
without one of its vertices. The complete graph on six vertices has no certificate, although it has
a cut with enough edges. One edge has a short certificate on two or more vertices.
-/

namespace CSLibExtTest.Complexity.NPComplete.SimpleMaxCutApexMemNP

open Cslib.Complexity.Karp (edgeGraph)
open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete CompleteGraphFour SimpleMaxCutApex
open MaxCut (MaxCutInstance)

-- An edge goes if either of its ends is deleted, and the others keep their order.
example : without (4, [(0, 1), (2, 3), (3, 0), (1, 2)]) 0 = (4, [(2, 3), (1, 2)]) := by decide

/-! ### Which complete graphs are apex graphs -/

/-- The edges of the complete graph on `n` vertices. -/
private def complete (n : ℕ) : List (ℕ × ℕ) :=
  (List.range n).flatMap fun v => (List.range v).map fun u => (u, v)

private theorem edgeGraph_complete (n : ℕ) : edgeGraph n (complete n) = ⊤ := by
  ext u v
  simp [edgeGraph, SimpleGraph.fromRel_adj, complete, Fin.ext_iff]

private theorem top_not_isPlanar {V : Type*} [Fintype V] [DecidableEq V]
    (h : Fintype.card V = 5) : ¬(⊤ : SimpleGraph V).IsPlanar := by
  intro hp
  have := (SimpleGraph.IsPlanar.degree_sum_bounds _ hp (by omega)).1
  simp [h] at this

example : ¬(edgeGraph 5 (complete 5)).IsPlanar := by
  rw [edgeGraph_complete]
  exact top_not_isPlanar rfl

private theorem k5_isApex : IsApex (edgeGraph 5 (complete 5)) := by
  have lt (w : {w : Fin 5 | w ≠ 4}) : w.1.val < 4 := by
    have := Fin.val_ne_of_ne w.2
    omega
  have adj : ∀ u v : Fin 4, u ≠ v → k4Graph.Adj u v := by
    simp only [k4Graph, edgeGraph, SimpleGraph.fromRel_adj]
    decide
  exact ⟨4, isPlanar_of_injective_hom (fun w => ⟨w.1, lt w⟩)
    (fun a b h => Subtype.ext (Fin.ext (Fin.mk.inj h)))
    (fun a b h => adj _ _ fun e => h.ne (Subtype.ext (Fin.ext (Fin.mk.inj e)))) k4Graph_isPlanar⟩

private theorem k6_not_isApex : ¬IsApex (edgeGraph 6 (complete 6)) := by
  rintro ⟨v, h⟩
  rw [edgeGraph_complete, SimpleGraph.induce_top] at h
  exact top_not_isPlanar (Set.card_ne_eq v) h

/-! ### Certificates -/

/-- Six edges join two of the five vertices to the others. -/
private abbrev k5 : MaxCutInstance := (5, complete 5, 6)

/-- Nine edges join three of the six vertices to the others. -/
private abbrev k6 : MaxCutInstance := (6, complete 6, 9)

/-- One edge and `n` vertices on no edge. -/
private abbrev edge (n : ℕ) : MaxCutInstance := (n + 2, [(0, 1)], 1)

private theorem edge_isApex (n : ℕ) : IsApex (edgeGraph (edge n).1 (edge n).2.1) := by
  have not_adj (a b : {w : Fin (n + 2) | w ≠ 0}) :
      ¬((edgeGraph (n + 2) [(0, 1)]).induce {w | w ≠ 0}).Adj a b := by
    intro h
    have := Fin.val_ne_of_ne a.2
    have := Fin.val_ne_of_ne b.2
    simp [edgeGraph, SimpleGraph.fromRel_adj] at h
    omega
  exact ⟨0, .inr ⟨fun w => (w.1.val, 0), fun a b h => Subtype.ext (Fin.ext (by simpa using h)),
    fun a b h => (not_adj a b h).elim, fun a b _ _ h => (not_adj a b h).elim⟩⟩

-- For MAXIMUM CUT, where any graph is allowed, `k6` is a yes-instance.
example : MaxCut.maxCutDec (bitEncode k6) = true := by
  simp only [MaxCut.maxCutDec, bitDecode_bitEncode, decide_eq_true_eq]
  exact ⟨by unfold MaxCut.WellFormed; decide, {0, 1, 2}, by decide,
    (complete 6).filter fun e => e.1 < 3 && 3 ≤ e.2, List.filter_sublist, by decide, by decide⟩

example : ∃ (p : Polynomial ℕ) (V : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime V ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode k5).length ∧ V (bitEncode k5, w) = true) ∧
    (∀ n, ∃ w : List Bool, w.length ≤ p.eval (bitEncode (edge n)).length ∧
      V (bitEncode (edge n), w) = true) ∧
    (∀ w : List Bool, w.length ≤ p.eval (bitEncode k6).length → V (bitEncode k6, w) = false) ∧
    ∀ w : List Bool, w.length ≤ p.eval 1 → V ([true], w) = false := by
  obtain ⟨p, V, hV, hv⟩ := simpleMaxCutApex_mem_NP
  have reject {x : List Bool} (hx : simpleMaxCutApexDec x = false) (w : List Bool)
      (hw : w.length ≤ p.eval x.length) : V (x, w) = false :=
    Bool.eq_false_iff.mpr fun h => by simp [(hv x).mpr ⟨w, hw, h⟩] at hx
  refine ⟨p, V, hV, (hv _).mp ?_, fun n => (hv _).mp ?_, reject ?_, reject (x := [true]) (by rfl)⟩
  · simp only [simpleMaxCutApexDec, bitDecode_bitEncode, decide_eq_true_eq]
    exact ⟨⟨by unfold MaxCut.WellFormed; decide, k5_isApex, by decide⟩, {0, 1}, by decide,
      (complete 5).filter fun e => e.1 < 2 && 2 ≤ e.2, List.filter_sublist, by decide, by decide⟩
  · simp only [simpleMaxCutApexDec, bitDecode_bitEncode, decide_eq_true_eq]
    exact ⟨⟨by simp [MaxCut.WellFormed], edge_isApex n, one_pos⟩, {0}, by simp, [(0, 1)],
      List.Sublist.refl _, by simp, by simp⟩
  · simp only [simpleMaxCutApexDec, bitDecode_bitEncode, decide_eq_false_iff_not]
    exact fun h => k6_not_isApex h.1.2.1

end CSLibExtTest.Complexity.NPComplete.SimpleMaxCutApexMemNP
