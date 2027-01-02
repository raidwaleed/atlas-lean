/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.PlanarGrundyNumberingDegreeBoundedMemNP
import Mathlib.Data.Fin.VecNotation

/-!
# Tests for GRAPH GRUNDY NUMBERING on planar digraphs with degree bounds

A single arc has a short certificate on two or more vertices. Three trees with a Grundy numbering,
each of which breaks exactly one of the three degree bounds, have none. A bit string that encodes no
instance has none either.
-/

namespace CSLibExtTest.Complexity.NPComplete.PlanarGrundyNumberingDegreeBoundedMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.GraphGrundyNumbering
open MetaMathlibExt.Complexity.NPComplete.PlanarGrundyNumberingDegreeBounded
  (inDegree outDegree planarGrundyNumberingDegreeBoundedDec
    planarGrundyNumberingDegreeBounded_mem_NP)

/-- The arc `0 → 1` on `n + 2` vertices. -/
private abbrev arc (n : ℕ) : GraphGrundyNumberingInstance := (n + 2, [(0, 1)])

/-- Total degree `4` at the vertex `0`, with in- and out-degree `2`. -/
private abbrev cross : GraphGrundyNumberingInstance := (5, [(0, 1), (0, 2), (3, 0), (4, 0)])

/-- In-degree `3` at the vertex `0`. -/
private abbrev inStar : GraphGrundyNumberingInstance := (4, [(1, 0), (2, 0), (3, 0)])

/-- Out-degree `3` at the vertex `0`. -/
private abbrev outStar : GraphGrundyNumberingInstance := (4, [(0, 1), (0, 2), (0, 3)])

private theorem feasible {i : GraphGrundyNumberingInstance} (f : Fin i.1 → ℕ)
    (h : ∀ v : Fin i.1, (∀ u : Fin i.1, (v.val, u.val) ∈ i.2 → f u ≠ f v) ∧
      ∀ k < f v, ∃ u : Fin i.1, (v.val, u.val) ∈ i.2 ∧ f u = k) :
    GraphGrundyNumberingFeasible i :=
  ⟨f, fun v => ⟨fun ⟨u, hu, e⟩ => (h v).1 u hu e,
    fun k hk => not_lt.mp fun hlt => hk ((h v).2 k hlt)⟩⟩

private theorem arc_accepted (n : ℕ) :
    planarGrundyNumberingDegreeBoundedDec (bitEncode (arc n)) = true := by
  simp only [planarGrundyNumberingDegreeBoundedDec, bitDecode_bitEncode, decide_eq_true_eq]
  have inj : Function.Injective fun v : Fin (n + 2) => ((v.val : ℝ), (0 : ℝ)) :=
    fun u v h => Fin.ext (by simpa using h)
  refine ⟨⟨⟨by simp, by simp⟩, .inr ⟨_, inj, fun u v h => inj.ne h.ne, ?_⟩, fun v => ?_⟩,
    feasible (fun v => if v.val = 0 then 1 else 0) fun v => ?_⟩
  · -- there is only one edge
    have edge {u v : Fin (n + 2)} (h : (SimpleGraph.fromRel (Graph (arc n)).Adj).Adj u v) :
        ({u, v} : Set (Fin (n + 2))) = {0, 1} := by
      simp only [SimpleGraph.fromRel_adj, Graph, List.mem_singleton, Prod.mk.injEq] at h
      rcases h.2 with ⟨hu, hv⟩ | ⟨hv, hu⟩
      · rw [show u = 0 from Fin.ext hu, show v = 1 from Fin.ext hv]
      · rw [show u = 1 from Fin.ext hu, show v = 0 from Fin.ext hv, Set.pair_comm]
    exact fun u v x y h₁ h₂ hne => absurd ((edge h₁).trans (edge h₂).symm) hne
  · have hin : inDegree (arc n) v ≤ 1 := Finset.card_le_one.mpr fun a ha b hb => by
      simp only [Finset.mem_filter, List.mem_singleton, Prod.mk.injEq] at ha hb
      exact Fin.ext (ha.2.1.trans hb.2.1.symm)
    have hout : outDegree (arc n) v ≤ 1 := Finset.card_le_one.mpr fun a ha b hb => by
      simp only [Finset.mem_filter, List.mem_singleton, Prod.mk.injEq] at ha hb
      exact Fin.ext (ha.2.2.trans hb.2.2.symm)
    omega
  · simp only [List.mem_singleton, Prod.mk.injEq]
    refine ⟨fun u h => by simp [h], fun k hk => ⟨1, ?_⟩⟩
    split at hk
    · simp_all
    · omega

example : ∀ i ∈ [cross, inStar, outStar], graphGrundyNumberingDec (bitEncode i) = true := by
  simp only [List.forall_mem_cons, graphGrundyNumberingDec, bitDecode_bitEncode, decide_eq_true_eq]
  exact ⟨⟨by unfold WellFormed; decide, feasible ![1, 0, 0, 0, 0] (by decide)⟩,
    ⟨by unfold WellFormed; decide, feasible ![0, 1, 1, 1] (by decide)⟩,
    ⟨by unfold WellFormed; decide, feasible ![1, 0, 0, 0] (by decide)⟩, by simp⟩

private theorem rejected : ∀ i ∈ [cross, inStar, outStar],
    planarGrundyNumberingDegreeBoundedDec (bitEncode i) = false := by
  simp only [List.forall_mem_cons, planarGrundyNumberingDegreeBoundedDec, bitDecode_bitEncode,
    decide_eq_false_iff_not]
  exact ⟨fun h => absurd (h.1.2.2 0).1 (by decide), fun h => absurd (h.1.2.2 0).2.1 (by decide),
    fun h => absurd (h.1.2.2 0).2.2 (by decide), by simp⟩

example : ∃ (p : Polynomial ℕ) (V : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime V ∧
    (∀ n, ∃ w : List Bool, w.length ≤ p.eval (bitEncode (arc n)).length ∧
      V (bitEncode (arc n), w) = true) ∧
    (∀ i ∈ [cross, inStar, outStar], ∀ w : List Bool, w.length ≤ p.eval (bitEncode i).length →
      V (bitEncode i, w) = false) ∧
    ∀ w : List Bool, w.length ≤ p.eval 1 → V ([true], w) = false := by
  obtain ⟨p, V, hV, hv⟩ := planarGrundyNumberingDegreeBounded_mem_NP
  have reject {x : List Bool} (hx : planarGrundyNumberingDegreeBoundedDec x = false) (w : List Bool)
      (hw : w.length ≤ p.eval x.length) : V (x, w) = false :=
    Bool.eq_false_iff.mpr fun h => by simp [(hv x).mpr ⟨w, hw, h⟩] at hx
  exact ⟨p, V, hV, fun n => (hv _).mp (arc_accepted n), fun i hi => reject (rejected i hi),
    reject (x := [true]) (by rfl)⟩

end CSLibExtTest.Complexity.NPComplete.PlanarGrundyNumberingDegreeBoundedMemNP
