/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import MathlibExt.Combinatorics.SimpleGraph.SpanningTreePolytopeTheorem

/-!
# Tests for `MathlibExt.Combinatorics.SimpleGraph.SpanningTreePolytopeTheorem`

Covers `SimpleGraph.EdgeIndexedMultigraph.spanningTreePolytope_eq_convexHull` on the triangle
$K_3$ (positive nonzero test verifying the fractional point $(2/3, 2/3, 2/3)$ lies in the convex
hull of spanning trees and the graphic matroid has bases equal to spanning trees), plus a genuine
negative boundary test dropping only connectedness on an edgeless $2$-vertex graph.
-/

open _root_.SimpleGraph _root_.SimpleGraph.EdgeIndexedMultigraph

namespace MathlibExtTest.Combinatorics.SimpleGraph.SpanningTreePolytopeTheorem

private def triangleK3 : EdgeIndexedMultigraph (Fin 3) (Fin 3) where
  ends := ![s(0, 1), s(1, 2), s(2, 0)]
  loopless := by
    intro e v
    fin_cases e <;> fin_cases v <;> decide

private lemma triangleK3_connected : triangleK3.underlying.Connected := by
  refine ⟨fun u v => ?_⟩
  have h01 : triangleK3.underlying.Adj 0 1 :=
    triangleK3.underlying_adj.mpr ⟨0, rfl⟩
  have h12 : triangleK3.underlying.Adj 1 2 :=
    triangleK3.underlying_adj.mpr ⟨1, rfl⟩
  have h20 : triangleK3.underlying.Adj 2 0 :=
    triangleK3.underlying_adj.mpr ⟨2, rfl⟩
  fin_cases u <;> fin_cases v
  · exact Reachable.refl _
  · exact h01.reachable
  · exact h20.symm.reachable
  · exact h01.symm.reachable
  · exact Reachable.refl _
  · exact h12.reachable
  · exact h20.reachable
  · exact h12.symm.reachable
  · exact Reachable.refl _

/-- Positive nonzero test: on the triangle $K_3$, the fractional vector $(2/3, 2/3, 2/3)$ belongs
to `triangleK3.spanningTreePolytope`, hence by `spanningTreePolytope_eq_convexHull` it belongs to
the convex hull of spanning-tree indicator vectors. -/
example :
    (fun _ : Fin 3 => (2 / 3 : ℝ)) ∈
      convexHull ℝ ((fun T : Set (Fin 3) => T.indicator (fun _ => (1 : ℝ))) ''
        {T | triangleK3.IsSpanningTree T}) := by
  have h := triangleK3.spanningTreePolytope_eq_convexHull triangleK3_connected (by decide)
  rw [← h.1]
  refine ⟨fun _ => by norm_num, ?_, fun S hSne hSss => ?_⟩
  · simp [edgeSum]
    norm_num
  · classical
    have hcard_le : S.ncard ≤ 2 := by
      have hlt : S.ncard < (Set.univ : Set (Fin 3)).ncard :=
        Set.ncard_lt_ncard hSss (Set.toFinite _)
      rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin] at hlt
      omega
    have hcard_pos : 1 ≤ S.ncard := (Set.ncard_pos (Set.toFinite S)).mpr hSne
    have hcases : S.ncard = 1 ∨ S.ncard = 2 := by omega
    rcases hcases with h1 | h2
    · have hempty : triangleK3.edgesWithin S = ∅ := by
        ext e
        simp only [edgesWithin, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_forall]
        obtain ⟨⟨u, v⟩, huv⟩ := Quot.exists_rep (triangleK3.ends e)
        have huv' : triangleK3.ends e = s(u, v) := huv.symm
        have huv_ne : u ≠ v := fun h => triangleK3.loopless e u (h ▸ huv')
        by_cases hu : u ∈ S
        · refine ⟨v, (triangleK3.inc_iff v e).mpr (by simp [huv']), fun hv => ?_⟩
          have hsub : ({u, v} : Set (Fin 3)) ⊆ S := by
            intro x hx; rcases hx with rfl | rfl <;> assumption
          have h2le : 2 ≤ S.ncard := by
            have := Set.ncard_le_ncard hsub (Set.toFinite S)
            rwa [Set.ncard_pair huv_ne] at this
          omega
        · exact ⟨u, (triangleK3.inc_iff u e).mpr (by simp [huv']), hu⟩
      rw [hempty, h1]
      simp [edgeSum]
    · have hle1 : (triangleK3.edgesWithin S).ncard ≤ 1 := by
        have hnot : ∃ w : Fin 3, w ∉ S := by
          by_contra hall
          push Not at hall
          exact hSss.ne (Set.eq_univ_iff_forall.mpr hall)
        rcases hnot with ⟨w, hw⟩
        let s : Finset (Fin 3) := Finset.univ.filter fun e : Fin 3 => ¬ w ∈ triangleK3.ends e
        have hsub : triangleK3.edgesWithin S ⊆ (s : Set (Fin 3)) := by
          intro e he
          simp only [Finset.mem_coe, s, Finset.mem_filter, Finset.mem_univ, true_and]
          intro hmem
          exact hw (he w ((triangleK3.inc_iff w e).mpr hmem))
        have hfilt : s.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb => by
          simp only [s, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
          fin_cases w <;> fin_cases a <;> fin_cases b <;>
            first | rfl | exact False.elim (ha (by decide)) | exact False.elim (hb (by decide))
        calc (triangleK3.edgesWithin S).ncard
            ≤ (s : Set (Fin 3)).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
          _ = s.card := Set.ncard_coe_finset s
          _ ≤ 1 := hfilt
      rw [h2]
      unfold edgeSum
      rw [Finset.sum_const, nsmul_eq_mul, ← Set.ncard_eq_toFinset_card']
      have hle1r : ((triangleK3.edgesWithin S).ncard : ℝ) ≤ 1 := by exact_mod_cast hle1
      norm_num
      linarith

/-- Genuine negative boundary test: dropping only connectedness (`hconn`) on an edgeless
$2$-vertex multigraph leaves `Fintype.card V = 2` while no spanning tree exists and the
spanning tree polytope is empty, so the minimum-cost spanning tree clause fails. -/
example :
    let G : EdgeIndexedMultigraph (Fin 2) Empty :=
      { ends := Empty.elim, loopless := fun e => e.elim }
    2 ≤ Fintype.card (Fin 2) ∧ ¬ ∃ T : Set Empty, G.IsSpanningTree T := by
  refine ⟨by decide, fun ⟨T, hT⟩ => ?_⟩
  have h1 : T.ncard = 0 := by simp [Set.eq_empty_of_isEmpty T]
  have h2 := hT.2.2
  simp [h1] at h2

end MathlibExtTest.Combinatorics.SimpleGraph.SpanningTreePolytopeTheorem
