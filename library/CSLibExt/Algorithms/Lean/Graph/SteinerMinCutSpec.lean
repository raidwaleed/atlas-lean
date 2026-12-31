/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Graph.SteinerMinCut
public import CSLibExt.Algorithms.Lean.Random.KargerMinCut
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Steiner minimum cuts of a terminal set

`steinerMinCut_spec` says what `IsSteinerCut`, `steinerMinCutValue` and `IsTrivialGlobalMinCut`
mean for a finite connected simple graph with positive edge weights and at least two terminals.
It compares the weight of the boundary of a vertex set with three other models of a cut: the
capacity of the set in a directed network (`cutCapacity`), sets of edges whose deletion separates
two vertices (`IsSTEdgeCut`), and cuts of a multigraph given by a list of edges
(`Karger.IsMinCut`).
-/

public section

namespace Cslib.Algorithms.Lean.Graph

open Finset
open MathlibExt.Combinatorics.Graph.MaxFlowMinCutWanted (cutCapacity)
open MathlibExt.Combinatorics.Optimization.ConstrainedForest (cutEdges)
open MathlibExt.Combinatorics.SimpleGraph.MengerEdgeWanted (IsSTEdgeCut)

variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem mk_mem_cutEdges {G : SimpleGraph V} {S : Finset V} {u v : V} :
    s(u, v) ∈ cutEdges G S ↔ G.Adj u v ∧ (u ∈ S ↔ v ∉ S) := by
  classical
  simp only [cutEdges, mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, Sym2.eq_iff]
  grind

-- Each boundary edge is counted once, from its end in `S` to its end outside.
private theorem sum_cutEdges_eq_cutCapacity (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : Sym2 V → ℝ) (S : Finset V) :
    ∑ e ∈ cutEdges G S, w e = cutCapacity (fun u v => if G.Adj u v then w s(u, v) else 0) S := by
  rw [cutCapacity, ← sum_product', ← sum_filter]
  refine (sum_nbij (fun p : V × V => s(p.1, p.2)) (fun p hp => ?_) (fun p hp q hq h => ?_)
    (fun e he => ?_) fun _ _ => rfl).symm
  · simp only [mem_filter, mem_product, mem_sdiff, mem_univ, true_and] at hp
    exact mk_mem_cutEdges.mpr ⟨hp.2, by simp [hp.1]⟩
  · simp only [coe_filter, mem_product, mem_sdiff, mem_univ, true_and, Set.mem_ofPred_eq] at hp hq
    grind
  · induction e with | _ u v
    obtain ⟨hadj, huv⟩ := mk_mem_cutEdges.mp he
    by_cases hu : u ∈ S
    · exact ⟨(u, v), by simp [hadj, hu, huv.mp hu], rfl⟩
    · exact ⟨(v, u), by simp [hadj.symm, hu, not_not.mp fun hv => hu (huv.mpr hv)], Sym2.eq_swap⟩

private theorem cutSize_eq_sum_countP {G : SimpleGraph V} {E : List (V × V)}
    (hE : ∀ p ∈ E, G.Adj p.1 p.2) (S : Finset V) :
    Karger.cutSize E (fun v => decide (v ∈ S)) =
      ∑ e ∈ cutEdges G S, E.countP fun p => s(p.1, p.2) = e := by
  induction E with
  | nil => simp [Karger.cutSize]
  | cons p E ih =>
    have hp := (mk_mem_cutEdges (S := S)).trans (and_iff_right (hE p List.mem_cons_self))
    rw [Karger.cutSize, ← List.countP_eq_length_filter] at ih ⊢
    simp only [List.countP_cons, sum_add_distrib, decide_eq_true_eq, sum_ite_eq,
      ih fun q hq => hE q (List.mem_cons_of_mem _ hq)]
    grind

-- A Boolean labelling of the vertices is a cut of `st` exactly when its true side `S` and the
-- complement are nonempty, and `∑ e ∈ cutEdges G S, w e` listed edges cross it.
private theorem isMinCut_iff_isLeast {G : SimpleGraph V} {w : Sym2 V → ℝ} {st : Karger.State V}
    (hverts : ∀ v, v ∈ st.verts) (hadj : ∀ p ∈ st.edges, G.Adj p.1 p.2)
    (hmult : ∀ e ∈ G.edgeSet, w e = st.edges.countP fun p => s(p.1, p.2) = e) (k : ℕ) :
    Karger.IsMinCut st k ↔ IsLeast {a | ∃ S : Finset V, S.Nonempty ∧ Sᶜ.Nonempty ∧
      ∑ e ∈ cutEdges G S, w e = a} (k : ℝ) := by
  have surj : Function.Surjective fun (S : Finset V) v => decide (v ∈ S) :=
    fun X => ⟨univ.filter (X · = true), by ext; simp⟩
  have hcut (S : Finset V) : Karger.IsCut st (fun v => decide (v ∈ S)) ↔
      S.Nonempty ∧ Sᶜ.Nonempty := by
    simp [Karger.IsCut, hverts, Finset.Nonempty]
  have hsize (S : Finset V) : ∑ e ∈ cutEdges G S, w e =
      Karger.cutSize st.edges fun v => decide (v ∈ S) := by
    rw [cutSize_eq_sum_countP hadj, Nat.cast_sum]
    refine sum_congr rfl fun e he => hmult e ?_
    induction e with | _ u v
    exact (mk_mem_cutEdges.mp he).1
  refine and_congr (by simp [surj.exists, hcut, hsize, and_assoc]) ?_
  rw [surj.forall]
  refine ⟨?_, fun h S hS => ?_⟩
  · rintro h _ ⟨S, hS, hSc, rfl⟩
    exact hsize S ▸ Nat.cast_le.mpr (h S ((hcut S).mpr ⟨hS, hSc⟩))
  · obtain ⟨hS, hSc⟩ := (hcut S).mp hS
    exact Nat.cast_le.mp (hsize S ▸ h ⟨S, hS, hSc, rfl⟩)

/-- **Steiner minimum cuts of a terminal set.** Let `G` be a connected simple graph on a finite
vertex set `V` with a positive real weight `w e` on each edge `e`, and let `R` be a set of at
least two vertices, the terminals. For `S ⊆ V` let `∂S` be the set of edges of `G` with exactly
one end in `S` (`cutEdges G S`), and let `w(∂S)` be the sum of their weights.

* `S` is an `R`-Steiner cut exactly when it contains some but not all terminals, and exactly when
  `∂S` is an edge cut (`IsSTEdgeCut`) separating some terminal `s ∈ S` from some terminal `t ∉ S`.
* `w(∂S)` is the capacity of `S` in the network that has an arc of capacity `w(uv)` from `u` to
  `v` for every ordered pair of adjacent vertices `u`, `v`.
* The Steiner minimum cut value `λ_R` is the least `w(∂S)` over all `R`-Steiner cuts `S`.
* For distinct vertices `s` and `t`, `λ_{s,t}` is the minimum `s`–`t` cut value of that network,
  and also the least total weight of an edge cut separating `s` from `t`.
* `λ_V` is the weight of a global minimum cut: the least `w(∂S)` over all nonempty proper subsets
  `S` of `V`. If a multigraph (`Karger.State`) contains every vertex of `V`, joins only vertices
  that are adjacent in `G`, and has exactly `w e` parallel copies of each edge `e` of `G`, then a
  natural number `k` is its minimum cut size (`Karger.IsMinCut`) exactly when `λ_V = k`.
* `S` is a trivial global minimum cut exactly when it is a global minimum cut, that is, a nonempty
  proper subset with `w(∂S) = λ_V`, and `S` or its complement has exactly one vertex.

The proof does not use connectivity, which `_hG` records as part of the usual setting.

Source: [J. Li and D. Panigrahi, *Deterministic Min-cut in Poly-logarithmic Max-flows*
(§1, before Theorem 1.2; §2, before Definition 2.1)][li2021deterministicmincut] for Steiner
minimum cuts with their two-terminal and all-terminal cases; [M. Henzinger, S. Rao and D. Wang,
*Local Flow Partitioning for Faster Edge Connectivity* (§2)][henzinger2019localflow] for
nontrivial cuts. -/
theorem steinerMinCut_spec (G : SimpleGraph V) [DecidableRel G.Adj] (_hG : G.Connected)
    (w : Sym2 V → ℝ) (hw : ∀ e ∈ G.edgeSet, 0 < w e) (R : Finset V) (hR : 2 ≤ R.card) :
    let c := fun u v => if G.Adj u v then w s(u, v) else 0
    have hV : 2 ≤ (univ : Finset V).card := hR.trans (card_le_card (subset_univ R))
    (∀ S, (IsSteinerCut R S ↔ (S ∩ R).Nonempty ∧ ¬ R ⊆ S) ∧
      (IsSteinerCut R S ↔ ∃ s ∈ R, ∃ t ∈ R, s ∈ S ∧ t ∉ S ∧ IsSTEdgeCut G s t (cutEdges G S))) ∧
    (∀ S, ∑ e ∈ cutEdges G S, w e = cutCapacity c S) ∧
    IsLeast {a | ∃ S, IsSteinerCut R S ∧ ∑ e ∈ cutEdges G S, w e = a}
      (steinerMinCutValue G w R hR) ∧
    (∀ s t (hst : s ≠ t),
      steinerMinCutValue G w {s, t} (card_pair hst).ge = minSTCutValue (cutCapacity c) s t hst ∧
      IsLeast {a | ∃ C, IsSTEdgeCut G s t C ∧ ∑ e ∈ C, w e = a}
        (steinerMinCutValue G w {s, t} (card_pair hst).ge)) ∧
    IsLeast {a | ∃ S : Finset V, S.Nonempty ∧ Sᶜ.Nonempty ∧ ∑ e ∈ cutEdges G S, w e = a}
      (steinerMinCutValue G w univ hV) ∧
    (∀ st : Karger.State V, (∀ v, v ∈ st.verts) → (∀ p ∈ st.edges, G.Adj p.1 p.2) →
      (∀ e ∈ G.edgeSet, w e = st.edges.countP fun p => s(p.1, p.2) = e) →
      ∀ k : ℕ, Karger.IsMinCut st k ↔ steinerMinCutValue G w univ hV = k) ∧
    ∀ S, IsTrivialGlobalMinCut G w S ↔
      (S.Nonempty ∧ Sᶜ.Nonempty ∧ ∑ e ∈ cutEdges G S, w e = steinerMinCutValue G w univ hV) ∧
      (S.card = 1 ∨ Sᶜ.card = 1) := by
  intro c hV
  have hall := steinerMinCutValue_univ G w hV
  refine ⟨fun S => ⟨.rfl, fun h => ?_, ?_⟩, sum_cutEdges_eq_cutCapacity G w,
    steinerMinCutValue_isLeast G w hR, fun s t hst => ⟨?_, ?_⟩, hall,
    fun st hverts hadj hmult k => (isMinCut_iff_isLeast hverts hadj hmult k).trans
      ⟨hall.unique, fun h => h ▸ hall⟩, fun S => ⟨?_, ?_⟩⟩
  · obtain ⟨s, hs, t, ht, hst, hcut⟩ := h.exists_isSTEdgeCut G
    exact ⟨s, hs, t, ht, hst.1, hst.2, hcut⟩
  · rintro ⟨s, hs, t, ht, hsS, htS, -⟩
    exact isSteinerCut_iff_exists_isSTCut.mpr ⟨s, hs, t, ht, hsS, htS⟩
  · rw [steinerMinCutValue_pair, funext (sum_cutEdges_eq_cutCapacity G w)]
  · obtain ⟨⟨a, ha, b, hb, C, hC, hval⟩, hmin⟩ :=
      steinerMinCutValue_isLeast_edgeCuts G w hw (card_pair hst).ge
    refine ⟨⟨C, ?_, hval⟩, fun x ⟨D, hD, hx⟩ => hmin ⟨s, by simp, t, by simp, D, hD, hx⟩⟩
    rw [mem_insert, mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact absurd .rfl hC.2
    · exact hC
    · exact ⟨hC.1, fun h => hC.2 h.symm⟩
    · exact absurd .rfl hC.2
  · rintro ⟨h₁, h₂, h₃, h₄⟩
    obtain ⟨T, hT₁, hT₂, hT⟩ := hall.1
    exact ⟨⟨h₁, h₂, ((h₃ T hT₁ hT₂).trans_eq hT).antisymm (hall.2 ⟨S, h₁, h₂, rfl⟩)⟩, h₄⟩
  · rintro ⟨⟨h₁, h₂, h₃⟩, h₄⟩
    exact ⟨h₁, h₂, fun T hT₁ hT₂ => h₃.trans_le (hall.2 ⟨T, hT₁, hT₂, rfl⟩), h₄⟩

end Cslib.Algorithms.Lean.Graph
