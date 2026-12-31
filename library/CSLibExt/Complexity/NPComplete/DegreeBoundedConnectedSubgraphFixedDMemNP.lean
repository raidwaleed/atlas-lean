/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.DegreeBoundedConnectedSubgraphFixedDDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import MathlibExt.Combinatorics.SimpleGraph.ConnectedParent

/-!
# NP membership of DEGREE-BOUNDED CONNECTED SUBGRAPH for fixed degree bound

The certificate gives the selected edges and one depth per vertex, in vertex order. The verifier
checks that the instance is well formed, that the selected edges are distinct instance edges and
at least `K` in number, that every vertex has at most `d` neighbours along selected edges, and
that every nonzero vertex has such a neighbour of smaller depth. The depths need not be
shortest-path distances.

The verifier ranges over the positions of the supplied depth list instead of iterating up to the
binary vertex count. In a yes-instance the selected edges connect all vertices, so the number of
vertices is at most the number of edges plus one. This bounds the certificate that `complete`
builds in terms of the length of the instance's encoding.
-/

namespace MetaMathlibExt.Complexity.NPComplete.DegreeBoundedConnectedSubgraphFixedD

open DegreeBoundedConnectedSubgraph
  (DegreeBoundedConnectedSubgraphInstance DegreeBoundedConnectedSubgraphFeasible)
open BitstringEncoding
open Cslib.Complexity.Karp (edgeGraph)
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolyTimeKit

private abbrev Edges := List (ℕ × ℕ)
private abbrev Witness := Edges × List ℕ

-- The vertices `v` and `w` are distinct and `T` lists the edge between them, in either orientation.
private abbrev Joined (T : Edges) (v w : ℕ) : Prop := v ≠ w ∧ ((v, w) ∈ T ∨ (w, v) ∈ T)

-- The verifier's check of the selected edges `T` and the depths `R` against the instance `i`.
private def Valid (d : ℕ) (i : DegreeBoundedConnectedSubgraphInstance) (T : Edges)
    (R : List ℕ) : Prop :=
  WellFormed d i ∧ T.Nodup ∧ (∀ e ∈ T, e ∈ i.2.1) ∧ i.2.2.2 ≤ T.length ∧ R.length = i.1 ∧
  ∀ v ∈ List.range R.length,
    ((List.range R.length).filter fun w => Joined T v w).length ≤ d ∧
    (v = 0 ∨ ∃ w ∈ List.range R.length, R.getD w 0 < R.getD v 0 ∧ Joined T v w)

private theorem adj_iff {n : ℕ} {T : Edges} {v w : Fin n} :
    (edgeGraph n T).Adj v w ↔ Joined T v w := by
  simp [edgeGraph, Fin.val_inj]

open Classical in
private theorem degree_eq {n : ℕ} (T : Edges) (v : Fin n) :
    (edgeGraph n T).degree v = ((List.range n).filter fun w => Joined T v w).length := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Finset.card_map Fin.valEmbedding,
    ← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
  congr 1
  ext w
  simp [adj_iff, Fin.exists_iff, and_left_comm]

private theorem sound {d : ℕ} {i : DegreeBoundedConnectedSubgraphInstance} {T : Edges}
    {R : List ℕ} (h : Valid d i T R) :
    WellFormed d i ∧ DegreeBoundedConnectedSubgraphFeasible i := by
  classical
  obtain ⟨n, E, D, K⟩ := i
  obtain ⟨hw, ht, hsub, hk, hlen, hrows⟩ := h
  obtain rfl : D = d := hw.2
  obtain rfl : R.length = n := hlen
  obtain ⟨e, he⟩ := List.exists_mem_of_length_pos (hw.1.2.2.1.trans_le hk)
  let root : Fin R.length := ⟨0, Nat.zero_lt_of_lt (hw.1.1.2 e (hsub e he)).1⟩
  obtain ⟨S, hp, hs⟩ := List.subperm_of_subset ht hsub
  have hg : edgeGraph R.length S = edgeGraph R.length T := by
    ext u v
    simp only [adj_iff, Joined, hp.mem_iff]
  refine ⟨hw, S, hs, hp.length_eq.symm ▸ hk, ?_⟩
  change (edgeGraph R.length S).Connected ∧ ∀ v, (edgeGraph R.length S).degree v ≤ D
  rw [hg]
  have reach (v : Fin R.length) : (edgeGraph R.length T).Reachable root v := by
    induction hv : R.getD v 0 using Nat.strong_induction_on generalizing v with
    | _ depth ih =>
      rcases (hrows v (List.mem_range.mpr v.isLt)).2 with hz | ⟨w, hw, hlt, ha⟩
      · exact (Fin.ext hz : v = root) ▸ .refl _
      · exact (ih _ (hv ▸ hlt) ⟨w, List.mem_range.mp hw⟩ rfl).trans (adj_iff.mpr ha).symm.reachable
  exact ⟨SimpleGraph.connected_iff_exists_forall_reachable _ |>.mpr ⟨root, reach⟩, fun v =>
    (degree_eq T v).trans_le (hrows v (List.mem_range.mpr v.isLt)).1⟩

-- A binary vertex count can be large, but the number of vertices of a connected graph is at most
-- its number of edges plus one.
private theorem vertices_le {n : ℕ} {T : Edges} (hc : (edgeGraph n T).Connected) :
    n ≤ T.length + 1 := by
  classical
  have h := hc.card_vert_le_card_edgeSet_add_one
  rw [Nat.card_fin, Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card,
    ← Finset.card_map ⟨_, Sym2.map.injective Fin.val_injective⟩] at h
  have hT := List.toFinset_card_le (T.map fun e => s(e.1, e.2))
  rw [List.length_map] at hT
  refine h.trans (Nat.succ_le_succ ((Finset.card_le_card ?_).trans hT))
  rintro _ hm
  obtain ⟨e, he, rfl⟩ := Finset.mem_map.mp hm
  induction e using Sym2.ind with
  | _ u v =>
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, adj_iff] at he
    rw [List.mem_toFinset, List.mem_map]
    rcases he.2 with h | h
    exacts [⟨_, h, rfl⟩, ⟨_, h, Sym2.eq_swap⟩]

-- Use the edges of a feasible subgraph and the distances to zero. The vertex count, and so every
-- depth, is at most the length of the instance's encoding.
private theorem complete {d : ℕ} {i : DegreeBoundedConnectedSubgraphInstance} (hd : 2 ≤ d)
    (hw : WellFormed d i) (hf : DegreeBoundedConnectedSubgraphFeasible i) :
    ∃ c : Witness, Valid d i c.1 c.2 ∧ (bitEncode c).length ≤
      2 * (bitEncode i).length ^ 2 + 2 * (bitEncode i).length := by
  classical
  obtain ⟨n, E, D, K⟩ := i
  obtain ⟨T, hsub, hk, (hc : (edgeGraph n T).Connected), hdeg⟩ := hf
  obtain rfl : D = d := hw.2
  let root : Fin n := ⟨0, Nat.zero_lt_of_lt (hd.trans hw.1.2.1)⟩
  let R := List.ofFn ((edgeGraph n T).dist root)
  have hR (v : Fin n) : R.getD v 0 = (edgeGraph n T).dist root v := by simp [R]
  have hlen : R.length = n := List.length_ofFn
  refine ⟨(T, R), ⟨hw, hw.1.1.1.sublist hsub, fun _ he => hsub.subset he, hk, hlen,
    fun v hv => ?_⟩, ?_⟩
  · simp only [hlen] at hv ⊢
    lift v to Fin n using List.mem_range.mp hv
    refine ⟨(degree_eq T v).symm.trans_le (hdeg v), ?_⟩
    by_cases h : v = root
    · exact Or.inl (congrArg Fin.val h)
    obtain ⟨p, ha, hp⟩ := SimpleGraph.exists_parent hc h
    exact Or.inr ⟨p, List.mem_range.mpr p.isLt, by rw [hR, hR]; omega, adj_iff.mp ha⟩
  · have hn := vertices_le hc
    have hT := length_bitEncode_sublist hsub
    have hE := hsub.length_le.trans (length_le_length_bitEncode E)
    have hl : (bitEncode R).length ≤ n * (2 * n + 1) := by
      refine (length_bitEncode_list_le (m := n) fun a ha => ?_).trans_eq (by rw [hlen])
      obtain ⟨v, rfl⟩ := List.mem_ofFn.mp ha
      obtain ⟨p, hp, he⟩ := hc.exists_path_of_dist root v
      rw [BinaryNatEncoding.length_bitEncode, ← he]
      exact (size_le_self _).trans (by simpa using hp.length_lt.le)
    simp only [length_bitEncode_prod]
    generalize (bitEncode E).length = a at *
    nlinarith

open Classical in
private theorem polyRaw_valid (d : ℕ) :
    PolyRaw fun z : DegreeBoundedConnectedSubgraphInstance × Witness =>
      decide (Valid d z.1 z.2.1 z.2.2) := by
  simp only [Valid, WellFormed, DegreeBoundedConnectedSubgraph.WellFormed, ne_eq,
    ← List.dedup_eq_self, List.decide_forall_mem, List.decide_exists_mem, ← not_lt,
    Bool.decide_and, Bool.decide_or, decide_not]
  fun_prop

/-- **DEGREE-BOUNDED CONNECTED SUBGRAPH belongs to NP for every fixed degree bound `d ≥ 2`.** A
yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem degreeBoundedConnectedSubgraphFixedD_mem_NP (d : ℕ) (hd : 2 ≤ d) :
    degreeBoundedConnectedSubgraphFixedDDec d ∈ Cslib.Complexity.NP := by
  classical
  refine mem_NP_of_polyRaw (α := DegreeBoundedConnectedSubgraphInstance) (β := Witness) ?_ ?_ ?_ ?_
    (P := fun i => WellFormed d i ∧ DegreeBoundedConnectedSubgraphFeasible i) (fun x => ?_)
    (polyRaw_valid d) (fun _ _ h => sound (of_decide_eq_true h))
    (2 * Polynomial.X ^ 2 + 2 * Polynomial.X) ?_
  iterate 2
    · repeat first | exact polyCanonical_nat | apply polyCanonical_prod | apply polyCanonical_list
    · repeat first | exact polyDecodable_nat | apply polyDecodable_prod | apply polyDecodable_list
  · cases h : bitDecode (α := DegreeBoundedConnectedSubgraphInstance) x <;>
      simp [degreeBoundedConnectedSubgraphFixedDDec, h]
  · rintro i ⟨hw, hf⟩
    obtain ⟨c, hc, hl⟩ := complete hd hw hf
    exact ⟨c, decide_eq_true hc, by simpa using hl⟩

end MetaMathlibExt.Complexity.NPComplete.DegreeBoundedConnectedSubgraphFixedD
