/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MinimumMaxFlowSpanningTreeDefs
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds

/-!
# MINIMUM MAX-FLOW SPANNING TREE belongs to NP

The verifier checks that the input is well formed, with `n` vertices and positive bound `B`,
and that the proposed tree lists distinct input edges whose count plus one is `n`. For each
listed edge, a supplied cut must separate its endpoints and no other listed edge's endpoints.
Thus every listed edge is a bridge and the edge count gives a tree. Deleting the edge then
disconnects exactly the pairs across the cut. To check that at most `B` pairs cross, the
verifier enumerates vertices below the proposed edge count plus one, not the binary input `n`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MinimumMaxFlowSpanningTree

open MetaMathlibExt BitstringEncoding SimpleGraph
open ShortestTotalPathLengthSpanningTree (ShortestTotalPathLengthSpanningTreeInstance WellFormed)
open Cslib.Complexity.Karp (edgeGraph)
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolyTimeKit (length_bitEncode_prod length_bitEncode_sublist
  length_bitEncode_list_le)

private abbrev Input := ShortestTotalPathLengthSpanningTreeInstance
private abbrev Edges := List (ℕ × ℕ)
private abbrev Cert := Edges × List (List ℕ)

private def crossingPairs (n : ℕ) (S : List ℕ) : Edges :=
  ((List.range n).product (List.range n)).filter fun p =>
    decide (p.1 < p.2 ∧ ¬ (p.1 ∈ S ↔ p.2 ∈ S))

private def Valid (t : Edges) (n B : ℕ) (e : ℕ × ℕ) (S : List ℕ) : Prop :=
  e.1 ∈ S ∧ e.2 ∉ S ∧ (∀ f ∈ t, f = e ∨ (f.1 ∈ S ↔ f.2 ∈ S)) ∧
  (crossingPairs n S).length ≤ B

private def Accept (i : Input) (w : Cert) : Prop :=
  WellFormed i ∧ w.1.Nodup ∧ w.1.length + 1 = i.1 ∧
  ∀ e ∈ w.1, e ∈ i.2.1 ∧ ∃ S ∈ w.2, Valid w.1 (w.1.length + 1) i.2.2 e S

/-! ### Tree edges and cuts -/

private theorem edge_count {n B : ℕ} {E t : Edges} (hw : WellFormed (n, E, B))
    (hd : t.Nodup) (incl : t ⊆ E) : (edgeGraph n t).edgeSet.ncard = t.length := by
  classical
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, ← edgeFinset_card,
    ← List.toFinset_card_of_nodup hd]
  have bounds (e : ℕ × ℕ) (he : e ∈ t.toFinset) := hw.1.2 e (incl (List.mem_toFinset.mp he))
  symm
  refine Finset.card_bij (fun e he => s((⟨e.1, (bounds e he).1⟩ : Fin n),
    ⟨e.2, (bounds e he).2.1⟩)) ?_ ?_ ?_
  · intro e he
    rw [mem_edgeFinset, mem_edgeSet, edgeGraph, fromRel_adj]
    exact ⟨fun h => (bounds e he).2.2.1 (congrArg Fin.val h), Or.inl (List.mem_toFinset.mp he)⟩
  · intro e he f hf h
    simp only [Sym2.eq_iff, Fin.mk.injEq] at h
    rcases h with h | ⟨h₁, h₂⟩
    · exact Prod.ext h.1 h.2
    · exact ((bounds e he).2.2.2 (by rw [h₁, h₂]; exact incl (List.mem_toFinset.mp hf))).elim
  · intro a
    induction a using Sym2.inductionOn with
    | _ x y =>
      rw [mem_edgeFinset, mem_edgeSet, edgeGraph, fromRel_adj]
      rintro ⟨_, h | h⟩
      · exact ⟨(x.val, y.val), List.mem_toFinset.mpr h, rfl⟩
      · exact ⟨(y.val, x.val), List.mem_toFinset.mpr h, Sym2.eq_swap⟩

/-- In a simple graph on `Fin n`, suppose `S` lists `u` but not `v`, and no edge surviving
deletion of `{u, v}` crosses the cut defined by `S`. Then `u` and `v` are disconnected
after deletion. If the original graph is connected, the flow on `{u, v}` equals the number
of increasing vertex pairs across the cut. -/
private theorem cut_spec {n : ℕ} {G : SimpleGraph (Fin n)} {u v : Fin n} {S : List ℕ}
    (hu : u.val ∈ S) (hv : v.val ∉ S)
    (h : ∀ ⦃x y⦄, (G.deleteEdges {s(u, v)}).Adj x y → (x.val ∈ S ↔ y.val ∈ S)) :
    G.IsBridge s(u, v) ∧ (G.Connected → edgeFlow G u v = (crossingPairs n S).length) := by
  classical
  let D := G.deleteEdges {s(u, v)}
  have same {x y} (r : D.Reachable x y) : x.val ∈ S ↔ y.val ∈ S := by
    rw [reachable_iff_reflTransGen] at r
    induction r with
    | refl => rfl
    | tail _ a ih => exact ih.trans (h a)
  refine ⟨isBridge_iff.mpr (fun r => hv ((same r).mp hu)), fun hc => ?_⟩
  have sides (x) : D.Reachable u x ∨ D.Reachable v x := by
    have r := (reachable_iff_reflTransGen _ _).mp (hc u x)
    induction r with
    | refl => exact Or.inl .rfl
    | @tail y z _ a ih =>
      by_cases he : s(y, z) = s(u, v)
      · rcases Sym2.eq_iff.mp he with ⟨_, rfl⟩ | ⟨_, rfl⟩
        · exact Or.inr .rfl
        · exact Or.inl .rfl
      have b : D.Adj y z := deleteEdges_adj.mpr ⟨a, he⟩
      exact ih.imp (·.trans b.reachable) (·.trans b.reachable)
  have reach (x y : Fin n) (hxy : x.val ∈ S ↔ y.val ∈ S) : D.Reachable x y := by
    rcases sides x with hx | hx <;> rcases sides y with hy | hy
    · exact hx.symm.trans hy
    · exact (hv ((same hy).mpr (hxy.mp ((same hx).mp hu)))).elim
    · exact (hv ((same hx).mpr (hxy.mpr ((same hy).mp hu)))).elim
    · exact hx.symm.trans hy
  have hd : (crossingPairs n S).Nodup := (List.nodup_range.product List.nodup_range).filter _
  rw [edgeFlow, ← List.toFinset_card_of_nodup hd]
  refine Finset.card_bij (fun z _ => (z.1.val, z.2.val)) ?_ ?_ ?_
  · rintro ⟨x, y⟩ hz
    obtain ⟨lt, nr⟩ := (Finset.mem_filter.mp hz).2
    exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨List.mem_product.mpr
      ⟨List.mem_range.mpr x.isLt, List.mem_range.mpr y.isLt⟩,
      decide_eq_true ⟨lt, fun e => nr (reach x y e)⟩⟩)
  · exact fun _ _ _ _ e =>
      Prod.ext (Fin.ext (congrArg Prod.fst e)) (Fin.ext (congrArg Prod.snd e))
  · rintro ⟨x, y⟩ hz
    obtain ⟨hxy, hp⟩ := List.mem_filter.mp (List.mem_toFinset.mp hz)
    obtain ⟨hx, hy⟩ := List.mem_product.mp hxy
    obtain ⟨lt, sep⟩ := of_decide_eq_true hp
    refine ⟨(⟨x, List.mem_range.mp hx⟩, ⟨y, List.mem_range.mp hy⟩), ?_, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt, fun r => sep (same r)⟩

private theorem accept_sound {i : Input} {w : Cert} (h : Accept i w) :
    WellFormed i ∧ MinimumMaxFlowSpanningTreeFeasible i := by
  classical
  obtain ⟨n, E, B⟩ := i
  obtain ⟨t, cs⟩ := w
  obtain ⟨hw, hd, hl, ht⟩ := h
  have incl : t ⊆ E := fun _ he => (ht _ he).1
  let G := edgeGraph n t
  have sub : G ≤ edgeGraph n E := by
    intro x y hxy
    rw [edgeGraph, fromRel_adj]
    rw [show G = edgeGraph n t from rfl, edgeGraph, fromRel_adj] at hxy
    exact ⟨hxy.1, hxy.2.imp (fun h => incl h) (fun h => incl h)⟩
  have per (u v : Fin n) (he : (u.val, v.val) ∈ t) :
      G.IsBridge s(u, v) ∧ (G.Connected → edgeFlow G u v ≤ B) := by
    obtain ⟨S, _, hu, hv, rest, len⟩ := (ht _ he).2
    have still : ∀ ⦃x y⦄, (G.deleteEdges {s(u, v)}).Adj x y → (x.val ∈ S ↔ y.val ∈ S) := by
      intro x y axy
      obtain ⟨adj, ne⟩ := deleteEdges_adj.mp axy
      rcases (fromRel_adj _ _ _).mp adj |>.2 with h | h
      · refine (rest _ h).resolve_left fun eq => ne ?_
        exact Sym2.eq_iff.mpr (.inl
          ⟨Fin.ext (congrArg Prod.fst eq), Fin.ext (congrArg Prod.snd eq)⟩)
      · refine ((rest _ h).resolve_left fun eq => ne ?_).symm
        exact Sym2.eq_iff.mpr (.inr
          ⟨Fin.ext (congrArg Prod.snd eq), Fin.ext (congrArg Prod.fst eq)⟩)
    obtain ⟨br, flow⟩ := cut_spec hu hv still
    refine ⟨br, fun hc => ?_⟩
    rw [flow hc, ← show t.length + 1 = n from hl]
    exact len
  have both (u v : Fin n) (a : G.Adj u v) :
      G.IsBridge s(u, v) ∧ (G.Connected → edgeFlow G u v ≤ B) := by
    rcases (fromRel_adj _ _ _).mp a |>.2 with h | h
    · exact per u v h
    · simpa only [edgeFlow, Sym2.eq_swap (a := v) (b := u)] using per v u h
  have tree : G.IsTree := by
    refine isTree_iff_isAcyclic_and_ncard_edgeSet_add_one_eq_card.mpr
      ⟨isAcyclic_iff_forall_adj_isBridge.mpr fun u v a => (both u v a).1, ?_⟩
    rw [Nat.card_fin, show G = edgeGraph n t from rfl, edge_count hw hd incl]
    exact hl
  exact ⟨hw, G, sub, tree, fun u v a => (both u v a).2 tree.connected⟩

/-! ### Constructing cuts for a feasible spanning tree -/

private theorem one_cut {n B : ℕ} {E t : Edges} (hw : WellFormed (n, E, B)) (incl : t ⊆ E)
    (tree : (edgeGraph n t).IsTree)
    (bound : ∀ u v, (edgeGraph n t).Adj u v → edgeFlow (edgeGraph n t) u v ≤ B)
    (e : ℕ × ℕ) (he : e ∈ t) :
    ∃ S : List ℕ, Valid t n B e S ∧ (bitEncode S).length ≤ n * (2 * n + 1) := by
  classical
  obtain ⟨a, b⟩ := e
  obtain ⟨ha, hb, hab, hrev⟩ := hw.1.2 _ (incl he)
  let u : Fin n := ⟨a, ha⟩
  let v : Fin n := ⟨b, hb⟩
  let G := edgeGraph n t
  let D := G.deleteEdges {s(u, v)}
  have adj : G.Adj u v := (fromRel_adj _ _ _).mpr ⟨fun h => hab (congrArg Fin.val h), .inl he⟩
  have sep : ¬ D.Reachable u v :=
    isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp tree.isAcyclic adj)
  let S := ((Finset.univ.filter (D.Reachable u)).toList.map Fin.val)
  have mem (x : Fin n) : x.val ∈ S ↔ D.Reachable u x := by simp [S, Fin.val_inj]
  have still ⦃x y⦄ (h : D.Adj x y) : x.val ∈ S ↔ y.val ∈ S :=
    (mem x).trans (Iff.trans ⟨(·.trans h.reachable), (·.trans h.reachable.symm)⟩ (mem y).symm)
  have hu := (mem u).mpr .rfl
  have hv : v.val ∉ S := fun h => sep ((mem v).mp h)
  refine ⟨S, ⟨hu, hv, ?_, ?_⟩, ?_⟩
  · rintro ⟨x, y⟩ hf
    by_cases h : (x, y) = (a, b)
    · exact Or.inl h
    right
    obtain ⟨hx, hy, hxy, _⟩ := hw.1.2 _ (incl hf)
    let i : Fin n := ⟨x, hx⟩
    let j : Fin n := ⟨y, hy⟩
    apply still (x := i) (y := j)
    refine deleteEdges_adj.mpr ⟨(fromRel_adj _ _ _).mpr
      ⟨fun h => hxy (congrArg Fin.val h), Or.inl hf⟩, ?_⟩
    change s(i, j) ≠ s(u, v)
    simp only [ne_eq, i, j, u, v, Sym2.eq_iff, Fin.mk.injEq]
    rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact h rfl
    · exact hrev (incl hf)
  · rw [← (cut_spec (G := G) hu hv still).2 tree.connected]
    exact bound u v adj
  · apply bounded_nat_list_encode_length_le
    · simp only [S, List.length_map, Finset.length_toList]
      simpa using (Finset.univ.filter (D.Reachable u)).card_le_univ
    · intro x hx
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
      exact i.isLt

private theorem accept_complete {i : Input} (hw : WellFormed i)
    (hf : MinimumMaxFlowSpanningTreeFeasible i) :
    ∃ w : Cert, Accept i w ∧ (bitEncode w).length ≤ 10 * ((bitEncode i).length + 1) ^ 3 := by
  classical
  obtain ⟨n, E, B⟩ := i
  obtain ⟨G, sub, tree, bound⟩ := hf
  change SimpleGraph (Fin n) at G
  change G ≤ edgeGraph n E at sub
  let t := E.filter fun e => decide (∃ u v, G.Adj u v ∧ (u.val, v.val) = e)
  have incl : t.Sublist E := List.filter_sublist
  have hd : t.Nodup := hw.1.1.filter _
  have mem (u v : Fin n) : (u.val, v.val) ∈ t ↔ (u.val, v.val) ∈ E ∧ G.Adj u v := by
    simp [t, Fin.val_inj]
  have eg : edgeGraph n t = G := by
    ext u v
    rw [edgeGraph, fromRel_adj, mem, mem]
    constructor
    · rintro ⟨_, h | h⟩
      · exact h.2
      · exact h.2.symm
    · intro h
      exact ⟨h.ne, ((fromRel_adj _ _ _).mp (sub h)).2.imp (⟨·, h⟩) (⟨·, h.symm⟩)⟩
  have count := tree.ncard_edgeSet_add_one
  rw [← eg, edge_count hw hd incl.subset, Nat.card_fin] at count
  choose cut valid short using one_cut hw incl.subset (eg.symm ▸ tree) (by rw [eg]; exact bound)
  let cs := t.attach.map fun e => cut e.val e.property
  refine ⟨(t, cs), ⟨hw, hd, count, ?_⟩, ?_⟩
  · intro e he
    refine ⟨incl.subset he, cut e he, List.mem_map.mpr ⟨⟨e, he⟩, List.mem_attach _ _, rfl⟩, ?_⟩
    simpa only [count] using valid e he
  · have hcs : (bitEncode cs).length ≤ cs.length * (2 * (n * (2 * n + 1)) + 1) := by
      apply length_bitEncode_list_le
      intro S hS
      obtain ⟨e, _, rfl⟩ := List.mem_map.mp hS
      exact short e.val e.property
    rw [List.length_map, List.length_attach] at hcs
    let m := (bitEncode (n, E, B)).length
    have hte : (bitEncode t).length ≤ m := by
      have := length_bitEncode_sublist incl
      simp only [m, length_bitEncode_prod]
      omega
    have ht := (PolyRaw.length_le_encode_list t).trans hte
    have hn : n ≤ m + 1 := by omega
    rw [length_bitEncode_prod]
    change 2 * (bitEncode t).length + 1 + (bitEncode cs).length ≤ 10 * (m + 1) ^ 3
    grw [hte, hcs, ht, hn]
    linarith only [Nat.zero_le m, Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3)]

/-! ### Polynomial time on decoded inputs -/

private instance instDecidableAccept (i : Input) (w : Cert) : Decidable (Accept i w) := by
  unfold Accept Valid WellFormed
  infer_instance

private theorem accept_check : PolyRaw (fun z : Input × Cert => decide (Accept z.1 z.2)) := by
  simp only [Accept, WellFormed, Valid, crossingPairs, List.product, List.range_succ,
    ← List.dedup_eq_self, ne_eq, ← Nat.not_lt, List.decide_forall_mem, List.decide_exists_mem,
    Bool.decide_and, Bool.decide_or, Bool.decide_iff_dist, Bool.beq_eq_decide_eq, decide_not]
  fun_prop

/-- **MINIMUM MAX-FLOW SPANNING TREE belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem minimumMaxFlowSpanningTree_mem_NP :
    minimumMaxFlowSpanningTreeDec ∈ Cslib.Complexity.NP := by
  classical
  have ec := polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_nat)
  have ed := polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  refine mem_NP_of_polyRaw
    (P := fun i : Input => WellFormed i ∧ MinimumMaxFlowSpanningTreeFeasible i)
    (polyCanonical_prod polyCanonical_nat (polyCanonical_prod ec polyCanonical_nat))
    (polyDecodable_prod polyDecodable_nat (polyDecodable_prod ed polyDecodable_nat))
    (polyCanonical_prod ec (polyCanonical_list (polyCanonical_list polyCanonical_nat)))
    (polyDecodable_prod ed (polyDecodable_list (polyDecodable_list polyDecodable_nat)))
    (fun x => ?_) accept_check (fun _ _ h => accept_sound (of_decide_eq_true h))
    (Polynomial.C 10 * (Polynomial.X + 1) ^ 3) (fun i hg => ?_)
  · cases hx : bitDecode (α := Input) x <;> simp [minimumMaxFlowSpanningTreeDec, hx]
  · obtain ⟨w, ha, hl⟩ := accept_complete hg.1 hg.2
    exact ⟨w, decide_eq_true ha, by simpa using hl⟩

end MetaMathlibExt.Complexity.NPComplete.MinimumMaxFlowSpanningTree
