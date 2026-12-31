/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.MultiCutDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLoops
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# MULTI-CUT belongs to NP

A certificate is a list of vertex labels. The verifier checks that the instance is well formed,
that the source and the terminal of each demand have different labels, and that the edges whose
ends have different labels weigh at most `K` in total. Once those edges are deleted, the labels are
constant along every walk, so no terminal can be reached from its source.

The vertex count can be exponential in the input length. The verifier therefore reads labels only
for the endpoints of the input edges and the vertices of the demands, and a missing label counts as
`0`. Given a multi-cut of weight at most `K` in a well-formed instance, labelling these vertices by
the components that remain after deleting it gives an accepted certificate, of encoded length at
most the square of the length of the instance's canonical encoding.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MultiCut

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

private theorem adj_iff {i : MultiCutInstance} {E : List (ℕ × ℕ × ℕ)} {u v : Fin i.1} :
    (Graph i E).Adj u v ↔ u ≠ v ∧ ((∃ e ∈ E, e.1 = u.val ∧ e.2.1 = v.val) ∨
      ∃ e ∈ E, e.1 = v.val ∧ e.2.1 = u.val) := by
  simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj, List.mem_map,
    Prod.mk.injEq]

-- The endpoints of the edges and the vertices of the demands.
private def verts (i : MultiCutInstance) : List ℕ :=
  (i.2.1.map (fun e => e.1) ++ i.2.1.map fun e => e.2.1) ++
    (i.2.2.1.map (fun p => p.1) ++ i.2.2.1.map fun p => p.2)

-- The label of `v`: the entry of `c` at the first position of `v` in `verts i`, by default `0`.
private def label (i : MultiCutInstance) (c : List ℕ) (v : ℕ) : ℕ := c.getD ((verts i).idxOf v) 0

private def Check (i : MultiCutInstance) (c : List ℕ) : Prop :=
  WellFormed i ∧ (∀ p ∈ i.2.2.1, label i c p.1 ≠ label i c p.2) ∧
    ((i.2.1.filter fun e => label i c e.1 != label i c e.2.1).map fun e => e.2.2).sum ≤ i.2.2.2

private theorem sound {i : MultiCutInstance} {c : List ℕ} (h : Check i c) :
    WellFormed i ∧ MultiCutFeasible i := by
  refine ⟨h.1, _, List.filter_sublist, h.2.2, fun p hp _ _ hr => h.2.1 p hp ?_⟩
  -- An edge that is not deleted joins vertices with equal labels, hence so does every walk.
  have step := Relation.ReflTransGen.lift (p := Eq) (fun v : Fin i.1 => label i c v)
    (fun u v ha => ?_) _ _ ((SimpleGraph.reachable_iff_reflTransGen _ _).mp hr)
  · rwa [Relation.reflTransGen_eq_self] at step
  rw [SimpleGraph.deleteEdges_adj, SimpleGraph.mem_edgeSet, adj_iff, adj_iff] at ha
  obtain ⟨⟨hne, he⟩, hn⟩ := ha
  by_contra hl
  refine hn ⟨hne, he.imp ?_ ?_⟩ <;> rintro ⟨e, he, h₁, h₂⟩ <;>
    refine ⟨e, List.mem_filter.mpr ⟨he, bne_iff_ne.mpr ?_⟩, h₁, h₂⟩ <;> rw [h₁, h₂]
  exacts [hl, Ne.symm hl]

private theorem complete {i : MultiCutInstance} (hw : WellFormed i) (hf : MultiCutFeasible i) :
    ∃ c, Check i c ∧ (bitEncode c).length ≤ (bitEncode i).length ^ 2 := by
  classical
  obtain ⟨C, hc, hcost, hsep⟩ := hf
  let G := (Graph i i.2.1).deleteEdges (Graph i C).edgeSet
  -- Label each vertex by a chosen vertex of its component after the deletion of `C`.
  let rep (v : ℕ) : ℕ := if h : v < i.1 then (Quotient.mk G.reachableSetoid ⟨v, h⟩).out.val else 0
  have hrep {u v : ℕ} (hu : u < i.1) (hv : v < i.1) :
      rep u = rep v ↔ G.Reachable ⟨u, hu⟩ ⟨v, hv⟩ := by
    simp only [rep, hu, hv, dite_true, Fin.val_inj, Quotient.out_inj, Quotient.eq]
    rfl
  have hl {v : ℕ} (hv : v ∈ verts i) : label i ((verts i).map rep) v = rep v := by
    simp [label, List.getD_eq_getElem?_getD, List.getElem?_idxOf hv]
  have he : ∀ e ∈ i.2.1, e.1 ∈ verts i ∧ e.2.1 ∈ verts i := fun e h => by
    simp only [verts, List.mem_append, List.mem_map]
    exact ⟨.inl (.inl ⟨e, h, rfl⟩), .inl (.inr ⟨e, h, rfl⟩)⟩
  have hd : ∀ p ∈ i.2.2.1, p.1 ∈ verts i ∧ p.2 ∈ verts i := fun p h => by
    simp only [verts, List.mem_append, List.mem_map]
    exact ⟨.inr (.inl ⟨p, h, rfl⟩), .inr (.inr ⟨p, h, rfl⟩)⟩
  -- An edge whose ends lie in different components was deleted.
  have hcut {e} (hE : e ∈ i.2.1) (hne : rep e.1 ≠ rep e.2.1) : e ∈ C := by
    obtain ⟨hu, hv, huv⟩ := hw.2.1 e hE
    by_contra hC
    refine hne ((hrep hu hv).mpr (SimpleGraph.Adj.reachable ?_))
    rw [SimpleGraph.deleteEdges_adj, SimpleGraph.mem_edgeSet, adj_iff, adj_iff]
    refine ⟨⟨Fin.ne_of_val_ne huv, .inl ⟨e, hE, rfl, rfl⟩⟩, ?_⟩
    rintro ⟨-, ⟨f, hf, h⟩ | ⟨f, hf, h⟩⟩
    · exact hC (hw.2.2.1 f (hc.subset hf) e hE (.inl h) ▸ hf)
    · exact hC (hw.2.2.1 f (hc.subset hf) e hE (.inr h) ▸ hf)
  refine ⟨(verts i).map rep, ⟨hw, fun p hp h => ?_, ?_⟩, ?_⟩
  · obtain ⟨hs, ht⟩ := hw.2.2.2.1 p hp
    rw [hl (hd p hp).1, hl (hd p hp).2, hrep hs ht] at h
    exact hsep p hp hs ht h
  · obtain ⟨D, hD, hDC⟩ := List.subperm_of_subset (l₂ := C) (hw.1.filter fun e =>
      label i ((verts i).map rep) e.1 != label i ((verts i).map rep) e.2.1) fun e hm => by
        obtain ⟨hE, hne⟩ := List.mem_filter.mp hm
        rw [hl (he e hE).1, hl (he e hE).2, bne_iff_ne] at hne
        exact hcut hE hne
    rw [← (hD.map _).sum_eq]
    exact ((hDC.map _).sum_le_sum fun _ _ => Nat.zero_le _).trans hcost
  · have hE := PolyRaw.length_le_encode_list i.2.1
    have hP := PolyRaw.length_le_encode_list i.2.2.1
    have hr := list_nat_encode_length_le ((verts i).map rep) i.1.size fun v hv => by
      obtain ⟨u, -, rfl⟩ := List.mem_map.mp hv
      refine Nat.size_le_size ?_
      unfold rep
      split
      · exact (Fin.isLt _).le
      · exact Nat.zero_le _
    refine hr.trans (pow_two (bitEncode i).length ▸ Nat.mul_le_mul ?_ ?_) <;>
      simp only [PolyRaw.encode_prod, List.length_append, length_delimit, List.length_map, verts,
        BinaryNatEncoding.length_bitEncode] <;> omega

attribute [local fun_prop] PolyRaw.le PolyRaw.listSum in
open Classical in
private theorem polyCheck : PolyRaw fun q : MultiCutInstance × List ℕ =>
    decide (Check q.1 q.2) := by
  simp only [Check, WellFormed, label, verts, ← List.dedup_eq_self, ne_eq, Bool.decide_and,
    decide_not, List.decide_forall_mem, bne, beq_eq_decide]
  simp only [Decidable.imp_iff_not_or, Bool.decide_and, Bool.decide_or, decide_not]
  fun_prop

/-- **MULTI-CUT belongs to NP.** A yes-instance has a polynomially bounded certificate checkable
in polynomial time. -/
public theorem multiCut_mem_NP :
    multiCutDec ∈ Cslib.Complexity.NP := by
  classical
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  refine mem_NP_of_polyRaw (α := MultiCutInstance) (β := List ℕ)
    (polyCanonical_prod cn (polyCanonical_prod (polyCanonical_list (polyCanonical_prod cn
      (polyCanonical_prod cn cn))) (polyCanonical_prod (polyCanonical_list
      (polyCanonical_prod cn cn)) cn)))
    (polyDecodable_prod dn (polyDecodable_prod (polyDecodable_list (polyDecodable_prod dn
      (polyDecodable_prod dn dn))) (polyDecodable_prod (polyDecodable_list
      (polyDecodable_prod dn dn)) dn)))
    (polyCanonical_list cn) (polyDecodable_list dn)
    (P := fun i => WellFormed i ∧ MultiCutFeasible i) (fun x => ?_) polyCheck
    (fun _ _ h => sound (of_decide_eq_true h)) (Polynomial.X ^ 2) fun i h => ?_
  · cases h : bitDecode (α := MultiCutInstance) x <;> simp [multiCutDec, h]
  · simpa using complete h.1 h.2

end MetaMathlibExt.Complexity.NPComplete.MultiCut
