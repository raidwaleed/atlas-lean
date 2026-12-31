/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.FeedbackVertexSetPerfectEliminationBipartiteDefs
import CSLibExt.Complexity.NPComplete.FeedbackVertexSetBipartite
import CSLibExt.Computability.Complexity.PolynomialEncoding.FueledOracle
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# FEEDBACK VERTEX SET on perfect elimination bipartite graphs belongs to NP

The verifier checks a witness for bipartite FEEDBACK VERTEX SET and its length against the
canonical encoding of the instance. It also checks a list of edges in elimination order. At each
position it excludes the endpoints of preceding edges and tests bisimpliciality using only
endpoints of input edges. Finally, every input edge must meet the list. On a well-formed
FEEDBACK VERTEX SET instance, the labels of a sequence of vertex pairs pass the list checks
exactly when the sequence is a perfect edge elimination ordering.

For a well-formed, feasible instance of the restricted problem, completeness combines a witness
within the bipartite verifier's budget with such an ordering. The ordering has at most twice as
many pairs as the input edge list, and its vertex labels are smaller than the vertex count.
-/

namespace MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetPerfectEliminationBipartite

open MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSet (FeedbackVertexSetInstance Graph)

open MetaMathlibExt BitstringEncoding ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop

private abbrev Edge := ℕ × ℕ
private abbrev Cert := List Bool × List Edge

private def vertices (E : List Edge) : List ℕ := E.flatMap fun e => [e.1, e.2]

private abbrev link (E : List Edge) (a b : ℕ) : Prop := (a, b) ∈ E ∨ (b, a) ∈ E

private def neighbors (E P : List Edge) (u : ℕ) : List ℕ :=
  (vertices E).filter fun x => decide (x ∉ vertices P ∧ link E u x)

private abbrev valid (E R : List Edge) : Prop :=
  (∀ r ∈ R.zipIdx, link E r.1.1 r.1.2 ∧
    r.1.1 ∉ vertices (R.take r.2) ∧ r.1.2 ∉ vertices (R.take r.2) ∧
    ∀ x ∈ neighbors E (R.take r.2) r.1.1, ∀ y ∈ neighbors E (R.take r.2) r.1.2, link E x y) ∧
  ∀ e ∈ E, e.1 ∈ vertices R ∨ e.2 ∈ vertices R

variable {n K : ℕ} {E R : List Edge}

private theorem linked (hw : FeedbackVertexSet.WellFormed (n, E, K)) {a b : ℕ}
    (h : link E a b) : a < n ∧ b < n ∧ a ≠ b ∧ b ∈ vertices E := by
  rcases h with h | h
  · obtain ⟨hu, hv, hd, -⟩ := hw.2 _ h
    exact ⟨hu, hv, hd, List.mem_flatMap.mpr ⟨_, h, by simp⟩⟩
  · obtain ⟨hu, hv, hd, -⟩ := hw.2 _ h
    exact ⟨hv, hu, Ne.symm hd, List.mem_flatMap.mpr ⟨_, h, by simp⟩⟩

private theorem adj_iff (hw : FeedbackVertexSet.WellFormed (n, E, K)) (a b : Fin n) :
    (Graph (n, E, K)).Adj a b ↔ link E a b := by
  change (a ≠ b ∧ link E a b) ↔ _
  exact ⟨And.right, fun h => ⟨fun he => (linked hw h).2.2.1 (congrArg Fin.val he), h⟩⟩

private def labels (e : Fin n × Fin n) : Edge := (e.1, e.2)

private theorem mem_vertices (es : List (Fin n × Fin n)) (x : Fin n) :
    x.val ∈ vertices (es.map labels) ↔ x ∈ endpoints es := by
  simp [vertices, List.mem_flatMap, labels, endpoints, Fin.val_inj]

private theorem characterize (hw : FeedbackVertexSet.WellFormed (n, E, K))
    (es : List (Fin n × Fin n)) :
    valid E (es.map labels) ↔ IsPerfectEdgeEliminationOrdering (Graph (n, E, K)) es := by
  rw [valid, List.forall_mem_iff_getElem]
  simp only [List.length_zipIdx, List.getElem_zipIdx, Nat.zero_add, List.length_map,
    List.getElem_map, ← List.map_take, labels, mem_vertices, neighbors, List.mem_filter,
    decide_eq_true_eq]
  constructor
  · rintro ⟨h, hc⟩
    constructor
    · intro j hj
      obtain ⟨ha, hu, hv, hb⟩ := h j hj
      refine ⟨hu, hv, (adj_iff hw _ _).2 ha, ?_⟩
      intro x hx y hy hux hvy
      have h₁ := (adj_iff hw _ _).1 hux
      have h₂ := (adj_iff hw _ _).1 hvy
      exact (adj_iff hw _ _).2 (hb x ⟨(linked hw h₁).2.2.2, mt (mem_vertices _ x).1 hx, h₁⟩
        y ⟨(linked hw h₂).2.2.2, mt (mem_vertices _ y).1 hy, h₂⟩)
    · intro x y hx hy hadj
      rcases (adj_iff hw _ _).1 hadj with h | h
      · exact (hc _ h).elim (mt (mem_vertices es x).1 hx) (mt (mem_vertices es y).1 hy)
      · exact (hc _ h).elim (mt (mem_vertices es y).1 hy) (mt (mem_vertices es x).1 hx)
  · rintro ⟨h, hc⟩
    constructor
    · intro j hj
      obtain ⟨hu, hv, ha, hb⟩ := h j hj
      refine ⟨(adj_iff hw _ _).1 ha, hu, hv, ?_⟩
      rintro x ⟨-, hx, h₁⟩ y ⟨-, hy, h₂⟩
      let u : Fin n := ⟨x, (linked hw h₁).2.1⟩
      let v : Fin n := ⟨y, (linked hw h₂).2.1⟩
      exact (adj_iff hw u v).1 (hb u (mt (mem_vertices _ u).2 hx) v (mt (mem_vertices _ v).2 hy)
        ((adj_iff hw _ u).2 h₁) ((adj_iff hw _ v).2 h₂))
    · intro e he
      obtain ⟨hu, hv, -⟩ := hw.2 _ he
      let x : Fin n := ⟨e.1, hu⟩
      let y : Fin n := ⟨e.2, hv⟩
      by_contra! hn
      exact hc x y (mt (mem_vertices es x).2 hn.1) (mt (mem_vertices es y).2 hn.2)
        ((adj_iff hw _ _).2 (.inl he))

private theorem sound (hw : FeedbackVertexSet.WellFormed (n, E, K)) (h : valid E R) :
    ∃ es, IsPerfectEdgeEliminationOrdering (Graph (n, E, K)) es := by
  have bounds (e : {e // e ∈ R}) : e.val.1 < n ∧ e.val.2 < n := by
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp e.property
    have hr : (e.val, j) ∈ R.zipIdx := List.mk_mem_zipIdx_iff_getElem?.2 hj
    obtain ⟨hu, hv, -⟩ := linked hw (h.1 _ hr).1
    exact ⟨hu, hv⟩
  let liftEdge (e : {e // e ∈ R}) : Fin n × Fin n :=
    (⟨e.val.1, (bounds e).1⟩, ⟨e.val.2, (bounds e).2⟩)
  refine ⟨R.attach.map liftEdge, (characterize hw _).mp ?_⟩
  rw [List.map_map, show labels ∘ liftEdge = Subtype.val from rfl, List.attach_map_subtype_val]
  exact h

private theorem order_length {es : List (Fin n × Fin n)}
    (ho : IsPerfectEdgeEliminationOrdering (Graph (n, E, K)) es) :
    es.length ≤ 2 * E.length := by
  have nd : (es.map labels).Nodup := by
    rw [List.nodup_iff_pairwise_ne, List.pairwise_map, List.pairwise_iff_getElem]
    intro i j hi hj hij he
    have ht : i < (es.take j).length := by simp [hi, hij]
    apply (ho.1 j hj).1
    refine ⟨_, List.getElem_mem ht, .inl ?_⟩
    rw [List.getElem_take]
    exact Fin.ext (congrArg Prod.fst he.symm)
  have sub : es.map labels ⊆ E ++ E.map Prod.swap := by
    intro e he
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp he
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha
    have ha := (ho.1 j hj).2.2.1
    rw [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj] at ha
    rcases ha.2 with hm | hm
    · exact List.mem_append_left _ hm
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨_, hm, rfl⟩)
  simpa [two_mul] using nd.length_le_of_subset sub

private theorem complete (hw : FeedbackVertexSet.WellFormed (n, E, K))
    {es : List (Fin n × Fin n)} (ho : IsPerfectEdgeEliminationOrdering (Graph (n, E, K)) es) :
    ∃ rs, valid E rs ∧ (bitEncode rs).length ≤
      2 * (bitEncode (n, E, K)).length * (6 * (bitEncode (n, E, K)).length + 3) := by
  refine ⟨es.map labels, (characterize hw es).mpr ho, ?_⟩
  let N := (bitEncode (n, E, K)).length
  have hn : (bitEncode n).length ≤ N := PolyRaw.length_encode_fst_le (n, E, K)
  have hl : E.length ≤ N := (PolyRaw.length_le_encode_list E).trans
    ((PolyRaw.length_encode_fst_le (E, K)).trans (PolyRaw.length_encode_snd_le (n, E, K)))
  refine (PolyRaw.length_encode_list_le _ (3 * N + 1) ?_).trans ?_
  · intro e he
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp he
    have h₁ := (PolyRaw.length_encode_nat_mono a.1.isLt.le).trans hn
    have h₂ := (PolyRaw.length_encode_nat_mono a.2.isLt.le).trans hn
    rw [PolyRaw.length_encode_prod]
    dsimp only [labels]
    omega
  · rw [List.length_map, show 2 * (3 * N + 1) + 1 = 6 * N + 3 by omega]
    exact Nat.mul_le_mul_right _ ((order_length ho).trans (Nat.mul_le_mul_left 2 hl))

private theorem testValid : PolyRaw (fun z : List Edge × List Edge => decide (valid z.1 z.2)) := by
  unfold valid
  simp only [List.decide_forall_mem, Bool.decide_and, Bool.decide_or, decide_not]
  unfold neighbors link vertices
  simp only [Bool.decide_and, Bool.decide_or, decide_not]
  fun_prop

open FeedbackVertexSetBipartite (feedbackVertexSetBipartite_mem_NP feedbackVertexSetBipartiteDec)

/-- **FEEDBACK VERTEX SET IN PERFECT ELIMINATION BIPARTITE GRAPHS belongs to NP.** A yes-instance
has a polynomially bounded certificate checkable in polynomial time. -/
public theorem feedbackVertexSetPerfectEliminationBipartite_mem_NP :
    feedbackVertexSetPerfectEliminationBipartiteDec ∈ Cslib.Complexity.NP := by
  classical
  obtain ⟨p, V, hv, hV⟩ := feedbackVertexSetBipartite_mem_NP
  have enc : PolyRaw (fun i : FeedbackVertexSetInstance => bitEncode i) :=
    ⟨bitEncode, Fueled.isPolyTime_bitEncode, fun _ => rfl⟩
  have check : PolyRaw (fun z : FeedbackVertexSetInstance × Cert =>
      decide (z.2.1.length ≤ p.eval (bitEncode z.1).length) &&
      V (bitEncode z.1, z.2.1) && decide (valid z.1.2.1 z.2.2)) := by
    have hi : PolyRaw (fun z : FeedbackVertexSetInstance × Cert => bitEncode z.1) :=
      PolyRaw.fst.comp enc
    have edges : PolyRaw (fun z : FeedbackVertexSetInstance × Cert => (z.1.2.1, z.2.2)) := by
      fun_prop
    exact PolyRaw.and_comp (PolyRaw.and_comp
      (PolyRaw.le (PolyRaw.length_comp PolyRaw.snd_fst) (PolyRaw.polyEval p hi.length_comp))
      ((hi.pair PolyRaw.snd_fst).comp (PolyRaw.of_bitsPair hv))) (edges.comp testValid)
  have ec := polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_nat)
  have ed := polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  refine mem_NP_of_polyRaw
    (polyCanonical_prod polyCanonical_nat (polyCanonical_prod ec polyCanonical_nat))
    (polyDecodable_prod polyDecodable_nat (polyDecodable_prod ed polyDecodable_nat))
    (polyCanonical_prod (polyCanonical_list polyCanonical_bool) ec)
    (polyDecodable_prod (polyDecodable_list polyDecodable_bool) ed)
    (P := fun i => WellFormed i ∧ FeedbackVertexSet.FeedbackVertexSetFeasible i)
    (fun x => ?_) check (fun i t ht => ?_)
    (6 * p + 1 + 2 * Polynomial.X * (6 * Polynomial.X + 3)) (fun i hg => ?_)
  · cases h : bitDecode (α := FeedbackVertexSetInstance) x <;>
      simp [feedbackVertexSetPerfectEliminationBipartiteDec, h]
  · obtain ⟨n, E, K⟩ := i
    simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
    have h := (hV (bitEncode (n, E, K))).mpr ⟨t.1, ht.1.1, ht.1.2⟩
    simp only [feedbackVertexSetBipartiteDec, bitDecode_bitEncode, decide_eq_true_eq] at h
    exact ⟨⟨h.1, h.1.2, sound h.1.1 ht.2⟩, h.2⟩
  · obtain ⟨n, E, K⟩ := i
    obtain ⟨⟨hwf, _, es, ho⟩, hfeas⟩ := hg
    obtain ⟨b, hl, ha⟩ := (hV (bitEncode (n, E, K))).mp (by
      simpa only [feedbackVertexSetBipartiteDec, bitDecode_bitEncode, decide_eq_true_eq]
        using And.intro hwf hfeas)
    obtain ⟨rs, hr, hb⟩ := complete hwf.1 ho
    refine ⟨(b, rs), ?_, ?_⟩
    · simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨hl, ha⟩, hr⟩
    rw [PolyRaw.length_encode_prod, length_bitEncode_bits]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X,
      Polynomial.eval_one]
    omega

end MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetPerfectEliminationBipartite
