/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MultipleChoiceMatchingBipartiteDefs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds

/-!
# Bipartite MULTIPLE CHOICE MATCHING belongs to NP

The verifier checks a proposed matching and one side of a bipartition. It checks that the
edge list is simple and in range, that each class has at most two edges, that `K` is positive
and that `2 * K = |V|`. It tests uniqueness of neighbours in both orientations and compares
class labels on the selected edges. For a well-formed yes-instance, filtering the input edges
and their endpoints gives an accepted certificate whose canonical encoding is at most twice
as long as the canonical encoding of the instance.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MultipleChoiceMatchingBipartite

open MetaMathlibExt BitstringEncoding
open MultipleChoiceMatching (MultipleChoiceMatchingInstance Graph edgeList
  MultipleChoiceMatchingFeasible)
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolyTimeKit

private abbrev Edge := ℕ × ℕ
private abbrev Cert := List Edge × List ℕ

private def arcs (s : List Edge) := s ++ s.map fun e => (e.2, e.1)

private theorem mem_arcs {u v : ℕ} {s : List Edge} :
    (u, v) ∈ arcs s ↔ (u, v) ∈ s ∨ (v, u) ∈ s := by
  simp [arcs, Prod.exists]

private def inputOK (i : MultipleChoiceMatchingInstance) (l : List ℕ) : Bool :=
  decide ((edgeList i).dedup = edgeList i) &&
    (edgeList i).all (fun e => decide (e.1 < i.1 ∧ e.2 < i.1 ∧ e.1 ≠ e.2) &&
      !decide ((e.2, e.1) ∈ edgeList i)) &&
    decide (0 < i.2.2 ∧ 2 * i.2.2 = i.1) &&
    (edgeList i).all (fun e => decide ((e.1 ∈ l ∧ e.2 ∉ l) ∨ (e.1 ∉ l ∧ e.2 ∈ l))) &&
    i.2.1.all (fun e => decide ((i.2.1.filter fun f => f.2.2 = e.2.2).length ≤ 2))

private def check (z : MultipleChoiceMatchingInstance × Cert) : Bool :=
  let i := z.1
  let s := z.2.1
  inputOK i z.2.2 && decide (s.dedup = s) && s.all (fun e => decide (e ∈ edgeList i)) &&
    decide (i.2.2 ≤ s.length) &&
    (arcs s).all (fun e => (arcs s).all fun f => decide (e.1 ≠ f.1 ∨ e.2 = f.2)) &&
    i.2.1.all (fun e => i.2.1.all fun f =>
      !(decide (e.2.2 = f.2.2) && decide ((e.1, e.2.1) ∈ arcs s) &&
        decide ((f.1, f.2.1) ∈ arcs s)) || decide (e = f))

private theorem polyCheck : PolyRaw check := by
  unfold check
  simp only [inputOK, edgeList, arcs, ← not_lt, ne_eq, Bool.decide_and, Bool.decide_or, decide_not]
  fun_prop

variable {i : MultipleChoiceMatchingInstance} {s : List Edge} {l : List ℕ}

private theorem inputOK_iff : inputOK i l = true ↔ WellFormed i ∧
    ∀ e ∈ edgeList i, (e.1 ∈ l ∧ e.2 ∉ l) ∨ (e.1 ∉ l ∧ e.2 ∈ l) := by
  simp only [inputOK, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    List.all_eq_true, decide_eq_true_eq, List.dedup_eq_self, and_assoc]
  constructor
  · rintro ⟨nd, valid, pos, hk, cut, size⟩
    refine ⟨⟨⟨nd, valid, pos⟩, ?_, ?_, hk⟩, cut⟩
    · let A := {u : Fin i.1 | u.val ∈ l}
      apply SimpleGraph.IsBipartiteWith.isBipartite (s := A) (t := Aᶜ)
      refine ⟨disjoint_compl_right, ?_⟩
      rintro u v ⟨-, huv | hvu⟩
      · exact cut _ huv
      · exact (cut _ hvu).elim (fun h => .inr h.symm) (fun h => .inl h.symm)
    · intro c
      by_cases hc : ∃ e ∈ i.2.1, e.2.2 = c
      · obtain ⟨e, he, rfl⟩ := hc
        exact size e he
      · have empty : (i.2.1.filter fun e => e.2.2 = c) = [] :=
          List.filter_eq_nil_iff.mpr fun e he h => hc ⟨e, he, of_decide_eq_true h⟩
        simp [empty]
  · rintro ⟨⟨⟨nd, valid, pos⟩, -, size, hk⟩, cut⟩
    exact ⟨nd, valid, pos, hk, cut, fun e _ => size e.2.2⟩

private theorem check_iff : check (i, s, l) = true ↔
    inputOK i l = true ∧ s.Nodup ∧ (∀ e ∈ s, e ∈ edgeList i) ∧ i.2.2 ≤ s.length ∧
    (∀ e ∈ arcs s, ∀ f ∈ arcs s, e.1 = f.1 → e.2 = f.2) ∧
    (∀ e ∈ i.2.1, ∀ f ∈ i.2.1, e.2.2 = f.2.2 → (e.1, e.2.1) ∈ arcs s →
      (f.1, f.2.1) ∈ arcs s → e = f) := by
  simp only [check, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.eq_false_iff,
    ne_eq, List.all_eq_true, decide_eq_true_eq, List.dedup_eq_self, ← imp_iff_not_or,
    and_imp, and_assoc]

-- Counting the selected edges counts the subgraph edges: no reverse orientation is listed.
private theorem edge_count (hw : WellFormed i) (nd : s.Nodup)
    (hs : ∀ e ∈ s, e ∈ edgeList i) (M : (Graph i).Subgraph)
    (ha : ∀ u v, M.Adj u v ↔ (u.val, v.val) ∈ arcs s) : M.edgeSet.ncard = s.length := by
  let edge := fun e : Edge => s(e.1, e.2)
  have inj : Set.InjOn edge ↑s.toFinset := by
    rintro ⟨a, b⟩ hab ⟨c, d⟩ hcd he
    rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact ((hw.1.2.1 _ (hs _ (List.mem_toFinset.mp hab))).2.2.2
        (hs _ (List.mem_toFinset.mp hcd))).elim
  have eq : Sym2.map Fin.val '' M.edgeSet = edge '' ↑s.toFinset := by
    apply Set.Subset.antisymm
    · rintro _ ⟨e, he, rfl⟩
      induction e using Sym2.ind with
      | mk u v =>
        rcases mem_arcs.mp ((ha u v).mp he) with h | h
        · exact ⟨_, List.mem_toFinset.mpr h, rfl⟩
        · exact ⟨_, List.mem_toFinset.mpr h, Sym2.eq_swap⟩
    · rintro _ ⟨⟨a, b⟩, hab, rfl⟩
      have h := List.mem_toFinset.mp hab
      obtain ⟨hu, hv, -⟩ := hw.1.2.1 _ (hs _ h)
      exact ⟨_, SimpleGraph.Subgraph.mem_edgeSet.mpr
        ((ha ⟨a, hu⟩ ⟨b, hv⟩).mpr (mem_arcs.mpr (.inl h))), rfl⟩
  rw [← Set.ncard_image_of_injective M.edgeSet (Sym2.map.injective Fin.val_injective),
    eq, inj.ncard_image, Set.ncard_coe_finset, List.toFinset_card_of_nodup nd]

private theorem sound (h : check (i, s, l) = true) :
    WellFormed i ∧ MultipleChoiceMatchingFeasible i := by
  obtain ⟨hi, nd, hs, hlen, unique, labels⟩ := check_iff.mp h
  have hw := (inputOK_iff.mp hi).1
  let adj := fun u v : Fin i.1 => (u.val, v.val) ∈ arcs s
  have sub : ∀ {u v}, adj u v → (Graph i).Adj u v := by
    intro u v huv
    rcases mem_arcs.mp huv with h | h
    · exact ⟨fun he => (hw.1.2.1 _ (hs _ h)).2.2.1 (congrArg Fin.val he), .inl (hs _ h)⟩
    · exact ⟨fun he => (hw.1.2.1 _ (hs _ h)).2.2.1 (congrArg Fin.val he.symm), .inr (hs _ h)⟩
  let M : (Graph i).Subgraph := {
    verts := {u | ∃ v, adj u v}
    Adj := adj
    adj_sub := sub
    edge_vert := fun h => ⟨_, h⟩
    symm := ⟨fun _ _ h => mem_arcs.mpr (mem_arcs.mp h).symm⟩ }
  refine ⟨hw, M, ?_, ?_, ?_⟩
  · rintro u ⟨v, hv⟩
    exact ⟨v, hv, fun w hw => Fin.ext (unique (u.val, w.val) hw (u.val, v.val) hv rfl)⟩
  · rw [edge_count hw nd hs M (fun _ _ => Iff.rfl)]
    exact hlen
  · rintro e he f hf eq ⟨_, _, ha⟩ ⟨_, _, hb⟩
    exact labels e he f hf eq ha hb

private def endpoints (es : List Edge) := es.flatMap fun e => [e.1, e.2]

-- The projected pairs and the list of individual endpoints each fit in the triple list.
private theorem cert_length (hs : s.Sublist (edgeList i))
    (hl : l.Sublist (endpoints (edgeList i))) :
    (bitEncode (s, l)).length ≤ 2 * (bitEncode i).length := by
  have bounds : (bitEncode (edgeList i)).length ≤ (bitEncode i.2.1).length ∧
      (bitEncode (endpoints (edgeList i))).length ≤ (bitEncode i.2.1).length := by
    unfold edgeList endpoints
    induction i.2.1 with
    | nil => exact ⟨le_rfl, le_rfl⟩
    | cons e t ih =>
      simp only [List.map_cons, List.flatMap_cons, List.cons_append, List.nil_append,
        length_bitEncode_cons, length_bitEncode_prod]
      omega
  have := (length_bitEncode_sublist hs).trans bounds.1
  have := (length_bitEncode_sublist hl).trans bounds.2
  simp only [length_bitEncode_prod]
  omega

private theorem complete (hw : WellFormed i) (hf : MultipleChoiceMatchingFeasible i) :
    ∃ b, check (i, b) = true ∧ (bitEncode b).length ≤ 2 * (bitEncode i).length := by
  classical
  obtain ⟨M, hm, hk, labels⟩ := hf
  obtain ⟨A, B, cut⟩ := hw.2.1.exists_isBipartiteWith
  let s := (edgeList i).filter fun e => decide (∃ (hu : e.1 < i.1) (hv : e.2 < i.1),
    M.Adj ⟨e.1, hu⟩ ⟨e.2, hv⟩)
  let l := (endpoints (edgeList i)).filter fun x => decide (x ∈ Fin.val '' A)
  have hs : ∀ e ∈ s, e ∈ edgeList i := fun _ h => List.mem_of_mem_filter h
  have nd : s.Nodup := hw.1.1.filter _
  have ha (u v : Fin i.1) : M.Adj u v ↔ (u.val, v.val) ∈ arcs s := by
    rw [mem_arcs]
    have mem (x y : Fin i.1) : (x.val, y.val) ∈ s ↔ (x.val, y.val) ∈ edgeList i ∧ M.Adj x y := by
      simp [s]
    rw [mem, mem]
    constructor
    · intro h
      rcases h.adj_sub with ⟨-, h' | h'⟩
      · exact .inl ⟨h', h⟩
      · exact .inr ⟨h', h.symm⟩
    · exact fun h => h.elim And.right (fun h => h.2.symm)
  have selected {a b : ℕ} (h : (a, b) ∈ arcs s) :
      ∃ (hu : a < i.1) (hv : b < i.1), M.Adj ⟨a, hu⟩ ⟨b, hv⟩ := by
    rcases mem_arcs.mp h with h | h
    · exact of_decide_eq_true (List.mem_filter.mp h).2
    · obtain ⟨hv, hu, h'⟩ := of_decide_eq_true (List.mem_filter.mp h).2
      exact ⟨hu, hv, h'.symm⟩
  refine ⟨(s, l), check_iff.mpr ⟨inputOK_iff.mpr ⟨hw, ?_⟩, nd, hs,
    hk.trans_eq (edge_count hw nd hs M ha), ?_, ?_⟩,
    cert_length List.filter_sublist List.filter_sublist⟩
  · rintro ⟨a, b⟩ hab
    obtain ⟨hu, hv, ne, -⟩ := hw.1.2.1 _ hab
    let u : Fin i.1 := ⟨a, hu⟩
    let v : Fin i.1 := ⟨b, hv⟩
    have mem (x : Fin i.1) (hx : x.val ∈ endpoints (edgeList i)) : x.val ∈ l ↔ x ∈ A := by
      simp [l, hx, Set.mem_image, Fin.val_injective.eq_iff]
    have hu' := mem u (List.mem_flatMap.mpr ⟨_, hab, by simp [u]⟩)
    have hv' := mem v (List.mem_flatMap.mpr ⟨_, hab, by simp [v]⟩)
    have h : (Graph i).Adj u v := ⟨fun e => ne (congrArg Fin.val e), .inl hab⟩
    rcases cut.mem_of_adj h with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact .inl ⟨hu'.mpr ha, fun h => Set.disjoint_left.mp cut.disjoint (hv'.mp h) hb⟩
    · exact .inr ⟨fun h => Set.disjoint_left.mp cut.disjoint (hu'.mp h) ha, hv'.mpr hb⟩
  · rintro ⟨a, b⟩ hab ⟨c, d⟩ hcd (rfl : a = c)
    obtain ⟨_, _, h₁⟩ := selected hab
    obtain ⟨_, _, h₂⟩ := selected hcd
    exact congrArg Fin.val (hm.eq_of_adj_left h₁ h₂)
  · exact fun e he f hf eq he' hf' => labels e he f hf eq (selected he') (selected hf')

/-- **MULTIPLE CHOICE MATCHING belongs to NP for bipartite graphs, classes of at most 2 edges and
`K = |V|/2`.** A yes-instance has a polynomially bounded certificate checkable in polynomial time.
-/
public theorem multipleChoiceMatchingBipartite_mem_NP :
    multipleChoiceMatchingBipartiteDec ∈ Cslib.Complexity.NP := by
  have c := polyCanonical_nat
  have d := polyDecodable_nat
  have ce := polyCanonical_prod c c
  have de := polyDecodable_prod d d
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ MultipleChoiceMatchingFeasible i)
    (polyCanonical_prod c (polyCanonical_prod (polyCanonical_list (polyCanonical_prod c ce)) c))
    (polyDecodable_prod d (polyDecodable_prod (polyDecodable_list (polyDecodable_prod d de)) d))
    (polyCanonical_prod (polyCanonical_list ce) (polyCanonical_list c))
    (polyDecodable_prod (polyDecodable_list de) (polyDecodable_list d))
    ?_ polyCheck (fun _ _ h => sound h) (Polynomial.C 2 * Polynomial.X) ?_
  · intro x
    cases hx : bitDecode (α := MultipleChoiceMatchingInstance) x <;>
      simp [multipleChoiceMatchingBipartiteDec, hx]
  · rintro i ⟨hw, hf⟩
    simpa only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X] using complete hw hf

end MetaMathlibExt.Complexity.NPComplete.MultipleChoiceMatchingBipartite
