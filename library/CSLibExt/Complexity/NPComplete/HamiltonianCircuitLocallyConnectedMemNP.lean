/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.HamiltonianCircuitLocallyConnectedDefs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# HAMILTONIAN CIRCUIT on locally connected graphs belongs to NP

The verifier checks a closing edge index and a Hamiltonian path between its endpoints.
The lift of the vertex list to `Fin n` follows `HamiltonianCycleUndirectedMemNP`.
In each open neighbourhood it looks for a root such that every other vertex has an adjacent
vertex of smaller rank in that neighbourhood. For a well-formed, locally connected graph with
at least three vertices and a Hamiltonian cycle, distances to these roots give an accepted
certificate of polynomial encoded length together with the path and edge index.
-/

namespace MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitLocallyConnected

open MetaMathlibExt BitstringEncoding SimpleGraph
open HamiltonianCycleUndirected (Graph HamiltonianCycleUndirectedInstance
  HamiltonianCycleUndirectedFeasible)
open Cslib.Complexity.PolynomialEncoding FrameLoop

private abbrev Inst := HamiltonianCycleUndirectedInstance
private abbrev Table := List (List ℕ)
private abbrev Cert := ℕ × List ℕ × Table

private def edge (i : Inst) (a b : ℕ) : Bool :=
  decide (a ≠ b ∧ ((a, b) ∈ i.2 ∨ (b, a) ∈ i.2))

private theorem edge_iff (i : Inst) (a b : Fin i.1) :
    edge i a b = true ↔ (Graph i).Adj a b := by
  simp [edge, Graph, Cslib.Complexity.Karp.edgeGraph, fromRel_adj, Fin.ext_iff]

private def localCheck (i : Inst) (c : List ℕ) (d : Table) : Bool :=
  c.all fun v => c.any fun r => edge i v r && c.all fun u =>
    !edge i v u || (decide (u = r) || c.any fun a => edge i v a && edge i u a &&
      decide ((d.getD v []).getD a 0 < (d.getD v []).getD u 0))

private def check (i : Inst) (w : Cert) : Bool :=
  let c := w.2.1
  letI : Decidable (HamiltonianCycleUndirected.WellFormed i) := by
    unfold HamiltonianCycleUndirected.WellFormed; infer_instance
  decide (HamiltonianCycleUndirected.WellFormed i ∧ 3 ≤ i.1 ∧ c.length = i.1 ∧ c.Nodup ∧
    (∀ v ∈ c, v < i.1) ∧ c.IsChain (fun a b => edge i a b = true) ∧
    ((c.headD 0, c.reverse.headD 0), w.1) ∈ i.2.zipIdx) && localCheck i c w.2.2

attribute [local fun_prop] PolyRaw.le PolyRaw.zip PolyRaw.reverse

private theorem polyCheck : PolyRaw (fun z : Inst × Cert => check z.1 z.2) := by
  have chain (i : Inst) (l : List ℕ) : decide (l.IsChain (fun a b => edge i a b = true)) =
      (l.zip (l.drop 1)).all (fun p => edge i p.1 p.2) := by
    induction l using List.twoStepInduction with
    | nil | singleton => simp
    | cons_cons x y l _ ih => simp [List.isChain_cons_cons, Bool.decide_and, ih]
  unfold check HamiltonianCycleUndirected.WellFormed localCheck
  simp only [Bool.decide_and, List.decide_forall_mem, ← List.dedup_eq_self, chain]
  simp only [edge, Bool.decide_and, Bool.decide_or, ne_eq, decide_not]
  fun_prop

private theorem localCheck_iff {i : Inst} {l : List (Fin i.1)} (hl : ∀ v, v ∈ l) (d : Table) :
    localCheck i (l.map Fin.val) d = true ↔ ∀ v, ∃ r, (Graph i).Adj v r ∧
      ∀ u, (Graph i).Adj v u → u = r ∨ ∃ a, (Graph i).Adj v a ∧ (Graph i).Adj u a ∧
        (d.getD v.val []).getD a.val 0 < (d.getD v.val []).getD u.val 0 := by
  simp only [localCheck, List.all_map, List.any_map, Function.comp_def, List.all_eq_true,
    List.any_eq_true, hl, true_and, true_implies, Bool.and_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', ← Bool.not_eq_true, edge_iff, decide_eq_true_eq, Fin.val_inj,
    and_assoc, ← imp_iff_not_or]

private theorem sound (i : Inst) (w : Cert) (h : check i w = true) :
    WellFormed i ∧ HamiltonianCycleUndirectedFeasible i := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.mem_zipIdx_iff_getElem?] at h
  obtain ⟨⟨hw, hn, hlen, hnd, hlt, hchain, he⟩, hd⟩ := h
  let l : List (Fin i.1) := w.2.1.pmap (fun a ha => ⟨a, ha⟩) hlt
  have hm : l.map Fin.val = w.2.1 := by simp [l, List.map_pmap]
  have hl : l.length = i.1 := by simp [l, hlen]
  have hne : l ≠ [] := List.ne_nil_of_length_pos (by omega)
  rw [← hm] at hnd hchain he hd
  simp only [List.isChain_map, edge_iff] at hchain
  let p := Walk.ofSupport l hne hchain
  have hp : p.IsHamiltonian := by
    rw [Walk.isHamiltonian_iff_isPath_and_length_eq, Walk.isPath_def]
    simpa only [p, Walk.support_ofSupport, Walk.length_ofSupport, hl, Fintype.card_fin,
      and_true] using (List.nodup_map_iff Fin.val_injective).mp hnd
  refine ⟨⟨hw, fun v => ?_⟩, hn, hp.isHamiltonian_of_adj ?_ ?_⟩
  · have hall : ∀ u, u ∈ l := by simpa only [p, Walk.support_ofSupport] using hp.mem_support
    obtain ⟨r, hr, step⟩ := (localCheck_iff hall _).mp hd v
    refine (connected_iff_exists_forall_reachable _).mpr ⟨⟨r, hr⟩, fun u => ?_⟩
    induction u using (measure (fun u : (Graph i).neighborSet v =>
      (w.2.2.getD v.val []).getD u.val.val 0)).wf.induction with
    | h u ih =>
      rcases step u u.property with e | ⟨a, ha, hua, hlt⟩
      · exact (Subtype.ext e : u = ⟨r, hr⟩) ▸ Reachable.refl _
      · exact (ih ⟨a, ha⟩ hlt).trans (induce_adj.mpr hua.symm).reachable
  · simp only [List.headD_eq_head?_getD, List.head?_reverse, List.head?_map, List.getLast?_map,
      List.head?_eq_some_head hne, List.getLast?_eq_some_getLast hne, Option.map_some,
      Option.getD_some] at he
    have hm := List.mem_of_getElem? he
    exact ⟨fun e => (hw.2.2 _ hm).2.2.1 (congrArg Fin.val e), Or.inl hm⟩
  · rw [hp.length_eq, Fintype.card_fin]; omega

private theorem ranks (i : Inst) (hw : WellFormed i) :
    ∃ d : Table, (∀ l : List (Fin i.1), (∀ u, u ∈ l) → localCheck i (l.map Fin.val) d = true) ∧
      d.length = i.1 ∧ ∀ row ∈ d, row.length = i.1 ∧ ∀ x ∈ row, x ≤ i.1 := by
  classical
  let r (v : Fin i.1) := (hw.2 v).nonempty.some
  let G (v : Fin i.1) := (Graph i).induce ((Graph i).neighborSet v)
  let D (v u : Fin i.1) := if h : u ∈ (Graph i).neighborSet v then
      (G v).dist ⟨u, h⟩ (r v) else 0
  let d := List.ofFn fun v => List.ofFn (D v)
  refine ⟨d, fun l hl => (localCheck_iff hl d).mpr fun v => ⟨r v, (r v).property, ?_⟩,
    List.length_ofFn, ?_⟩
  · intro u hu
    refine or_iff_not_imp_left.mpr fun e => ?_
    obtain ⟨p, hp⟩ := (hw.2 v).exists_walk_length_eq_dist ⟨u, hu⟩ (r v)
    have hn : ¬p.Nil := fun h => e (congrArg Subtype.val h.eq)
    refine ⟨p.snd, p.snd.property, p.adj_snd hn, ?_⟩
    change u ∈ (Graph i).neighborSet v at hu
    simp only [d, List.getD_eq_getElem?_getD, List.getElem?_ofFn, dite_eq_left (Fin.isLt _),
      Option.getD_some, Fin.eta, D, dite_eq_left p.snd.property, dite_eq_left hu]
    exact (dist_le p.tail).trans_lt (Nat.lt_of_succ_le ((p.length_tail_add_one hn).trans hp).le)
  · intro row hr
    obtain ⟨v, rfl⟩ := List.mem_ofFn.mp hr
    refine ⟨List.length_ofFn, fun x hx => ?_⟩
    obtain ⟨u, rfl⟩ := List.mem_ofFn.mp hx
    unfold D
    split
    · obtain ⟨p, h, e⟩ := (hw.2 v).exists_path_of_dist ⟨u, by assumption⟩ (r v)
      rw [← e]
      exact h.length_lt.le.trans ((Fintype.card_subtype_le _).trans_eq (Fintype.card_fin _))
    · exact Nat.zero_le _

open Polynomial in
/-- **HAMILTONIAN CIRCUIT on locally connected graphs belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem hamiltonianCircuitLocallyConnected_mem_NP :
    hamiltonianCircuitLocallyConnectedDec ∈ Cslib.Complexity.NP := by
  let row : Polynomial ℕ := 2 * X * (2 * X + 1)
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ HamiltonianCycleUndirectedFeasible i)
    (polyCanonical_prod cn (polyCanonical_list (polyCanonical_prod cn cn)))
    (polyDecodable_prod dn (polyDecodable_list (polyDecodable_prod dn dn)))
    (polyCanonical_prod cn (polyCanonical_prod (polyCanonical_list cn)
      (polyCanonical_list (polyCanonical_list cn))))
    (polyDecodable_prod dn (polyDecodable_prod (polyDecodable_list dn)
      (polyDecodable_list (polyDecodable_list dn))))
    ?_ polyCheck sound (2 * X + 1 + (2 * row + 1 + 2 * X * (2 * row + 1))) ?_
  · intro x
    cases hx : bitDecode (α := Inst) x <;> simp [hamiltonianCircuitLocallyConnectedDec, hx]
  rintro i ⟨hw, hn, hf⟩
  have : Nontrivial (Fin i.1) := Fin.nontrivial_iff_two_le.mpr (by omega)
  obtain ⟨a, b, p, hp, he⟩ : ∃ a b, ∃ p : (Graph i).Walk a b, p.IsHamiltonian ∧
      (a.val, b.val) ∈ i.2 := by
    obtain ⟨u, v, q, ha, hq, -⟩ := isHamiltonian_iff_exists_adj_and_isHamiltonian.mp hf
    rcases ha.2 with h | h
    · exact ⟨u, v, q, hq, h⟩
    · exact ⟨v, u, q.reverse, hq.reverse, h⟩
  obtain ⟨j, hj, ej⟩ := List.getElem_of_mem he
  obtain ⟨d, hd, hdl, hr⟩ := ranks i hw
  refine ⟨(j, p.support.map Fin.val, d), ?_, ?_⟩
  · simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.mem_zipIdx_iff_getElem?,
      List.headD_eq_head?_getD, List.head?_reverse, List.head?_map, List.getLast?_map,
      List.head?_eq_some_head p.support_ne_nil, List.getLast?_eq_some_getLast p.support_ne_nil,
      Option.map_some, Option.getD_some, p.head_support, p.getLast_support, List.length_map,
      hp.length_support, Fintype.card_fin, true_and, List.forall_mem_map, List.isChain_map,
      edge_iff]
    exact ⟨⟨hw.1, hn, hp.isPath.support_nodup.map Fin.val_injective, fun u _ => u.isLt,
      p.isChain_adj_support, List.getElem?_eq_some_iff.mpr ⟨hj, ej⟩⟩, hd _ hp.mem_support⟩
  · have hsize := (PolyRaw.length_le_encode_list _).trans (PolyRaw.length_encode_snd_le i)
    -- Every neighbourhood is nonempty, so all vertices occur among the listed endpoints.
    have sub : List.range i.1 ⊆ i.2.map Prod.fst ++ i.2.map Prod.snd := by
      intro v hv
      obtain ⟨u, hu⟩ := (hw.2 ⟨v, List.mem_range.mp hv⟩).nonempty
      exact List.mem_append.mpr (hu.2.imp (fun e => List.mem_map_of_mem e)
        (fun e => List.mem_map_of_mem e))
    have hv : i.1 ≤ 2 * (bitEncode i).length := by
      have := (List.nodup_range.subperm sub).length_le
      simp only [List.length_range, List.length_append, List.length_map] at this
      omega
    have small (x : ℕ) (hx : x ≤ i.1) :=
      (PolyRaw.length_encode_nat_mono hx).trans (PolyRaw.length_encode_fst_le i)
    have bound (l : List ℕ) (hl : l.length = i.1) (h : ∀ x ∈ l, x ≤ i.1) :=
      (PolyRaw.length_encode_list_le l _ (fun x hx => small x (h x hx))).trans
        (Nat.mul_le_mul_right _ (hl ▸ hv : l.length ≤ 2 * (bitEncode i).length))
    simp only [PolyRaw.length_encode_prod (j, _, d), PolyRaw.length_encode_prod (_, d), row,
      eval_add, eval_mul, eval_ofNat, eval_X, eval_one]
    have hj' : (bitEncode j).length ≤ (bitEncode i).length := by
      rw [BinaryNatEncoding.length_bitEncode]
      exact Nat.size_le.mpr ((hj.trans_le hsize).trans Nat.lt_two_pow_self)
    have hc := bound (p.support.map Fin.val) (by simp [hp.length_support])
      (List.forall_mem_map.mpr fun u _ => u.isLt.le)
    have ht := PolyRaw.length_encode_list_le d _ fun l h => bound l (hr l h).1 (hr l h).2
    rw [hdl] at ht
    exact Nat.add_le_add (by omega) (Nat.add_le_add (by omega)
      (ht.trans (Nat.mul_le_mul_right _ hv)))

end MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitLocallyConnected
