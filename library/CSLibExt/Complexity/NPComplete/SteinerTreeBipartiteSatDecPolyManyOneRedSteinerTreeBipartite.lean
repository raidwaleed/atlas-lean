/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import CSLibExt.Complexity.NPComplete.SteinerTreeDefs
public import CSLibExt.Complexity.NPComplete.SteinerTreeBipartiteMemNP

import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness.Reduction
import CSLibExt.Computability.Complexity.Karp.CliqueComplete
import CSLibExt.Computability.Complexity.Karp.CardinalitySubsetSum
import CSLibExt.Computability.Complexity.PolynomialEncoding.FlatMapRange
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.List.Flatten

/-!
# SAT reduces to STEINER TREE IN GRAPHS with unit weights on bipartite graphs

This module proves `satDec_polyManyOneRed_steinerTreeBipartite`: SAT reduces in polynomial time
to STEINER TREE IN GRAPHS with unit weights on bipartite graphs.

The reduction follows the repository's reductions from SAT to CLIQUE, from CLIQUE to INDEPENDENT
SET and from INDEPENDENT SET to VERTEX COVER by a reduction from VERTEX COVER. A graph on the
vertices `0, ..., n - 1` with edges `e_0, ..., e_(m-1)` and bound `k` becomes a bipartite graph.
One side holds the original vertices and a leaf `n`; the other side holds a root `n + 1` and one
vertex per edge. The root is joined to the leaf and to every original vertex, and the vertex of
the edge `{u, v}` is joined to `u` and to `v`. Every edge has weight `1`, the terminals are the
root, the leaf and the edge vertices, and the bound is `k + m + 1`. A vertex cover with at most
`k` vertices gives a connecting edge set with at most `k + m + 1` edges. Conversely, the component
of the root in a connecting edge set with at most `k + m + 1` edges has at most `k + m + 2`
vertices, so it contains at most `k` original vertices, and these cover every edge.

Source: M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
NP-Completeness* (1979), problem [ND12] (not read; unverified).
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.SteinerTreeBipartite

open MetaMathlibExt.Complexity.NPComplete.SteinerTree (SteinerTreeInstance SteinerTreeFeasible)

section Helpers

open BitstringEncoding ComplexityTheory Cslib.Complexity Cslib.Complexity.Karp
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueCorrect
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.FrameMap
open Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyLengthLe)
open Computability (encodeNat decodeNat)

-- The original vertices are below n. The leaf is n and the root is n + 1.
private def terminal (n j : ℕ) : ℕ := n + 2 + j

private def spoke (n v : ℕ) : ℕ × ℕ × ℕ := (v, n + 1, 1)

private def links (n : ℕ) (es : List (ℕ × ℕ)) (j : ℕ) : List (ℕ × ℕ × ℕ) :=
  let e := es[j]?.getD (0, 0)
  [(e.1, terminal n j, 1), (e.2, terminal n j, 1)]

private def gadget (n k : ℕ) (es : List (ℕ × ℕ)) : SteinerTreeInstance :=
  (n + 2 + es.length,
    spoke n n :: ((List.range n).map (spoke n) ++ (List.range es.length).flatMap (links n es)),
    (n + 1) :: n :: (List.range es.length).map (terminal n),
    k + es.length + 1)

variable {n k : ℕ} {es : List (ℕ × ℕ)}

private lemma mem_gadget_edges {e : ℕ × ℕ × ℕ} : e ∈ (gadget n k es).2.1 ↔
    (∃ v ≤ n, e = spoke n v) ∨
      ∃ j : Fin es.length, e = (es[j].1, terminal n j, 1) ∨
        e = (es[j].2, terminal n j, 1) := by
  simp only [gadget, List.mem_cons, List.mem_append, List.mem_map, List.mem_range,
    List.mem_flatMap]
  constructor
  · rintro (rfl | ⟨v, hv, rfl⟩ | ⟨j, hj, he⟩)
    · exact Or.inl ⟨n, le_rfl, rfl⟩
    · exact Or.inl ⟨v, hv.le, rfl⟩
    · exact Or.inr ⟨⟨j, hj⟩, by simpa [links, List.getElem?_eq_getElem hj] using he⟩
  · rintro (⟨v, hv, rfl⟩ | ⟨j, hj⟩)
    · rcases hv.lt_or_eq with h | rfl
      · exact Or.inr (Or.inl ⟨v, h, rfl⟩)
      · exact Or.inl rfl
    · exact Or.inr (Or.inr ⟨j, j.isLt, by
        simpa [links, List.getElem?_eq_getElem j.isLt] using hj⟩)

private lemma bounds_gadget_edge (hes : ∀ e ∈ es, e.1 < e.2 ∧ e.2 < n)
    {e : ℕ × ℕ × ℕ} (he : e ∈ (gadget n k es).2.1) :
    e.1 ≤ n ∧ n < e.2.1 ∧ e.2.1 < (gadget n k es).1 ∧ e.2.2 = 1 := by
  rcases mem_gadget_edges.mp he with ⟨v, hv, rfl⟩ | ⟨j, rfl | rfl⟩
  · simp only [spoke, gadget, and_true]
    omega
  · have h := hes _ (List.getElem_mem j.isLt)
    have hj := j.isLt
    simp only [gadget, terminal, Fin.getElem_fin, and_true]
    omega
  · have h := (hes _ (List.getElem_mem j.isLt)).2
    have hj := j.isLt
    simp only [gadget, terminal, Fin.getElem_fin, and_true]
    omega

private lemma gadget_terminal_bound {t : ℕ} (ht : t ∈ (gadget n k es).2.2.1) :
    t < (gadget n k es).1 := by
  simp only [gadget, List.mem_cons, List.mem_map, List.mem_range] at ht ⊢
  rcases ht with rfl | rfl | ⟨j, hj, rfl⟩
  · omega
  · omega
  · unfold terminal
    omega

private lemma terminal_mem {j : ℕ} (hj : j < es.length) :
    terminal n j ∈ (gadget n k es).2.2.1 :=
  List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩))

private lemma graph_adj_iff {i : SteinerTreeInstance} {T : List (ℕ × ℕ × ℕ)} {a b : Fin i.1} :
    (SteinerTree.Graph i T).Adj a b ↔
      a ≠ b ∧ ∃ e ∈ T, (e.1 = a.val ∧ e.2.1 = b.val) ∨
        (e.1 = b.val ∧ e.2.1 = a.val) := by
  simp only [SteinerTree.Graph, edgeGraph, SimpleGraph.fromRel_adj, List.mem_map,
    Prod.mk.injEq, ← exists_or, ← and_or_left]

private lemma gadget_wellFormed (hes : ∀ e ∈ es, e.1 < e.2 ∧ e.2 < n) :
    WellFormed (gadget n k es) := by
  have hnlinks : ∀ j ∈ List.range es.length, (links n es j).Nodup := by
    intro j hj
    have hj' := List.mem_range.mp hj
    have h := hes _ (List.getElem_mem hj')
    simp [links, List.getElem?_eq_getElem hj', ne_of_lt h.1]
  have hflat : ((List.range es.length).flatMap (links n es)).Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨hnlinks, (List.nodup_range).imp ?_⟩
    intro a b hab
    apply List.disjoint_left.mpr
    intro e ha hb
    have hsecond (j : ℕ) (hj : e ∈ links n es j) : e.2.1 = terminal n j := by
      simp only [links, List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl <;> rfl
    have h := (hsecond a ha).symm.trans (hsecond b hb)
    exact hab (by simpa [terminal] using h)
  have hspoke : Function.Injective (spoke n) := fun _ _ h => congrArg Prod.fst h
  have hterm : Function.Injective (terminal n) := fun _ _ h => Nat.add_left_cancel h
  refine ⟨⟨?_, ?_, ?_, ?_, fun _ => gadget_terminal_bound⟩, ?_, ?_, ?_, ?_⟩
  · simp only [gadget, List.nodup_cons, List.nodup_append, List.mem_append, List.mem_map,
      List.mem_range, List.mem_flatMap]
    have hd (v j : ℕ) : spoke n v ∉ links n es j := by
      simp [links, spoke, terminal]
      omega
    refine ⟨?_, (List.nodup_range).map hspoke, hflat, ?_⟩
    · rintro (⟨v, hv, he⟩ | ⟨j, _, he⟩)
      · exact (Nat.ne_of_lt hv) (hspoke he)
      · exact hd n j he
    · intro e he f hf h
      subst f
      obtain ⟨v, _, rfl⟩ := he
      obtain ⟨j, _, hj⟩ := hf
      exact hd v j hj
  · intro e he
    obtain ⟨ha, hb, hc, hw⟩ := bounds_gadget_edge hes he
    omega
  · intro e he f hf heq
    obtain ⟨ea, eb, _, ew⟩ := bounds_gadget_edge hes he
    obtain ⟨fa, fb, _, fw⟩ := bounds_gadget_edge hes hf
    rcases heq with ⟨h₁, h₂⟩ | ⟨h₁, _⟩
    · exact Prod.ext h₁ (Prod.ext h₂ (ew.trans fw.symm))
    · omega
  · simp only [gadget, List.nodup_cons, List.mem_cons, List.mem_map, List.mem_range]
    refine ⟨?_, ?_, List.nodup_range.map hterm⟩
    · rintro (h | ⟨j, _, h⟩)
      · omega
      · unfold terminal at h
        omega
    · rintro ⟨j, _, h⟩
      simp only [terminal] at h
      omega
  · exact fun e he => (bounds_gadget_edge hes he).2.2.2
  · refine ⟨SimpleGraph.Coloring.mk (fun v => if v.val ≤ n then 0 else 1) ?_⟩
    intro a b hab
    obtain ⟨_, e, he, h⟩ := graph_adj_iff.mp hab
    obtain ⟨hl, hr, _, _⟩ := bounds_gadget_edge hes he
    rcases h with h | h
    · simp [← h.1, ← h.2, hl, not_le.mpr hr]
    · simp [← h.1, ← h.2, hl, not_le.mpr hr]
  · simp [gadget]
  · simp [gadget]

private lemma sum_weights {T : List (ℕ × ℕ × ℕ)} (h : ∀ e ∈ T, e.2.2 = 1) :
    (T.map (fun e => e.2.2)).sum = T.length := by
  induction T with
  | nil => rfl
  | cons e T ih =>
    simp [h e (by simp), ih (fun f hf => h f (List.mem_cons_of_mem _ hf)), Nat.add_comm]

private lemma feasible_of_cover (hes : ∀ e ∈ es, e.1 < e.2 ∧ e.2 < n)
    (S : Finset ℕ) (hS : S.card ≤ k)
    (hc : ∀ e ∈ es, e.1 ∈ S ∨ e.2 ∈ S) :
    SteinerTreeFeasible (gadget n k es) := by
  classical
  let vs := (List.range n).filter (· ∈ S)
  let pick (j : ℕ) :=
    let e := es[j]?.getD (0, 0)
    [(if e.1 ∈ S then e.1 else e.2, terminal n j, 1)]
  let T := spoke n n :: (vs.map (spoke n) ++ (List.range es.length).flatMap pick)
  have ht : T.Sublist (gadget n k es).2.1 := by
    apply List.Sublist.cons_cons
    apply List.Sublist.append (List.filter_sublist.map _)
    apply List.Sublist.flatMap_right
    intro j _
    simp only [pick, links]
    split
    · exact (List.nil_sublist _).cons_cons _
    · exact (List.Sublist.refl _).cons _
  have hvs : vs.length ≤ S.card := by
    have hnvs : vs.Nodup := List.nodup_range.sublist List.filter_sublist
    rw [← List.toFinset_card_of_nodup hnvs]
    apply Finset.card_le_card
    intro v hv
    simpa [vs] using (List.mem_filter.mp (List.mem_toFinset.mp hv)).2
  have hp (js : List ℕ) : (js.flatMap pick).length = js.length := by
    induction js with
    | nil => rfl
    | cons j js ih => simp [pick, ih]
  let root : Fin (gadget n k es).1 := ⟨n + 1, by simp only [gadget]; omega⟩
  have adj {a b : Fin (gadget n k es).1} (hne : a.val ≠ b.val)
      (hm : (a.val, b.val, 1) ∈ T) : (SteinerTree.Graph (gadget n k es) T).Adj a b :=
    graph_adj_iff.mpr ⟨fun h => hne (congrArg Fin.val h), _, hm, Or.inl ⟨rfl, rfl⟩⟩
  have toRoot (t : ℕ) (hm : t ∈ (gadget n k es).2.2.1) :
      (SteinerTree.Graph (gadget n k es) T).Reachable ⟨t, gadget_terminal_bound hm⟩ root := by
    simp only [gadget, List.mem_cons, List.mem_map, List.mem_range] at hm
    rcases hm with rfl | rfl | ⟨j, hj, rfl⟩
    · exact SimpleGraph.Reachable.refl _
    · exact (adj (by simp [root]) (by simp [T, spoke, root])).reachable
    · let e := es[j]
      let v := if e.1 ∈ S then e.1 else e.2
      have he := hes e (List.getElem_mem hj)
      have hv : v < n ∧ v ∈ S := by
        obtain h | h := hc e (List.getElem_mem hj)
        · exact ⟨by simpa [v, h] using he.1.trans he.2, by simp [v, h]⟩
        · exact ⟨by dsimp [v]; split <;> omega, by dsimp only [v]; split <;> assumption⟩
      let V : Fin (gadget n k es).1 := ⟨v, by simp only [gadget]; omega⟩
      have hlink : (v, terminal n j, 1) ∈ T := List.mem_cons_of_mem _
        (List.mem_append_right _ (List.mem_flatMap.mpr ⟨j, List.mem_range.mpr hj, by
          simp [pick, e, v, List.getElem?_eq_getElem hj]⟩))
      have hsp : spoke n v ∈ T := List.mem_cons_of_mem _
        (List.mem_append_left _ (List.mem_map.mpr ⟨v, by simp [vs, hv.1, hv.2], rfl⟩))
      have hlinkAdj := (adj (a := V) (b := ⟨terminal n j, gadget_terminal_bound
        (terminal_mem hj)⟩) (by change v ≠ terminal n j; unfold terminal; omega)
        hlink).symm
      have hspAdj := adj (a := V) (b := root) (by change v ≠ n + 1; omega) hsp
      exact hlinkAdj.reachable.trans hspAdj.reachable
  refine ⟨T, ht, ?_, fun _ => gadget_terminal_bound, ?_⟩
  · rw [sum_weights (fun e he => (bounds_gadget_edge hes (ht.subset he)).2.2.2)]
    simp only [T, List.length_cons, List.length_append, List.length_map, hp, List.length_range,
      gadget]
    omega
  · intro a ha _ b hb _
    exact (toRoot a ha).trans (toRoot b hb).symm

open scoped Sym2 in
private lemma component_card_le {i : SteinerTreeInstance} {T : List (ℕ × ℕ × ℕ)}
    (C : (SteinerTree.Graph i T).ConnectedComponent) : Nat.card C ≤ T.length + 1 := by
  classical
  let f : C → ℕ := fun v => v.val.val
  let ends : ℕ × ℕ × ℕ → Sym2 ℕ := fun e => s(e.1, e.2.1)
  have hinj : Function.Injective f := fun _ _ h => Subtype.ext (Fin.ext h)
  have hsub : C.toSimpleGraph.edgeFinset.image (Sym2.map f) ⊆ T.toFinset.image ends := by
    intro z hz
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
    induction w using Sym2.inductionOn with
    | _ a b =>
      have hadj : C.toSimpleGraph.Adj a b :=
        SimpleGraph.mem_edgeFinset.mp hw
      obtain ⟨_, e, he, h | h⟩ := graph_adj_iff.mp
        ((C.toSimpleGraph_adj a.property b.property).mp hadj)
      · exact Finset.mem_image.mpr ⟨e, List.mem_toFinset.mpr he, by simp [ends, f, h.1, h.2]⟩
      · exact Finset.mem_image.mpr ⟨e, List.mem_toFinset.mpr he, by
          simp only [ends, Sym2.map_mk, f, h.1, h.2]
          exact Sym2.eq_swap⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ (Sym2.map.injective hinj)] at hcard
  have hC := C.connected_toSimpleGraph.card_vert_le_card_edgeSet_add_one
  rw [Nat.card_eq_fintype_card (α := C.toSimpleGraph.edgeSet), ← SimpleGraph.edgeFinset_card] at hC
  have him := Finset.card_image_le (s := T.toFinset) (f := ends)
  have hT := List.toFinset_card_le T
  omega

private lemma cover_of_feasible (hes : ∀ e ∈ es, e.1 < e.2 ∧ e.2 < n)
    (hf : SteinerTreeFeasible (gadget n k es)) :
    ∃ S : Finset (Fin n), S.card ≤ k ∧
      ∀ j : Fin es.length, (∃ v ∈ S, v.val = es[j].1) ∨ (∃ v ∈ S, v.val = es[j].2) := by
  classical
  obtain ⟨T, hT, hcost, _, hconn⟩ := hf
  let i := gadget n k es
  let G := SteinerTree.Graph i T
  let root : Fin i.1 := ⟨n + 1, by simp only [i, gadget]; omega⟩
  let C := G.connectedComponentMk root
  let lift (v : Fin n) : Fin i.1 := ⟨v.val, by have := v.isLt; simp only [i, gadget]; omega⟩
  let S := Finset.univ.filter (fun v : Fin n => lift v ∈ C.supp)
  have memC (t : ℕ) (ht : t ∈ i.2.2.1) : (⟨t, gadget_terminal_bound ht⟩ : Fin i.1) ∈ C.supp :=
    SimpleGraph.ConnectedComponent.sound
      (hconn t ht _ (n + 1) (by simp [gadget]) root.isLt)
  have above (j : Fin (es.length + 2)) : n + j.val ∈ i.2.2.1 := by
    have hj := j.isLt
    rcases lt_or_ge j.val 2 with h | h
    · have hj' : j.val = 0 ∨ j.val = 1 := by omega
      rcases hj' with hj' | hj' <;> simp [i, gadget, hj']
    · have eq : n + j.val = terminal n (j.val - 2) := by unfold terminal; omega
      have h' : j.val - 2 < es.length := by omega
      rw [eq]
      exact terminal_mem h'
  let f : S ⊕ Fin (es.length + 2) → C
    | .inl v => ⟨lift v.val, (Finset.mem_filter.mp v.property).2⟩
    | .inr j => ⟨⟨n + j.val, gadget_terminal_bound (above j)⟩, memC _ (above j)⟩
  have hfinj : Function.Injective f := by
    intro a b h
    have hv := congrArg (fun c : C => c.val.val) h
    cases a <;> cases b
    · exact congrArg Sum.inl (Subtype.ext (Fin.ext hv))
    · rename_i v j
      change v.val.val = n + j.val at hv
      have := v.val.isLt
      omega
    · rename_i j v
      change n + j.val = v.val.val at hv
      have := v.val.isLt
      omega
    · exact congrArg Sum.inr (Fin.ext (Nat.add_left_cancel hv))
  have hcard := Fintype.card_le_of_injective f hfinj
  simp only [Fintype.card_sum, Fintype.card_coe, Fintype.card_fin] at hcard
  have hC := component_card_le C
  rw [Nat.card_eq_fintype_card] at hC
  rw [sum_weights (fun e he => (bounds_gadget_edge hes (hT.subset he)).2.2.2)] at hcost
  refine ⟨S, by simp only [gadget] at hcost; omega, ?_⟩
  intro j
  let t : Fin i.1 := ⟨terminal n j, gadget_terminal_bound (terminal_mem j.isLt)⟩
  have ht : t ∈ C.supp := memC _ (terminal_mem j.isLt)
  have hr : root ∈ C.supp := rfl
  obtain ⟨w⟩ := C.reachable_of_mem_supp ht hr
  have hne : t ≠ root := by
    intro h
    have hn := congrArg Fin.val h
    change terminal n j = n + 1 at hn
    unfold terminal at hn
    omega
  obtain ⟨v, ha, _, _⟩ := SimpleGraph.Walk.not_nil_iff.mp (w.not_nil_of_ne hne)
  have hv := C.mem_supp_of_adj_mem_supp ht ha
  obtain ⟨_, e, he, h⟩ := graph_adj_iff.mp ha
  obtain ⟨hl, _, _, _⟩ := bounds_gadget_edge hes (hT.subset he)
  have htval : n < t.val := by change n < terminal n j; unfold terminal; omega
  have hr' : e.2.1 = terminal n j ∧ e.1 = v.val := by
    rcases h with ⟨h, _⟩ | ⟨h₁, h₂⟩
    · omega
    · exact ⟨h₂, h₁⟩
  rcases mem_gadget_edges.mp (hT.subset he) with ⟨u, _, rfl⟩ | ⟨l, rfl | rfl⟩
  · simp only [spoke, terminal] at hr'
    omega
  all_goals
    have hlj : l = j := Fin.ext (by simp [terminal] at hr'; omega)
    subst l
    have hj := hes _ (List.getElem_mem j.isLt)
    obtain ⟨-, hr2⟩ := hr'
    simp only [Fin.getElem_fin] at hr2 ⊢
    first
    | exact Or.inl ⟨⟨v.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩, hr2.symm⟩
    | exact Or.inr ⟨⟨v.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩, hr2.symm⟩

private lemma cover_iff {bs : List Bool} (hb : bs.length = (pairs n).length) (hk : k ≤ n) :
    (∃ S : Finset (Fin n), S.card = k ∧ (toGraph n bs).IsVertexCover ↑S) ↔
      SteinerTreeFeasible (gadget n k (edgesOfBits n bs)) := by
  constructor
  · rintro ⟨S, hS, hc⟩
    refine feasible_of_cover (fun _ => edge_increasing) (S.image Fin.val)
      ((Finset.card_image_le).trans hS.le) ?_
    intro e he
    have h := edge_increasing he
    let a : Fin n := ⟨e.1, h.1.trans h.2⟩
    let b : Fin n := ⟨e.2, h.2⟩
    have hab : (toGraph n bs).Adj a b := ⟨fun heq => h.1.ne (congrArg Fin.val heq),
      (mem_edges hb h.1 h.2).mp he⟩
    exact (hc hab).imp (fun hm => Finset.mem_image.mpr ⟨a, hm, rfl⟩)
      (fun hm => Finset.mem_image.mpr ⟨b, hm, rfl⟩)
  · intro hf
    obtain ⟨S, hS, hc⟩ := cover_of_feasible (fun _ => edge_increasing) hf
    obtain ⟨U, hU, hUk⟩ := S.exists_superset_card_eq hS (by simpa using hk)
    refine ⟨U, hUk, ?_⟩
    have hit (a b : Fin n) (hlt : a.val < b.val) (hab : (toGraph n bs).Adj a b) :
        a ∈ U ∨ b ∈ U := by
      have he := (mem_edges hb hlt b.isLt).mpr hab.2
      obtain ⟨j, hj, heq⟩ := List.mem_iff_getElem.mp he
      rcases hc ⟨j, hj⟩ with ⟨v, hv, hval⟩ | ⟨v, hv, hval⟩
      · exact Or.inl (hU (Fin.ext (hval.trans (congrArg Prod.fst heq)) ▸ hv))
      · exact Or.inr (hU (Fin.ext (hval.trans (congrArg Prod.snd heq)) ▸ hv))
    intro a b hab
    rcases lt_or_gt_of_ne (show a.val ≠ b.val from fun h => hab.ne (Fin.ext h)) with h | h
    · exact hit a b h hab
    · exact (hit b a h hab.symm).symm

private def unaryStep : Bool → Bool → Bool × List Bool
  | true, true => (true, [true, false])
  | true, false => (false, [false])
  | false, b => (false, [b])

private def unaryFrame : List Bool → List Bool := scan unaryStep (fun _ => []) true

private lemma unaryFrame_eq (d : ℕ) (rest : List Bool) :
    unaryFrame (List.replicate d true ++ false :: rest) =
      delimit (List.replicate d false) ++ rest := by
  have copy : scan unaryStep (fun _ => []) false rest = rest := by
    induction rest with
    | nil => rfl
    | cons b rest ih => simp [scan, unaryStep, ih]
  induction d with
  | zero => simpa [unaryFrame, scan, unaryStep, delimit] using congrArg (false :: ·) copy
  | succ d ih => simpa [unaryFrame, List.replicate_succ, scan, unaryStep, delimit] using ih

private lemma polyUnaryFrame : IsPolyTime unaryFrame := polyScan _ _ _

private lemma polyCount {f : List Bool → List Bool} (hf : IsPolyTime f) :
    IsPolyTime (fun x => encodeNat (f x).length) := by
  simpa only [Function.comp_def, show ∀ x, firstFrame (delimit x) = x by
    intro x
    simpa using firstFrame_delimit x []] using
    (hf.comp CardinalitySubsetSum.polyFramedLength).comp polyFirstFrame

private lemma polyReplicateLength {f : List Bool → List Bool} (hf : IsPolyTime f) :
    IsPolyTime (fun x => List.replicate (f x).length false) := by
  have h (w : List Bool) : scan (fun (_ : Unit) _ => ((), [false])) (fun _ => []) () w =
      List.replicate w.length false := by
    induction w with
    | nil => rfl
    | cons b w ih => simp [scan, ih, List.replicate_succ]
  simpa only [Function.comp_def, h] using
    hf.comp (polyScan (fun (_ : Unit) _ => ((), [false])) (fun _ => []) ())

private def edgeFrame (a b : List Bool) : List Bool :=
  delimit (delimit a ++ (delimit b ++ encodeNat 1))

private lemma bitEncode_pair {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    (a : α) (b : β) : bitEncode (a, b) = delimit (bitEncode a) ++ bitEncode b := rfl

private lemma edgeFrame_eq (a t : ℕ) :
    edgeFrame (encodeNat a) (encodeNat t) = delimit (bitEncode ((a, t, 1) : ℕ × ℕ × ℕ)) := by
  simp only [edgeFrame, bitEncode_pair, BinaryNatEncoding.bitEncode_nat]

private lemma polyEdgeFrame {a b : List Bool → List Bool} (ha : IsPolyTime a)
    (hb : IsPolyTime b) :
    IsPolyTime (fun x => edgeFrame (a x) (b x)) :=
  (polyPack ha (polyPack hb (polyConst (encodeNat 1)))).comp polyDelimit

private def incidenceFrames (x : List Bool) (j : ℕ) : List Bool :=
  let e := frameAt (encodeNat j) (afterFrame x)
  let t := encodeNat (terminal (firstFrame x).length j)
  edgeFrame (firstFrame e) t ++ edgeFrame (afterFrame e) t

private lemma polyIncidenceFrames :
    IsPolyTime (fun x => incidenceFrames (afterFrame x) (firstFrame x).length) := by
  have hx := polyAfterFrame.comp polyFirstFrame
  have he := polyFrameAt (polyCount polyFirstFrame) (polyAfterFrame.comp polyAfterFrame)
  have ht : IsPolyTime (fun x => encodeNat (terminal (firstFrame (afterFrame x)).length
      (firstFrame x).length)) := by
    simpa only [terminal, List.length_append, List.length_cons, List.length_nil,
      Function.comp_apply, Nat.zero_add, Nat.reduceAdd] using
      polyCount (polyAppend (polyAppend hx (polyConst [false, false])) polyFirstFrame)
  exact polyAppend (polyEdgeFrame (he.comp polyFirstFrame) ht)
    (polyEdgeFrame (he.comp polyAfterFrame) ht)

private def assemble (ns ks es : List Bool) : List Bool :=
  let n := ns.length
  let m := (frameMarks es).length
  let rs := delimit (encodeNat (n + 1)) ++ delimit (encodeNat n) ++
    (List.range m).flatMap (fun j => delimit (encodeNat (terminal n j)))
  let ts := edgeFrame (encodeNat n) (encodeNat (n + 1)) ++
    (List.range n).flatMap (fun v => edgeFrame (encodeNat v) (encodeNat (n + 1))) ++
    (List.range m).flatMap (incidenceFrames (delimit ns ++ es))
  delimit (encodeNat (n + 2 + m)) ++
    (delimit ts ++ (delimit rs ++ encodeNat (ks.length + m + 1)))

private lemma polyAssemble {ns ks es : List Bool → List Bool} (hn : IsPolyTime ns)
    (hk : IsPolyTime ks) (he : IsPolyTime es) :
    IsPolyTime (fun x => assemble (ns x) (ks x) (es x)) := by
  have hm := he.comp (polyScan marksStep (fun _ => []) false)
  have hv (a : ℕ) : IsPolyTime (fun x => encodeNat ((ns x).length + a)) := by
    simpa using polyCount (polyAppend hn (polyConst (List.replicate a false)))
  -- The context of the spoke loop is a word of length n.
  have hsp' := hn.comp (polyFlatMapRange (f := fun x v => edgeFrame (encodeNat v)
      (encodeNat (x.length + 1))) (polyReplicateLength
        (show IsPolyTime (fun x : List Bool => x) from ⟨Turing.idComputableInPolyTime bitEncode⟩))
    (polyEdgeFrame (polyCount polyFirstFrame) (by
      simpa using polyCount (polyAppend polyAfterFrame (polyConst [false])))))
  -- Run the incidence loop on the framed vertex count and the edge list.
  have hi' := (polyPack hn he).comp (polyFlatMapRange
    (polyReplicateLength (polyAfterFrame.comp (polyScan marksStep (fun _ => []) false)))
    polyIncidenceFrames)
  have hr := (polyPack hn he).comp (polyFlatMapRange
    (polyReplicateLength (polyAfterFrame.comp (polyScan marksStep (fun _ => []) false)))
    (f := fun x j => delimit (encodeNat (terminal (firstFrame x).length j)))
    (by
      apply IsPolyTime.comp _ polyDelimit
      simpa only [terminal, List.length_append, List.length_cons, List.length_nil,
      Function.comp_apply, Nat.zero_add, Nat.reduceAdd] using
        polyCount (polyAppend (polyAppend (polyAfterFrame.comp polyFirstFrame)
          (polyConst [false, false])) polyFirstFrame)))
  have hcount := polyCount (polyAppend (polyAppend hn (polyConst [false, false])) hm)
  have hbudget := polyCount (polyAppend (polyAppend hk hm) (polyConst [false]))
  have ht := polyAppend (polyAppend (polyEdgeFrame (hv 0) (hv 1)) hsp') hi'
  have hrs := polyAppend (polyAppend ((hv 1).comp polyDelimit) ((hv 0).comp polyDelimit)) hr
  simpa only [assemble, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    frameMarks, List.length_append, List.length_cons, List.length_nil, Nat.add_zero] using
    polyPack hcount (polyPack ht (polyPack hrs hbudget))

private lemma frameAt_pairs (l : List (ℕ × ℕ)) (j : ℕ) (hj : j < l.length) :
    frameAt (encodeNat j) (bitEncode l) = bitEncode l[j] := by
  change (match undelimitBlocks ((l.map bitEncode).map delimit).flatten with
    | some bs => bs.getD (decodeNat (encodeNat j)) []
    | none => []) = _
  rw [undelimitBlocks_flatten_delimit]
  simp only [Computability.decode_encodeNat]
  rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map]

private lemma assemble_encode (ns ks : List Bool) (l : List (ℕ × ℕ)) :
    assemble ns ks (bitEncode l) = bitEncode (gadget ns.length ks.length l) := by
  have hm : (frameMarks (bitEncode l)).length = l.length := by
    change (frameMarks ((l.map bitEncode).map delimit).flatten).length = l.length
    rw [frameMarks_frames, List.length_replicate, List.length_map]
  have encodeList {α : Type} [BitstringEncoding α] (xs : List α) :
      bitEncode xs = xs.flatMap (fun a => delimit (bitEncode a)) := by
    induction xs with
    | nil => rfl
    | cons x xs ih => exact congrArg (delimit (bitEncode x) ++ ·) ih
  have hi : (List.range l.length).flatMap (incidenceFrames (delimit ns ++ bitEncode l)) =
      bitEncode ((List.range l.length).flatMap (links ns.length l)) := by
    rw [encodeList ((List.range l.length).flatMap _), List.flatMap_assoc]
    apply List.flatMap_congr
    intro j hj
    have hj' := List.mem_range.mp hj
    simp only [incidenceFrames, afterFrame_delimit, firstFrame_delimit, frameAt_pairs _ _ hj',
      links, List.getElem?_eq_getElem hj', Option.getD_some, List.flatMap_cons, List.flatMap_nil,
      List.append_nil]
    have ep : bitEncode l[j] = delimit (encodeNat l[j].1) ++ encodeNat l[j].2 := rfl
    rw [ep, firstFrame_delimit, afterFrame_delimit, edgeFrame_eq, edgeFrame_eq]
  simp only [assemble, hm, hi]
  change _ = delimit (encodeNat _) ++
    (delimit (bitEncode (gadget _ _ _).2.1) ++
      (delimit (bitEncode (gadget _ _ _).2.2.1) ++ encodeNat _))
  simp only [gadget, encodeList, List.flatMap_cons, List.flatMap_append, List.flatMap_map,
    List.flatMap_assoc, List.append_assoc, spoke, edgeFrame_eq, BinaryNatEncoding.bitEncode_nat]

private def reduce (x : List Bool) : List Bool :=
  let ks := firstFrame (unaryFrame x)
  let ns := firstFrame (unaryFrame (afterFrame (unaryFrame x)))
  let y := cliqueToDensest x
  if y.isEmpty then [] else if ks.length ≤ ns.length then
    assemble ns ks (firstFrame (afterFrame y)) else []

private lemma polyReduce : IsPolyTime reduce := by
  have hy := Cslib.Complexity.DensestKSubgraph.Internal.CliqueReduction.isPolyTime_cliqueToDensest
  have hk := polyUnaryFrame.comp polyFirstFrame
  have hn := (((polyUnaryFrame.comp polyAfterFrame).comp polyUnaryFrame).comp polyFirstFrame)
  have he := (hy.comp polyAfterFrame).comp polyFirstFrame
  unfold reduce
  simpa only [Function.comp_apply, decide_eq_true_eq] using
    polyIte (hy.comp polyIsEmpty) (polyConst [])
      (polyIte ((polyPair hn hk).comp polyLengthLe) (polyAssemble hn hk he) (polyConst []))

private lemma reduce_encode (n k : ℕ) (bs : List Bool) (hb : bs.length = (pairs n).length) :
    reduce (encodeKG k n bs) =
      if k ≤ n then bitEncode (gadget n k (edgesOfBits n bs)) else [] := by
  have hy : cliqueToDensest (encodeKG k n bs) = delimit (encodeNat n) ++
      (delimit (bitEncode (edgesOfBits n bs)) ++ bitEncode (k, k.choose 2)) := by
    simp only [cliqueToDensest, decodeKG_encodeKG, hb, ↓reduceIte]
    rfl
  have hn : (cliqueToDensest (encodeKG k n bs)).isEmpty = false := by
    rw [hy]
    cases encodeNat n <;> rfl
  unfold reduce
  rw [ite_eq_right (by rw [hn]; decide), hy]
  simp only [encodeKG, unaryFrame_eq, afterFrame_delimit, firstFrame_delimit,
    List.length_replicate, assemble_encode]

private lemma reduce_correct (x : List Bool) :
    vertexCoverDec x = steinerTreeBipartiteDec (reduce x) := by
  classical
  have reject (h : cliqueToDensest x = []) : steinerTreeBipartiteDec (reduce x) = false := by
    rw [show reduce x = [] from by simp [reduce, h]]
    rfl
  cases hx : decodeKG x with
  | none =>
    rw [reject (by simp [cliqueToDensest, hx])]
    exact kgDec_of_decodeKG_eq_none hx
  | some p =>
    obtain ⟨k, n, bs⟩ := p
    rw [decodeKG_eq_some_iff] at hx
    subst x
    rw [Bool.eq_iff_iff, vertexCoverDec, kgDec_encodeKG_eq_true]
    by_cases hb : bs.length = (pairs n).length
    · rw [and_iff_right hb, reduce_encode n k bs hb]
      by_cases hk : k ≤ n
      · rw [ite_eq_left hk, steinerTreeBipartiteDec, bitDecode_bitEncode, decide_eq_true_eq,
          and_iff_right (gadget_wellFormed (fun _ => edge_increasing))]
        exact cover_iff hb hk
      · rw [ite_eq_right hk, show steinerTreeBipartiteDec [] = false from rfl]
        refine iff_of_false ?_ Bool.false_ne_true
        rintro ⟨S, hS, _⟩
        exact hk (by simpa [hS] using Finset.card_le_univ S)
    · rw [reject (by simp [cliqueToDensest, hb])]
      simp [hb]

end Helpers

/-- **SAT reduces to STEINER TREE IN GRAPHS with unit weights on bipartite graphs.** The reduction
is polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [ND12]; Müller and Brandstädt
(1987). -/
public theorem satDec_polyManyOneRed_steinerTreeBipartite :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec steinerTreeBipartiteDec
 := by
  obtain ⟨f, hf, hc⟩ := Cslib.Complexity.Karp.satDec_polyManyOneRed_cliqueDec
  obtain ⟨g, hg, hd⟩ := Cslib.Complexity.Karp.cliqueDec_polyManyOneRed_indSetDec
  obtain ⟨h, hh, he⟩ := Cslib.Complexity.Karp.indSetDec_polyManyOneRed_vertexCoverDec
  exact ⟨fun x => reduce (h (g (f x))), ((hf.comp hg).comp hh).comp polyReduce,
    fun x => (hc x).trans ((hd (f x)).trans ((he _).trans (reduce_correct _)))⟩

end MetaMathlibExt.Complexity.NPComplete.SteinerTreeBipartite
