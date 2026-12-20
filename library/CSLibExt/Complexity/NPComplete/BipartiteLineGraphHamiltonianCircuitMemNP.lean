/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.BipartiteLineGraphHamiltonianCircuitDefs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import MathlibExt.Combinatorics.SimpleGraph.HamiltonianCycle

/-!
# HAMILTONIAN CIRCUIT on line graphs of bipartite graphs belongs to NP

For a yes-instance on `n` vertices, we list the vertices in cyclic order and give each vertex
a pair of labels: the endpoints of its edge in a bipartite root, with a separate alphabet on
each side. Only equality of labels on the same side matters, so each alphabet needs at most
`n` labels, even if the original root has arbitrarily many isolated vertices. The cycle uses
`n` distinct input edges, so the tour and label table we construct have polynomial encoded
length.

The verifier checks the decoded edge list and tour for repetitions, compares adjacency with
shared labels on every pair of distinct tour vertices, and checks each step including the
closing edge.
-/

namespace MetaMathlibExt.Complexity.NPComplete.BipartiteLineGraphHamiltonianCircuit

open HamiltonianCycleUndirected SimpleGraph
open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

/-- An ordered pair of natural numbers, used for edge endpoints and vertex labels. -/
public abbrev Pair := ℕ × ℕ
private abbrev Certificate := List ℕ × List Pair

variable {n : ℕ}

/-! ### Certificates for bipartite roots -/

/-- Distinct vertices have distinct label pairs and are adjacent exactly when their first
coordinates agree or their second coordinates agree. -/
@[expose] public def Layout (G : SimpleGraph (Fin n)) (f : Fin n → Pair) : Prop :=
  ∀ u v, u ≠ v → f u ≠ f v ∧ (G.Adj u v ↔ (f u).1 = (f v).1 ∨ (f u).2 = (f v).2)

private theorem compress {α : Type} (f : Fin n → α) :
    ∃ g : Fin n → Fin n, ∀ u v, g u = g v ↔ f u = f v := by
  classical
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (Fintype.card_range_le f)
  exact ⟨fun u => e (Set.rangeFactorization f u), fun u v =>
    e.injective.eq_iff.trans Subtype.ext_iff⟩

/-- A line graph on `Fin n` with a finite bipartite root has a layout with both coordinates
of each label strictly below `n`. -/
public theorem labels_of_root {G : SimpleGraph (Fin n)} (h : IsBipartiteLineGraph G) :
    ∃ f : Fin n → Pair, Layout G f ∧ ∀ u, (f u).1 < n ∧ (f u).2 < n := by
  obtain ⟨k, H, ⟨c⟩, ⟨e⟩⟩ := h
  have orient (d : H.edgeSet) : ∃ x y, d.val = s(x, y) ∧ c x = 0 ∧ c y = 1 := by
    obtain ⟨d, hd⟩ := d
    induction d using Sym2.inductionOn with
    | _ x y =>
      have hxy := c.valid ((H.mem_edgeSet).mp hd)
      change ∃ a b, s(x, y) = s(a, b) ∧ c a = 0 ∧ c b = 1
      by_cases hx : c x = 0
      · exact ⟨x, y, rfl, hx, by omega⟩
      · exact ⟨y, x, Sym2.eq_swap, by omega, by omega⟩
  choose l r he hl hr using fun u => orient (e u)
  obtain ⟨a, ha⟩ := compress l
  obtain ⟨b, hb⟩ := compress r
  refine ⟨fun u => (a u, b u), ?_, fun u => ⟨(a u).isLt, (b u).isLt⟩⟩
  intro u v huv
  have hne : e u ≠ e v := e.injective.ne huv
  have disj (i j : Fin n) : l i ≠ r j := fun h => by
    have := congrArg c h
    rw [hl, hr] at this
    contradiction
  constructor
  · intro eq
    have h₁ := (ha u v).mp (Fin.ext (congrArg Prod.fst eq))
    have h₂ := (hb u v).mp (Fin.ext (congrArg Prod.snd eq))
    apply hne
    exact Subtype.ext (by rw [he, he, h₁, h₂])
  · rw [← e.map_adj_iff, lineGraph_adj_iff_exists, and_iff_right hne, he, he]
    simp only [Sym2.mem_iff, Fin.val_inj, ha, hb]
    simp [or_and_right, exists_or, disj, (disj v u).symm]

/-- A layout of a graph on `Fin n` realises it as the line graph of a finite bipartite graph. -/
public theorem root_of_labels {G : SimpleGraph (Fin n)} {f : Fin n → Pair}
    (h : Layout G f) : IsBipartiteLineGraph G := by
  obtain ⟨a, ha⟩ := compress (fun u => (f u).1)
  obtain ⟨b, hb⟩ := compress (fun u => (f u).2)
  let d : Fin n → Sym2 (Fin n ⊕ Fin n) := fun u => s(Sum.inl (a u), Sum.inr (b u))
  let H := fromEdgeSet (Set.range d)
  have bip : H.Colorable 2 := by
    refine ⟨Coloring.mk (Sum.elim (fun _ => 0) (fun _ => 1)) ?_⟩
    intro x y hxy
    obtain ⟨u, hu⟩ := ((fromEdgeSet_adj _).mp hxy).1
    rcases Sym2.eq_iff.mp hu with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  let edge : Fin n → H.edgeSet := fun u => ⟨d u, (fromEdgeSet_adj _).mpr
    ⟨⟨u, rfl⟩, by simp⟩⟩
  have inj : Function.Injective edge := by
    intro u v eq
    by_contra huv
    apply (h u v huv).1
    have hd : d u = d v := congrArg Subtype.val eq
    simpa [d, Sym2.eq_iff, ha, hb, Prod.ext_iff] using hd
  have surj : Function.Surjective edge := by
    rintro ⟨p, hp⟩
    rw [show H = fromEdgeSet (Set.range d) from rfl, edgeSet_fromEdgeSet] at hp
    obtain ⟨u, hu⟩ := hp.1
    exact ⟨u, Subtype.ext hu⟩
  let iso : G ≃g H.lineGraph := {
    toEquiv := Equiv.ofBijective edge ⟨inj, surj⟩
    map_rel_iff' := by
      intro u v
      change H.lineGraph.Adj (edge u) (edge v) ↔ G.Adj u v
      by_cases heq : u = v
      · subst v; simp
      rw [lineGraph_adj_iff_exists, and_iff_right (inj.ne heq), (h u v heq).2]
      simp [edge, d, Sym2.mem_iff, or_and_right, ha, hb]
  }
  let t := Iso.map (Fintype.equivFin _) H
  exact ⟨_, _, Colorable.of_hom t.symm.toHom bip, ⟨iso.trans t.lineGraph⟩⟩

/-! ### Checks on decoded data -/

private def arc (es : List Pair) (i j : ℕ) : Bool :=
  decide (i ≠ j ∧ ((i, j) ∈ es ∨ (j, i) ∈ es))

private theorem arc_iff (es : List Pair) (i j : Fin n) :
    arc es i j = true ↔ (Graph (n, es)).Adj i j := by
  simp only [arc, decide_eq_true_eq, Graph, Cslib.Complexity.Karp.edgeGraph, fromRel_adj,
    ne_eq, Fin.val_inj]

-- Defaulting missing entries gives a total labeling. Soundness needs only its pairwise checks.
private def fit (es labels : List Pair) (i j : ℕ) : Bool :=
  let x := labels.getD i (0, 0)
  let y := labels.getD j (0, 0)
  decide (i = j ∨ x ≠ y ∧ arc es i j = decide (x.1 = y.1 ∨ x.2 = y.2))

private def check (n : ℕ) (es : List Pair) (ws : List ℕ) (labels : List Pair) : Bool :=
  decide (2 < n ∧ es.Nodup ∧
    (∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ es) ∧
    ws.Nodup ∧ ws.length = n ∧ (∀ i ∈ ws, i < n)) &&
  (ws.all fun i => ws.all fun j => fit es labels i j) &&
  (ws.zip (ws.tail ++ [ws.headD 0])).all fun p => arc es p.1 p.2

attribute [local fun_prop] PolyRaw.zip PolyRaw.tail

private theorem polyCheck : PolyRaw (fun z : HamiltonianCycleUndirectedInstance × Certificate =>
    check z.1.1 z.1.2 z.2.1 z.2.2) := by
  simp only [check, fit, arc, ← List.dedup_eq_self, List.decide_forall_mem, ne_eq,
    Bool.decide_and, Bool.decide_or, decide_not]
  fun_prop

private theorem rows_iff {es labels : List Pair} {vs : List (Fin n)} (hm : ∀ u, u ∈ vs) :
    ((vs.map Fin.val).all fun i => (vs.map Fin.val).all (fit es labels i)) = true ↔
      Layout (Graph (n, es)) (fun u => labels.getD u (0, 0)) := by
  simp only [List.all_eq_true, List.forall_mem_map, hm, forall_const, fit, decide_eq_true_eq,
    Fin.val_inj, Layout]
  apply forall_congr' fun u => forall_congr' fun v => ?_
  rw [or_iff_not_imp_left, Bool.eq_iff_iff (a := arc es u v), arc_iff, decide_eq_true_eq]

private theorem tour_iff {es : List Pair} {u : Fin n} {vs : List (Fin n)} :
    let ws := (u :: vs).map Fin.val
    ((ws.zip (ws.tail ++ [ws.headD 0])).all fun p => arc es p.1 p.2) = true ↔
      (u :: (vs ++ [u])).IsChain (Graph (n, es)).Adj := by
  have rot : ((u :: vs).map Fin.val).tail ++ [((u :: vs).map Fin.val).headD 0] =
      (vs ++ [u]).map Fin.val := by simp
  dsimp only
  rw [rot, List.zip_map]
  simp only [List.all_eq_true, List.forall_mem_map, Prod.map_fst, Prod.map_snd, arc_iff]
  suffices ∀ (a : Fin n) (l : List (Fin n)),
      (∀ p ∈ (a :: l).zip (l ++ [u]), (Graph (n, es)).Adj p.1 p.2) ↔
        (a :: (l ++ [u])).IsChain (Graph (n, es)).Adj from this u vs
  intro a l
  induction l generalizing a with
  | nil => simp
  | cons b l ih =>
    simp only [List.cons_append, List.zip_cons_cons, List.forall_mem_cons,
      List.isChain_cons_cons, ih]

/-! ### Soundness and completeness -/

/-- A list of `n` distinct elements of `Fin n` contains every element. -/
public theorem covers {vs : List (Fin n)} (nd : vs.Nodup) (hl : vs.length = n) :
    ∀ u, u ∈ vs := by
  have h := Finset.eq_univ_of_card vs.toFinset (by rw [List.toFinset_card_of_nodup nd,
    Fintype.card_fin, hl])
  intro u
  rw [← List.mem_toFinset, h]
  exact Finset.mem_univ u

private theorem sound {es labels : List Pair} {ws : List ℕ} (h : check n es ws labels = true) :
    WellFormed (n, es) ∧ HamiltonianCycleUndirectedFeasible (n, es) := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h₃, hE, he, hW, hl, hs⟩, hr⟩, ht⟩ := h
  let vs := ws.pmap (fun i h => (⟨i, h⟩ : Fin n)) hs
  have hvs : vs.map Fin.val = ws := by
    rw [List.map_pmap, List.pmap_eq_self]
    exact fun _ _ => rfl
  rw [← hvs] at hr ht hW hl
  rw [List.length_map] at hl
  have nd := List.Nodup.of_map Fin.val hW
  have root := root_of_labels ((rows_iff (covers nd hl)).mp hr)
  refine ⟨⟨⟨by change 0 < n; omega, hE, he⟩, root⟩, h₃, ?_⟩
  obtain ⟨u, l, hv⟩ := List.exists_cons_of_ne_nil (l := vs) (by
    intro eq
    rw [eq, List.length_nil] at hl
    omega)
  rw [hv] at ht nd hl
  have chain := tour_iff.mp ht
  have nd' : (l ++ [u]).Nodup := List.nodup_append_comm.mpr nd
  have hl' : (l ++ [u]).length = n := by simpa using hl
  exact IsHamiltonian.of_cyclic_list _ (u :: (l ++ [u])) (by simp) (by simp) chain nd'
    (covers nd' hl') (by simp only [List.length_cons, hl', Nat.add_sub_cancel]; exact h₃)

private theorem input_bound {es : List Pair} {u : Fin n} {p : (Graph (n, es)).Walk u u}
    (hp : p.IsHamiltonianCycle) : n ≤ es.length := by
  let f : Sym2 (Fin n) → Sym2 ℕ := Sym2.map Fin.val
  have nd := hp.isCycle.isCircuit.isTrail.edges_nodup.map
    (show Function.Injective f from Sym2.map.injective Fin.val_injective)
  have sub : p.edges.map f ⊆ es.map (fun e => s(e.1, e.2)) := by
    intro a ha
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp ha
    induction d using Sym2.inductionOn with
    | _ i j =>
      have he := (Graph (n, es)).mem_edgeSet.mp (p.edges_subset_edgeSet hd)
      rcases ((fromRel_adj _ _ _).mp he).2 with hij | hji
      · exact List.mem_map.mpr ⟨(i, j), hij, rfl⟩
      · exact List.mem_map.mpr ⟨(j, i), hji, Sym2.eq_swap⟩
  simpa [hp.length_eq] using (nd.subperm sub).length_le

private theorem complete {es : List Pair} (hw : WellFormed (n, es))
    (hf : HamiltonianCycleUndirectedFeasible (n, es)) :
    ∃ w : Certificate, check n es w.1 w.2 = true ∧
      (bitEncode w).length ≤ 10 * ((bitEncode (n, es)).length + 1) ^ 2 := by
  have h₃ : 3 ≤ n := hf.1
  obtain ⟨u, p, hp⟩ := hf.2 (by rw [Fintype.card_fin]; exact ne_of_gt (by omega))
  let l := p.dropLast.support.tail
  have hs : u :: l = p.support.dropLast :=
    p.dropLast.cons_tail_support.trans (p.support_dropLast hp.isCycle.not_nil)
  have nd : (u :: l).Nodup := hs.symm ▸ hp.isCycle.nodup_dropLast_support
  have len : (u :: l).length = n := by
    rw [hs, List.length_dropLast, p.length_support, Nat.add_sub_cancel, hp.length_eq,
      Fintype.card_fin]
  obtain ⟨f, layout, bound⟩ := labels_of_root hw.2
  let ws := (u :: l).map Fin.val
  have hws : ∀ i ∈ ws, i < n := List.forall_mem_map.mpr fun v _ => v.isLt
  refine ⟨(ws, List.ofFn f), ?_, ?_⟩
  · simp only [check, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨⟨h₃, hw.1.2.1, hw.1.2.2, nd.map Fin.val_injective, by rw [List.length_map, len],
      hws⟩, (rows_iff (covers nd len)).mpr ?_⟩, tour_iff.mpr ?_⟩
    · have hlabel : (fun i : Fin n => (List.ofFn f).getD i (0, 0)) = f := by
        funext i
        rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
      rwa [hlabel]
    · rw [← List.cons_append, hs, p.dropLast_support_concat]
      exact p.isChain_adj_support
  · have hn := (input_bound hp).trans ((PolyRaw.length_le_encode_list es).trans
      (PolyRaw.length_encode_snd_le (n, es)))
    have small {i : ℕ} (hi : i < n) : (bitEncode i).length ≤ n := by
      rw [BinaryNatEncoding.length_bitEncode]
      exact Nat.size_le.mpr (hi.trans Nat.lt_two_pow_self)
    have ht := PolyRaw.length_encode_list_le ws n (fun i hi => small (hws i hi))
    have hr := PolyRaw.length_encode_list_le (List.ofFn f) (3 * n + 1) (by
      intro e he
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp he
      rw [PolyRaw.length_encode_prod]
      have left := small (bound i).1
      have right := small (bound i).2
      omega)
    rw [List.length_ofFn] at hr
    rw [show ws.length = n by rw [List.length_map, len]] at ht
    rw [PolyRaw.length_encode_prod]
    nlinarith

/-- **HAMILTONIAN CIRCUIT on line graphs of bipartite graphs belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem bipartiteLineGraphHamiltonianCircuit_mem_NP :
    bipartiteLineGraphHamiltonianCircuitDec ∈ Cslib.Complexity.NP := by
  have hc := polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_nat)
  have hd := polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  refine mem_NP_of_polyRaw (polyCanonical_prod polyCanonical_nat hc)
    (polyDecodable_prod polyDecodable_nat hd)
    (polyCanonical_prod (polyCanonical_list polyCanonical_nat) hc)
    (polyDecodable_prod (polyDecodable_list polyDecodable_nat) hd)
    (P := fun i => WellFormed i ∧ HamiltonianCycleUndirectedFeasible i)
    ?_ polyCheck (fun _ _ h => sound h) (Polynomial.C 10 * (Polynomial.X + 1) ^ 2) ?_
  · intro x
    cases hx : bitDecode (α := HamiltonianCycleUndirectedInstance) x <;>
      simp [bipartiteLineGraphHamiltonianCircuitDec, hx]
  · rintro ⟨n, es⟩ ⟨hw, hf⟩
    simpa using complete hw hf

end MetaMathlibExt.Complexity.NPComplete.BipartiteLineGraphHamiltonianCircuit
