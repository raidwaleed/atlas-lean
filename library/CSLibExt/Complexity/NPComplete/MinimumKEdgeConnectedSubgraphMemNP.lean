/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MinimumKEdgeConnectedSubgraphDefs
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLoops
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import MathlibExt.Combinatorics.SimpleGraph.MengerEdge
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# MINIMUM K-EDGE-CONNECTED SUBGRAPH belongs to NP

The certificate lists at most `B` input edges and, for each vertex other than `0`, gives `K`
edge-disjoint routes from `0` to that vertex. The verifier checks that the instance is well formed,
checks consecutive endpoints and compares edges without regard to orientation. A deletion
separating a vertex from `0` must hit every one of its routes. Conversely, the edge form of
Menger's theorem supplies simple paths, and connectedness bounds the binary vertex count by one
plus the number of listed edges.

All loops run over lists actually present in the input or certificate, not over ranges given by
binary numbers.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MinimumKEdgeConnectedSubgraph

open MinimumKConnectedSubgraph (MinimumKConnectedSubgraphInstance Graph WellFormed)
open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.Karp (edgeGraph)
open Cslib.Complexity.PolyTimeKit (size_le_self)
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MathlibExt.Combinatorics.SimpleGraph.MengerEdgeWanted

private abbrev Edge := ℕ × ℕ
private abbrev Routes := List (List Edge)
private abbrev Cert := List Edge × List Routes

private def unordered (e : Edge) := s(e.1, e.2)

/-- Each step of `p` is an edge of `T` in one of its two orientations, the first step starts at
`0`, each later step starts where the one before it ends, and the last step ends at `v`. The empty
list is a route exactly when `v = 0`. -/
private def route (T : List Edge) (v : ℕ) (p : List Edge) : Prop :=
  (∀ q ∈ ((0, 0) :: p).zip (p ++ [(v, v)]), q.1.2 = q.2.1) ∧
    ∀ e ∈ p, ∃ f ∈ T, unordered e = unordered f

/-- The list `ps` has `k` entries, all routes to `v`, and entries at different positions share no
edge in either orientation. -/
private def fan (T : List Edge) (k v : ℕ) (ps : Routes) : Prop :=
  ps.length = k ∧ (∀ p ∈ ps, route T v p) ∧
    ∀ p ∈ ps.zipIdx, ∀ q ∈ ps.zipIdx, p.2 = q.2 ∨ ∀ e ∈ p.1, ∀ f ∈ q.1, unordered e ≠ unordered f

/-- The instance is well formed, the list `c.1` consists of at most `B` input edges, and `c.2` has
one entry for each vertex; the entry of each vertex other than `0` is a fan of `K` routes. -/
private def valid (i : MinimumKConnectedSubgraphInstance) (c : Cert) : Prop :=
  WellFormed i ∧ c.1.length ≤ i.2.2.2 ∧ (∀ e ∈ c.1, e ∈ i.2.1) ∧
    c.2.length = i.1 ∧ ∀ r ∈ c.2.zipIdx, r.2 = 0 ∨ fan c.1 i.2.2.1 r.2 r.1

private instance instDecidableFan (T : List Edge) (k v : ℕ) (ps : Routes) :
    Decidable (fan T k v ps) := by
  unfold fan route unordered
  infer_instance

private instance instDecidableValid (i : MinimumKConnectedSubgraphInstance) (c : Cert) :
    Decidable (valid i c) := by
  unfold valid WellFormed
  infer_instance

/-! ### From a certificate to a spanning subgraph -/

private theorem card_edgeGraph_le (n : ℕ) (T : List Edge) :
    (edgeGraph n T).edgeSet.ncard ≤ T.length := by
  rw [← Set.ncard_image_of_injective _ (Sym2.map.injective (@Fin.val_injective n))]
  have sub : Sym2.map Fin.val '' (edgeGraph n T).edgeSet ⊆ ↑(T.map unordered).toFinset := by
    rintro _ ⟨e, he, rfl⟩
    induction e using Sym2.inductionOn with
    | _ a b =>
      rw [SimpleGraph.mem_edgeSet, edgeGraph, SimpleGraph.fromRel_adj] at he
      rw [Finset.mem_coe, List.mem_toFinset, List.mem_map, Sym2.map_mk]
      rcases he.2 with h | h
      · exact ⟨_, h, rfl⟩
      · exact ⟨_, h, Sym2.eq_swap⟩
  refine (Set.ncard_le_ncard sub).trans ?_
  rw [Set.ncard_coe_finset]
  simpa only [List.length_map] using (T.map unordered).toFinset_card_le

private theorem route.hit {n a : ℕ} {T : List Edge} {u v : Fin n} {p : List Edge}
    (hb : ∀ e ∈ T, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2)
    (h : ∀ q ∈ ((a, u.val) :: p).zip (p ++ [(v.val, v.val)]), q.1.2 = q.2.1)
    (hp : ∀ e ∈ p, ∃ f ∈ T, unordered e = unordered f) {S : Set (Sym2 (Fin n))}
    (hn : ¬ ((edgeGraph n T).deleteEdges S).Reachable u v) :
    ∃ e ∈ p, ∃ d ∈ S, unordered e = Sym2.map Fin.val d := by
  induction p generalizing a u with
  | nil =>
    have huv : u = v := Fin.ext (by simpa using h)
    subst v
    exact (hn .rfl).elim
  | cons e p ih =>
    rw [List.cons_append, List.zip_cons_cons, List.forall_mem_cons] at h
    obtain ⟨f, hf, he⟩ := hp e List.mem_cons_self
    obtain ⟨ha, hb', hne⟩ := hb f hf
    rw [unordered, unordered, Sym2.eq_iff] at he
    have hv : e.2 < n := he.elim (fun h => h.2.symm ▸ hb') (fun h => h.2.symm ▸ ha)
    let w : Fin n := ⟨e.2, hv⟩
    have hu : u.val = e.1 := h.1
    by_cases hs : s(u, w) ∈ S
    · exact ⟨e, List.mem_cons_self, _, hs, by rw [Sym2.map_mk, hu]; rfl⟩
    have hadj : (edgeGraph n T).Adj u w := by
      rw [edgeGraph, SimpleGraph.fromRel_adj, Ne, Fin.ext_iff, hu]
      change e.1 ≠ e.2 ∧ ((e.1, e.2) ∈ T ∨ (e.2, e.1) ∈ T)
      rcases he with ⟨hx, hy⟩ | ⟨hx, hy⟩
      · rw [hx, hy]; exact ⟨hne, Or.inl hf⟩
      · rw [hx, hy]; exact ⟨Ne.symm hne, Or.inr hf⟩
    have hstep := (SimpleGraph.deleteEdges_adj.mpr ⟨hadj, hs⟩).reachable
    obtain ⟨a, ha', he'⟩ := ih (a := e.1) (u := w) h.2
      (fun a ha => hp a (List.mem_cons_of_mem _ ha))
      (fun hr => hn (hstep.trans hr))
    exact ⟨a, List.mem_cons_of_mem _ ha', he'⟩

private theorem fan.reach {n k : ℕ} {T : List Edge} {v : Fin n} {ps : Routes}
    (hn : 0 < n) (hb : ∀ e ∈ T, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) (h : fan T k v.val ps) :
    (edgeGraph n T).IsEdgeReachable k ⟨0, hn⟩ v := by
  classical
  obtain ⟨rfl, hr, hd⟩ := h
  intro S hs
  by_contra hn'
  have hit (i : Fin ps.length) : ∃ d : S, ∃ e ∈ ps.get i, unordered e = Sym2.map Fin.val d.val := by
    obtain ⟨hc, he⟩ := hr _ (ps.get_mem i)
    obtain ⟨e, hep, d, hd, hed⟩ := route.hit (u := ⟨0, hn⟩) hb hc he hn'
    exact ⟨⟨d, hd⟩, e, hep, hed⟩
  choose g hg using hit
  have inj : Function.Injective g := by
    intro i j hij
    obtain ⟨e, he, hed⟩ := hg i
    obtain ⟨f, hf, hfd⟩ := hg j
    have mem (i : Fin ps.length) : (ps.get i, i.val) ∈ ps.zipIdx :=
      List.mk_mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem i.isLt)
    exact Fin.ext ((hd _ (mem i) _ (mem j)).resolve_right fun hdis =>
      hdis e he f hf (by rw [hed, hfd, hij]))
  rw [Set.encard_eq_coe_toFinset_card] at hs
  have hle := Fintype.card_le_of_injective g inj
  rw [Fintype.card_fin, ← Set.toFinset_card] at hle
  exact hs.not_ge (by exact_mod_cast hle)

private theorem valid.sound {i : MinimumKConnectedSubgraphInstance} {c : Cert} (h : valid i c) :
    WellFormed i ∧ MinimumKEdgeConnectedSubgraphFeasible i := by
  obtain ⟨n, E, k, B⟩ := i
  obtain ⟨T, rows⟩ := c
  obtain ⟨hw, hT, sub, hr, hf⟩ := h
  dsimp only at hT sub hr hf
  have hn : 0 < n := hw.2.1.trans_le hw.2.2.1
  refine ⟨hw, edgeGraph n T, ?_, (card_edgeGraph_le n T).trans hT, ?_⟩
  · intro u v huv
    simp only [Graph, edgeGraph, SimpleGraph.fromRel_adj] at huv ⊢
    exact ⟨huv.1, huv.2.imp (sub _) (sub _)⟩
  · have reach (v : Fin n) : (edgeGraph n T).IsEdgeReachable k ⟨0, hn⟩ v := by
      have hv : v.val < rows.length := hr ▸ v.isLt
      rcases hf (rows[v.val], v.val) (List.mk_mem_zipIdx_iff_getElem?.mpr
        (List.getElem?_eq_getElem hv)) with h0 | hfan
      · rw [show v = ⟨0, hn⟩ from Fin.ext h0]
      · refine fan.reach hn (fun e he => ?_) hfan
        obtain ⟨ha, hb, hne, -⟩ := hw.1.2 e (sub e he)
        exact ⟨ha, hb, hne⟩
    exact fun u v => (reach u).symm.trans (reach v)

/-! ### Constructing a certificate -/

private theorem select_edges {n : ℕ} {E : List Edge} {H : SimpleGraph (Fin n)}
    (h : H ≤ edgeGraph n E) : ∃ T : List Edge, T ⊆ E ∧ T.length = H.edgeSet.ncard ∧
      ∀ d ∈ H.edgeSet, ∃ e ∈ T, Sym2.map Fin.val d = unordered e := by
  classical
  have pick (d : H.edgeSet) : ∃ e ∈ E, Sym2.map Fin.val d.val = unordered e := by
    obtain ⟨d, hd⟩ := d
    induction d using Sym2.inductionOn with
    | _ a b =>
      have hab := h ((H.mem_edgeSet).mp hd)
      rw [edgeGraph, SimpleGraph.fromRel_adj] at hab
      rcases hab.2 with h | h
      · exact ⟨_, h, rfl⟩
      · exact ⟨_, h, Sym2.eq_swap⟩
  choose f hf he using pick
  refine ⟨(Finset.univ : Finset H.edgeSet).toList.map f, ?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨d, -, rfl⟩ := List.mem_map.mp ha
    exact hf d
  · rw [List.length_map, Finset.length_toList, Finset.card_univ, ← Nat.card_eq_fintype_card,
      Nat.card_coe_set_eq]
  · intro d hd
    exact ⟨_, List.mem_map.mpr ⟨⟨d, hd⟩, Finset.mem_toList.mpr (Finset.mem_univ _), rfl⟩,
      he ⟨d, hd⟩⟩

private def steps {n : ℕ} {H : SimpleGraph (Fin n)} {u v : Fin n} (p : H.Walk u v) : List Edge :=
  p.darts.map fun d => (d.fst.val, d.snd.val)

private theorem steps.chain {n : ℕ} {H : SimpleGraph (Fin n)} {u v : Fin n} (p : H.Walk u v)
    (a : ℕ) : ∀ q ∈ ((a, u.val) :: steps p).zip (steps p ++ [(v.val, v.val)]), q.1.2 = q.2.1 := by
  induction p generalizing a with
  | nil => simp [steps]
  | cons h p ih => exact List.forall_mem_cons.mpr ⟨rfl, ih _⟩

private theorem steps.mem {n : ℕ} {H : SimpleGraph (Fin n)} {u v : Fin n} {p : H.Walk u v}
    {e : Edge} (he : e ∈ steps p) : ∃ d ∈ p.edges, unordered e = Sym2.map Fin.val d := by
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp he
  exact ⟨d.edge, SimpleGraph.Walk.edge_mem_edges_of_mem_darts hd, rfl⟩

-- At most `m` pairs of numbers, all at most `m`.
private theorem length_encode_edges_le {l : List Edge} {m : ℕ} (hl : l.length ≤ m)
    (h : ∀ e ∈ l, e.1 ≤ m ∧ e.2 ≤ m) : (bitEncode l).length ≤ m * (6 * m + 3) := by
  refine (PolyRaw.length_encode_list_le l (3 * m + 1) fun e he => ?_).trans
    (Nat.mul_le_mul hl (by omega))
  have h₁ := (size_le_self e.1).trans (h e he).1
  have h₂ := (size_le_self e.2).trans (h e he).2
  rw [PolyRaw.length_encode_prod, BinaryNatEncoding.length_bitEncode,
    BinaryNatEncoding.length_bitEncode]
  omega

private theorem make_fan {n k m : ℕ} {H : SimpleGraph (Fin n)} {T : List Edge}
    (hn : 0 < n) (hkn : k ≤ n) (hm : n ≤ m)
    (he : ∀ d ∈ H.edgeSet, ∃ e ∈ T, Sym2.map Fin.val d = unordered e)
    (hc : H.IsEdgeConnected k) (v : Fin n) :
    ∃ ps : Routes, (v.val = 0 ∨ fan T k v.val ps) ∧
      (bitEncode ps).length ≤ m * (2 * (m * (6 * m + 3)) + 1) := by
  classical
  let r : Fin n := ⟨0, hn⟩
  by_cases hv : r = v
  · exact ⟨[], Or.inl (congrArg Fin.val hv.symm), Nat.zero_le _⟩
  obtain ⟨l, paths, C, hd, hcut, hcard, -⟩ := menger_edge_max_min (G := H) r v hv
  have hkl : k ≤ l := by
    by_contra! hlt
    apply hcut.2
    apply hc r v
    rw [Set.encard_coe_eq_coe_finsetCard, hcard]
    exact_mod_cast hlt
  let p (i : Fin k) := paths (i.castLE hkl)
  let f (i : Fin k) := steps (p i).val
  refine ⟨List.ofFn f, Or.inr ⟨List.length_ofFn, List.forall_mem_ofFn_iff.mpr fun i =>
    ⟨steps.chain (p i).val 0, fun e he' => ?_⟩, ?_⟩, (PolyRaw.length_encode_list_le _ _
      (List.forall_mem_ofFn_iff.mpr fun i => length_encode_edges_le ?_ ?_)).trans
      (Nat.mul_le_mul_right _ (List.length_ofFn.trans_le (hkn.trans hm)))⟩
  · obtain ⟨d, hd, hde⟩ := steps.mem he'
    obtain ⟨a, ha, hda⟩ := he d ((p i).val.edges_subset_edgeSet hd)
    exact ⟨a, ha, hde.trans hda⟩
  · rintro ⟨a, i⟩ ha ⟨b, j⟩ hb
    rw [List.mk_mem_zipIdx_iff_getElem?, List.getElem?_eq_some_iff] at ha hb
    obtain ⟨hi, rfl⟩ := ha
    obtain ⟨hj, rfl⟩ := hb
    refine or_iff_not_imp_left.mpr fun hij e he' g hg heq => ?_
    rw [List.getElem_ofFn] at he' hg
    obtain ⟨d, hdi, hed⟩ := steps.mem he'
    obtain ⟨d', hdj, hgd⟩ := steps.mem hg
    obtain rfl : d = d' := Sym2.map.injective Fin.val_injective (hed.symm.trans (heq.trans hgd))
    exact hd _ _ (fun h => hij (congrArg (@Fin.val l) h)) d hdi hdj
  · have hp := (p i).property.length_lt
    rw [Fintype.card_fin] at hp
    simpa [f, steps] using hp.le.trans hm
  · intro e he'
    obtain ⟨d, -, rfl⟩ := List.mem_map.mp he'
    exact ⟨d.fst.isLt.le.trans hm, d.snd.isLt.le.trans hm⟩

private def budget {R : Type} [Semiring R] (m : R) : R :=
  2 * (m * (6 * m + 3)) + 1 + m * (2 * (m * (2 * (m * (6 * m + 3)) + 1)) + 1)

private theorem valid.complete {i : MinimumKConnectedSubgraphInstance}
    (hw : WellFormed i) (hf : MinimumKEdgeConnectedSubgraphFeasible i) :
    ∃ c : Cert, valid i c ∧ (bitEncode c).length ≤ budget ((bitEncode i).length + 1) := by
  obtain ⟨n, E, k, B⟩ := i
  obtain ⟨H, hH, hsize, hc⟩ := hf
  have hw' := hw
  obtain ⟨hE, hk, hkn, -, hBE⟩ := hw'
  dsimp only at hE hk hkn hBE hsize hc
  have hn : 0 < n := hk.trans_le hkn
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hcard := (hc.connected (by exact_mod_cast hk.ne')).card_vert_le_card_edgeSet_add_one
  rw [Nat.card_coe_set_eq, Nat.card_fin] at hcard
  have hlen : E.length ≤ (bitEncode (n, E, k, B)).length :=
    (PolyRaw.length_le_encode_list E).trans ((PolyRaw.length_encode_fst_le (E, k, B)).trans
      (PolyRaw.length_encode_snd_le (n, E, k, B)))
  generalize (bitEncode (n, E, k, B)).length = N at hlen ⊢
  have hm : n ≤ N + 1 := by omega
  obtain ⟨T, hsub, hl, he⟩ := select_edges hH
  choose f hf hb using make_fan hn hkn hm he hc
  refine ⟨(T, List.ofFn f), ⟨hw, hl.trans_le hsize, hsub, List.length_ofFn, ?_⟩, ?_⟩
  · rintro ⟨a, i⟩ ha
    rw [List.mk_mem_zipIdx_iff_getElem?, List.getElem?_eq_some_iff] at ha
    obtain ⟨hi, rfl⟩ := ha
    simpa using hf ⟨i, by simpa using hi⟩
  · have h₁ := length_encode_edges_le (l := T) (m := N + 1) (by omega) fun e h =>
      ⟨(hE.2 e (hsub h)).1.le.trans hm, (hE.2 e (hsub h)).2.1.le.trans hm⟩
    have h₂ := (PolyRaw.length_encode_list_le _ _ (List.forall_mem_ofFn_iff.mpr hb)).trans
      (Nat.mul_le_mul_right _ (List.length_ofFn.trans_le hm))
    rw [PolyRaw.length_encode_prod, budget]
    dsimp only
    omega

/-! ### Membership in NP -/

attribute [local fun_prop] PolyRaw.le PolyRaw.zip

@[local fun_prop]
private theorem polyFan {α : Type} [BitstringEncoding α] {T : α → List Edge} {k v : α → ℕ}
    {ps : α → Routes} (hT : PolyRaw T) (hk : PolyRaw k) (hv : PolyRaw v) (hp : PolyRaw ps) :
    PolyRaw fun a => decide (fan (T a) (k a) (v a) (ps a)) := by
  simp only [fan, route, unordered, Sym2.eq_iff, ne_eq,
    Bool.decide_and, Bool.decide_or, decide_not, List.decide_forall_mem, List.decide_exists_mem]
  fun_prop

private theorem polyValid : PolyRaw fun z : MinimumKConnectedSubgraphInstance × Cert =>
    decide (valid z.1 z.2) := by
  simp only [valid, WellFormed, ← List.dedup_eq_self, ne_eq, Bool.decide_and,
    Bool.decide_or, decide_not, List.decide_forall_mem]
  fun_prop

/-- **MINIMUM K-EDGE-CONNECTED SUBGRAPH belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem minimumKEdgeConnectedSubgraph_mem_NP :
    minimumKEdgeConnectedSubgraphDec ∈ Cslib.Complexity.NP := by
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  have ce := polyCanonical_list (polyCanonical_prod cn cn)
  have de := polyDecodable_list (polyDecodable_prod dn dn)
  refine mem_NP_of_polyRaw (α := MinimumKConnectedSubgraphInstance) (β := Cert)
    (polyCanonical_prod cn (polyCanonical_prod ce (polyCanonical_prod cn cn)))
    (polyDecodable_prod dn (polyDecodable_prod de (polyDecodable_prod dn dn)))
    (polyCanonical_prod ce (polyCanonical_list (polyCanonical_list ce)))
    (polyDecodable_prod de (polyDecodable_list (polyDecodable_list de)))
    (P := fun i => WellFormed i ∧ MinimumKEdgeConnectedSubgraphFeasible i) (fun x => ?_) polyValid
    (fun _ _ h => valid.sound (of_decide_eq_true h)) (budget (Polynomial.X + 1)) fun i h => ?_
  · cases h : bitDecode (α := MinimumKConnectedSubgraphInstance) x <;>
      simp [minimumKEdgeConnectedSubgraphDec, h]
  · simpa [budget] using valid.complete h.1 h.2

end MetaMathlibExt.Complexity.NPComplete.MinimumKEdgeConnectedSubgraph
