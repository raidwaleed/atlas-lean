/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TreeTSpannerDefs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds

/-!
# TREE t-SPANNER belongs to NP

For fixed `t ≥ 4`, guess an edge list `T` and a list of natural ranks, one per vertex.
Check that both edge lists are well formed and `T` has one fewer edge than the vertex count.
Every vertex other than zero must have a neighbor in `T` of strictly lower rank. This forces
connectivity, so `T` is a tree. A yes-instance admits such ranks given by distances to zero.

To test inclusion and stretch, search for walks of length at most one in the input for each
edge of `T`, and of length at most `t` in `T` for each input edge. The latter suffices by the
triangle inequality along a shortest walk. The loops range over lists or their positions,
not up to an unchecked binary vertex count.
-/

namespace MetaMathlibExt.Complexity.NPComplete.TreeTSpanner

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.Karp (edgeGraph)
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolyTimeKit
open SimpleGraph

private abbrev Edges := List (ℕ × ℕ)

/-! ### Edge lists and spanning trees -/

private theorem listed {n : ℕ} {E : Edges} (hw : WellFormed (n, E)) {u v : Fin n}
    (h : (u.val, v.val) ∈ E) : (edgeGraph n E).Adj u v := by
  rw [edgeGraph, fromRel_adj]
  exact ⟨fun he => (hw.2 _ h).2.2.1 (congrArg Fin.val he), Or.inl h⟩

private theorem edge_count {n : ℕ} {E : Edges} (hw : WellFormed (n, E)) :
    Nat.card (edgeGraph n E).edgeSet = E.length := by
  classical
  rw [Nat.card_eq_fintype_card, ← edgeFinset_card, ← List.toFinset_card_of_nodup hw.1]
  symm
  have bounds := fun e (he : e ∈ E.toFinset) => hw.2 e (List.mem_toFinset.mp he)
  refine Finset.card_bij (fun e he => s((⟨e.1, (bounds e he).1⟩ : Fin n),
    (⟨e.2, (bounds e he).2.1⟩ : Fin n))) ?_ ?_ ?_
  · intro e he
    exact mem_edgeFinset.mpr (listed hw (List.mem_toFinset.mp he))
  · rintro ⟨a, b⟩ hab ⟨c, d⟩ hcd h
    simp only [Sym2.eq_iff, Fin.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact ((bounds _ hab).2.2.2 (List.mem_toFinset.mp hcd)).elim
  · intro e
    induction e using Sym2.ind with
    | _ u v =>
      intro he
      have hadj : (edgeGraph n E).Adj u v := mem_edgeFinset.mp he
      rw [edgeGraph, fromRel_adj] at hadj
      rcases hadj.2 with h | h
      · exact ⟨_, List.mem_toFinset.mpr h, rfl⟩
      · exact ⟨_, List.mem_toFinset.mpr h, Sym2.eq_swap⟩

private theorem represent {n : ℕ} {E : Edges} {G : SimpleGraph (Fin n)}
    (hle : G ≤ edgeGraph n E) : ∃ T : Edges, T.Sublist E ∧ edgeGraph n T = G := by
  classical
  let keep (e : ℕ × ℕ) := ∃ ha : e.1 < n, ∃ hb : e.2 < n, G.Adj ⟨e.1, ha⟩ ⟨e.2, hb⟩
  refine ⟨E.filter (fun e => decide (keep e)), List.filter_sublist, ?_⟩
  ext u v
  rw [edgeGraph, fromRel_adj]
  simp only [List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨-, ⟨-, _, _, h⟩ | ⟨-, _, _, h⟩⟩
    · exact h
    · exact h.symm
  · intro h
    have ha := hle h
    rw [edgeGraph, fromRel_adj] at ha
    refine ⟨h.ne, ?_⟩
    rcases ha.2 with he | he
    · exact Or.inl ⟨he, u.isLt, v.isLt, h⟩
    · exact Or.inr ⟨he, v.isLt, u.isLt, h.symm⟩

/-! ### Fixed-depth search -/

/-- Search from `a` to `b` by trying both orientations of every possible first edge. -/
private def within : ℕ → Edges → ℕ → ℕ → Bool
  | 0, _, a, b => decide (a = b)
  | t + 1, E, a, b => decide (a = b) || E.any fun e =>
      (decide (a = e.1) && within t E e.2 b) || (decide (a = e.2) && within t E e.1 b)

private theorem within_sound {n : ℕ} {E : Edges} (hw : WellFormed (n, E)) (t : ℕ)
    (u v : Fin n) (h : within t E u v = true) : (edgeGraph n E).edist u v ≤ t := by
  induction t generalizing u with
  | zero =>
    have he : u = v := Fin.ext (of_decide_eq_true h)
    simp [he]
  | succ t ih =>
    have step (w : Fin n) (ha : (edgeGraph n E).Adj u w) (hb : within t E w v = true) :
        (edgeGraph n E).edist u v ≤ ↑(t + 1) := by
      refine (SimpleGraph.edist_triangle (v := w)).trans ?_
      rw [edist_eq_one_iff_adj.mpr ha, Nat.cast_add, Nat.cast_one, add_comm (t : ℕ∞)]
      exact add_le_add le_rfl (ih w hb)
    simp only [within, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with he | ⟨⟨a, b⟩, he, ⟨rfl, hb⟩ | ⟨rfl, hb⟩⟩
    · simp [Fin.ext he]
    · exact step ⟨b, (hw.2 _ he).2.1⟩ (listed hw he) hb
    · exact step ⟨a, (hw.2 _ he).1⟩ (listed hw he).symm hb

private theorem within_walk {n : ℕ} {E : Edges} {u v : Fin n} (p : (edgeGraph n E).Walk u v)
    (t : ℕ) (h : p.length ≤ t) : within t E u v = true := by
  induction p generalizing t with
  | nil => cases t <;> simp [within]
  | @cons u w v ha p ih =>
    cases t with
    | zero => simp at h
    | succ t =>
      have hp := ih t (Nat.le_of_succ_le_succ h)
      rw [edgeGraph, fromRel_adj] at ha
      simp only [within, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      rcases ha.2 with he | he
      · exact Or.inr ⟨_, he, Or.inl ⟨rfl, hp⟩⟩
      · exact Or.inr ⟨_, he, Or.inr ⟨rfl, hp⟩⟩

private theorem search_iff {n : ℕ} {E T : Edges} (hw : WellFormed (n, E))
    (ht : WellFormed (n, T)) (t : ℕ) :
    (E.all fun e => within t T e.1 e.2) = true ↔
      ∀ u v, (edgeGraph n E).Adj u v → (edgeGraph n T).edist u v ≤ t := by
  rw [List.all_eq_true]
  constructor
  · intro h u v ha
    rw [edgeGraph, fromRel_adj] at ha
    rcases ha.2 with he | he
    · exact within_sound ht t u v (h _ he)
    · rw [edist_comm]
      exact within_sound ht t v u (h _ he)
  · intro h e he
    let u : Fin n := ⟨e.1, (hw.2 _ he).1⟩
    let v : Fin n := ⟨e.2, (hw.2 _ he).2.1⟩
    have hd := h u v (listed hw he)
    obtain ⟨p, hp⟩ := exists_walk_of_edist_ne_top (ne_top_of_le_ne_top (ENat.natCast_ne_top t) hd)
    rw [← hp] at hd
    exact within_walk p t (ENat.natCast_le_natCast.mp hd)

private theorem polyWithin (t : ℕ) {α : Type} [enc : BitstringEncoding α]
    {E : α → Edges} {a b : α → ℕ} (hE : PolyRaw E) (ha : PolyRaw a) (hb : PolyRaw b) :
    PolyRaw fun x => within t (E x) (a x) (b x) := by
  induction t generalizing α with
  | zero => exact PolyRaw.decide_eq ha hb
  | succ t ih =>
    simp only [within]
    fun_prop

attribute [local fun_prop] polyWithin

/-! ### Connectivity by descent to vertex zero -/

private def descends (T : Edges) (d : List ℕ) : Bool :=
  (List.range d.length).all fun v => decide (v = 0) || (List.range d.length).any fun u =>
    decide (d.getD u 0 < d.getD v 0) && (decide ((v, u) ∈ T) || decide ((u, v) ∈ T))

private theorem connected {n : ℕ} {T : Edges} {d : List ℕ} (hn : 0 < n)
    (ht : WellFormed (n, T)) (hd : d.length = n) (h : descends T d = true) :
    (edgeGraph n T).Connected := by
  simp only [descends, hd, List.all_eq_true, List.any_eq_true, List.mem_range, Bool.or_eq_true,
    Bool.and_eq_true, decide_eq_true_eq] at h
  let r : Fin n := ⟨0, hn⟩
  refine (connected_iff_exists_forall_reachable _).mpr ⟨r, fun v => ?_⟩
  induction v using (measure fun v : Fin n => d.getD v.val 0).wf.induction with
  | h v ih =>
    rcases h v v.isLt with hz | ⟨u, hu, hlt, he⟩
    · rw [show v = r from Fin.ext hz]
    · let w : Fin n := ⟨u, hu⟩
      have ha : (edgeGraph n T).Adj w v := by
        rcases he with e | e
        · exact (listed ht (u := v) (v := w) e).symm
        · exact listed ht e
      exact (ih w hlt).trans ha.reachable

private theorem ranks {n : ℕ} {T : Edges} (hc : (edgeGraph n T).Connected) :
    ∃ d : List ℕ, d.length = n ∧ descends T d = true ∧ (bitEncode d).length ≤ n * (2 * n + 1) := by
  let r : Fin n := ⟨0, Fin.pos_iff_nonempty.mpr hc.nonempty⟩
  let d := List.ofFn fun v => (edgeGraph n T).dist v r
  have hd : d.length = n := List.length_ofFn
  have get (v : Fin n) : d.getD v.val 0 = (edgeGraph n T).dist v r := by
    rw [List.getD_eq_getElem _ _ (hd.symm ▸ v.isLt), List.getElem_ofFn]
  refine ⟨d, hd, ?_, ?_⟩
  · simp only [descends, hd, List.all_eq_true, List.any_eq_true, List.mem_range, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq]
    intro i hi
    lift i to Fin n using hi
    obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist i r
    cases p with
    | nil => exact Or.inl rfl
    | @cons _ u _ ha p =>
      refine Or.inr ⟨u, u.isLt, ?_, ?_⟩
      · rw [get, get, ← hp, Walk.length_cons]
        exact Nat.lt_succ_of_le (dist_le p)
      · rw [edgeGraph, fromRel_adj] at ha
        exact ha.2
  · refine (length_bitEncode_list_le (l := d) (m := n) ?_).trans (by rw [hd])
    intro k hk
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hk
    obtain ⟨p, hpath, hp⟩ := hc.exists_path_of_dist i r
    rw [BinaryNatEncoding.length_bitEncode, ← hp]
    exact (size_le_self _).trans (by simpa only [Nat.card_fin] using hpath.length_lt_natCard.le)

/-! ### The decoded verifier -/

private def valid (n : ℕ) (E : Edges) : Bool :=
  decide (E.dedup = E) && E.all fun e => decide (e.1 < n) && decide (e.2 < n) &&
    !decide (e.1 = e.2) && !decide ((e.2, e.1) ∈ E)

private theorem valid_iff (n : ℕ) (E : Edges) : valid n E = true ↔ WellFormed (n, E) := by
  simp only [valid, WellFormed, Bool.and_eq_true, decide_eq_true_eq, List.dedup_eq_self,
    List.all_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, ne_eq, and_assoc]

/-- For stretch `t`, check the decoded input and proposed tree for well-formedness, require one
fewer tree edge than vertices and one rank per vertex, then check descent to vertex zero,
inclusion of the tree edges and the stretch bound on every input edge. -/
private def verify (t : ℕ) (z : TreeTSpannerInstance × Edges × List ℕ) : Bool :=
  let n := z.1.1
  let E := z.1.2
  let T := z.2.1
  let d := z.2.2
  valid n E && valid n T && decide (T.length + 1 = n) && decide (d.length = n) &&
    descends T d && (T.all fun e => within 1 E e.1 e.2) && (E.all fun e => within t T e.1 e.2)

private theorem polyVerify (t : ℕ) : PolyRaw (verify t) := by
  unfold verify valid descends
  fun_prop

private theorem sound {t : ℕ} (ht : 0 < t) (i : TreeTSpannerInstance) (c : Edges × List ℕ)
    (h : verify t (i, c) = true) : WellFormed i ∧ TreeTSpannerFeasible t i := by
  obtain ⟨n, E⟩ := i
  obtain ⟨T, d⟩ := c
  simp only [verify, Bool.and_eq_true, valid_iff, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hw, hT⟩, hcount⟩, hd⟩, hc⟩, hsub⟩, hdist⟩ := h
  rw [search_iff hT hw] at hsub
  rw [search_iff hw hT] at hdist
  refine ⟨hw, edgeGraph n T, ?_, isTree_iff_connected_and_card.mpr
    ⟨connected (by omega) hT hd hc, ?_⟩, edist_le_mul_of_adj_le ht hdist⟩
  · intro u v ha
    have hle := hsub u v ha
    rw [Nat.cast_one, edist_le_one_iff_adj_or_eq] at hle
    exact hle.resolve_right ha.ne
  · rw [edge_count hT, Nat.card_fin, hcount]

open Polynomial in
private theorem complete (t : ℕ) (i : TreeTSpannerInstance)
    (h : WellFormed i ∧ TreeTSpannerFeasible t i) :
    ∃ c, verify t (i, c) = true ∧
      (bitEncode c).length ≤ (C 2 * X + 1 + X * (C 2 * X + 1)).eval (bitEncode i).length := by
  obtain ⟨n, E⟩ := i
  obtain ⟨hw, G, hle, htree, hs⟩ := h
  change G ≤ edgeGraph n E at hle
  obtain ⟨T, hsub, rfl⟩ := represent hle
  have hT : WellFormed (n, T) := by
    refine ⟨hsub.nodup hw.1, fun e he => ?_⟩
    obtain ⟨ha, hb, hne, hrev⟩ := hw.2 e (hsub.subset he)
    exact ⟨ha, hb, hne, fun h => hrev (hsub.subset h)⟩
  have hlen := (isTree_iff_connected_and_card.mp htree).2
  rw [edge_count hT, Nat.card_fin] at hlen
  obtain ⟨d, hd, hc, hsize⟩ := ranks htree.connected
  refine ⟨(T, d), ?_, ?_⟩
  · simp only [verify, Bool.and_eq_true, valid_iff, decide_eq_true_eq, hw, hT, hlen, hd, hc,
      search_iff hT hw, search_iff hw hT, true_and]
    constructor
    · intro u v ha
      exact (edist_eq_one_iff_adj.mpr (hle ha)).le.trans (by simp)
    · intro u v ha
      have hv := hs u v
      change (edgeGraph n T).edist u v ≤ (t : ℕ∞) * (edgeGraph n E).edist u v at hv
      rwa [edist_eq_one_iff_adj.mpr ha, mul_one] at hv
  · have henc := length_bitEncode_sublist hsub
    have hl := length_le_length_bitEncode E
    have ht := hsub.length_le
    simp only [length_bitEncode_prod, eval_add, eval_mul, eval_C, eval_X, eval_one]
    exact Nat.add_le_add (by omega) (hsize.trans (Nat.mul_le_mul (by omega) (by omega)))

/-- **TREE t-SPANNER belongs to NP for every fixed integer `t ≥ 4`.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem treeTSpanner_mem_NP (t : ℕ) (_ht : 4 ≤ t) :
    treeTSpannerDec t ∈ Cslib.Complexity.NP := by
  have ec := polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_nat)
  have ed := polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  refine mem_NP_of_polyRaw (polyCanonical_prod polyCanonical_nat ec)
    (polyDecodable_prod polyDecodable_nat ed)
    (polyCanonical_prod ec (polyCanonical_list polyCanonical_nat))
    (polyDecodable_prod ed (polyDecodable_list polyDecodable_nat))
    (P := fun i => WellFormed i ∧ TreeTSpannerFeasible t i) ?_ (polyVerify t)
    (sound (by omega)) _ (complete t)
  intro x
  cases hx : bitDecode (α := TreeTSpannerInstance) x <;> simp [treeTSpannerDec, hx]

end MetaMathlibExt.Complexity.NPComplete.TreeTSpanner
