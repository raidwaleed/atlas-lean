/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.CommonSubtreeDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.Decoded
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLoops
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# COMMON SUBTREE belongs to NP

The certificate gives a rank for every vertex of the common subtree. It also lists every input
tree together with a rank for each of its vertices and the images of the vertices of the common
subtree. A graph on the vertices `0, …, n - 1` with `n` positive is connected if every vertex other
than `0` has a neighbour of smaller rank; in a connected graph the distance to `0` is such a rank.
A graph given by a simple edge list is a tree if it is connected and has one edge less than it has
vertices. The images in one input tree induce the common subtree: it is connected by its ranks, and
acyclic because it embeds into a tree. The check compares its adjacency with that of the images in
every other input tree.

The verifier scans only lists that it reads and their positions, never a range up to a binary
vertex count.
-/

namespace MetaMathlibExt.Complexity.NPComplete.CommonSubtree

open MetaMathlibExt BitstringEncoding Computability SimpleGraph
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolyTimeKit
open Decoded (pairSize listSize pair_bound list_bound)

private abbrev TreeData := ℕ × List (ℕ × ℕ)

private def Simple (t : TreeData) : Prop :=
  t.2.Nodup ∧ ∀ e ∈ t.2, e.1 < t.1 ∧ e.2 < t.1 ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ t.2

private def Joins (E : List (ℕ × ℕ)) (a b : ℕ) : Prop :=
  a ≠ b ∧ ((a, b) ∈ E ∨ (b, a) ∈ E)

private theorem joins_iff (t : TreeData) (u v : Fin t.1) :
    Joins t.2 u v ↔ (Graph t).Adj u v := by
  simp [Joins, Graph, Cslib.Complexity.Karp.edgeGraph, fromRel_adj, Fin.ext_iff]

private theorem edge_count {t : TreeData} (hs : Simple t) :
    t.2.length = Nat.card (Graph t).edgeSet := by
  classical
  have h e (he : e ∈ t.2.toFinset) := hs.2 e (List.mem_toFinset.mp he)
  rw [← List.toFinset_card_of_nodup hs.1, Nat.card_eq_fintype_card, ← edgeFinset_card]
  refine Finset.card_bij (fun e he => s(⟨e.1, (h e he).1⟩, ⟨e.2, (h e he).2.1⟩)) ?_ ?_ ?_
  · intro e he
    rw [mem_edgeFinset, mem_edgeSet, ← joins_iff]
    exact ⟨(h e he).2.2.1, Or.inl (List.mem_toFinset.mp he)⟩
  · rintro ⟨a, b⟩ he ⟨c, d⟩ hf eq
    simp only [Sym2.eq_iff, Fin.mk.injEq] at eq
    rcases eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact ((h _ he).2.2.2 (List.mem_toFinset.mp hf)).elim
  · intro e
    induction e using Sym2.inductionOn with
    | _ u v =>
      rw [mem_edgeFinset, mem_edgeSet, ← joins_iff]
      rintro ⟨-, huv | hvu⟩
      · exact ⟨_, List.mem_toFinset.mpr huv, rfl⟩
      · exact ⟨_, List.mem_toFinset.mpr hvu, Sym2.eq_swap⟩

private theorem tree_iff {t : TreeData} (hs : Simple t) :
    (Graph t).IsTree ↔ (Graph t).Connected ∧ t.2.length + 1 = t.1 := by
  rw [isTree_iff_connected_and_card, edge_count hs, Nat.card_fin]

/-! ### Connectivity from ranks -/

/-- Every position of `d` other than `0` is related by `adj` to a position with a smaller entry. -/
private def Ranked (adj : ℕ → ℕ → Prop) (d : List ℕ) : Prop :=
  ∀ v ∈ List.range d.length, v = 0 ∨
    ∃ u ∈ List.range d.length, adj v u ∧ d.getD u 0 < d.getD v 0

/-- A graph on `Fin n` with `0 < n` is connected if `Ranked adj d` holds for a list `d` of length
`n` and a relation `adj` that agrees with the adjacency of the graph on `Fin n`. -/
private theorem Ranked.connected {n : ℕ} {G : SimpleGraph (Fin n)} {adj : ℕ → ℕ → Prop}
    (hG : ∀ u v : Fin n, adj u v ↔ G.Adj u v) {d : List ℕ} (hd : d.length = n) (hn : 0 < n)
    (h : Ranked adj d) : G.Connected := by
  subst hd
  rw [connected_iff_exists_forall_reachable]
  refine ⟨⟨0, hn⟩, fun v => ?_⟩
  induction hr : d.getD v 0 using Nat.strong_induction_on generalizing v with
  | _ r ih =>
    rcases h v (by simp) with h0 | ⟨u, hu, huv, hlt⟩
    · exact (Fin.ext h0 : v = ⟨0, hn⟩) ▸ .rfl
    · exact (ih _ (hr ▸ hlt) ⟨u, List.mem_range.mp hu⟩ rfl).trans
        ((hG v ⟨u, _⟩).mp huv).symm.reachable

/-- For a connected graph on `Fin n` there is a list `d` of `n` numbers below `n` such that
`Ranked adj d` holds for every relation `adj` that agrees with the adjacency on `Fin n`. -/
private theorem exists_ranked {n : ℕ} {G : SimpleGraph (Fin n)} (hc : G.Connected) :
    ∃ d : List ℕ, d.length = n ∧ (∀ x ∈ d, x < n) ∧
      ∀ adj : ℕ → ℕ → Prop, (∀ u v : Fin n, adj u v ↔ G.Adj u v) → Ranked adj d := by
  obtain ⟨w⟩ := hc.nonempty
  let z : Fin n := ⟨0, w.pos⟩
  refine ⟨List.ofFn fun v => G.dist v z, by simp, List.forall_mem_ofFn_iff.mpr fun v => ?_,
    fun adj hG v hv => ?_⟩
  · obtain ⟨p, hp, hl⟩ := hc.exists_path_of_dist v z
    simpa [hl] using hp.length_lt
  · have hv : v < n := by simpa using hv
    refine or_iff_not_imp_left.mpr fun h0 => ?_
    obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist ⟨v, hv⟩ z
    obtain ⟨u, ha, q, rfl⟩ := p.exists_eq_cons_of_ne fun h => h0 (congrArg Fin.val h)
    refine ⟨u, by simp, (hG ⟨v, hv⟩ u).mpr ha, ?_⟩
    have := dist_le q
    rw [Walk.length_cons] at hp
    simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, hv, u.isLt, dite_true,
      Option.getD_some, Fin.eta]
    omega

/-! ### The check on decoded values -/

/-- An input tree, the ranks of its vertices and the images of the vertices of the common
subtree. -/
private abbrev Entry := TreeData × List ℕ × List ℕ

/-- The ranks of the vertices of the common subtree, and the entries. -/
private abbrev Cert := List ℕ × List Entry

/-- The images of the positions `a` and `b` are adjacent in the tree of the entry. -/
private def Entry.Adj (e : Entry) (a b : ℕ) : Prop :=
  Joins e.1.2 (e.2.2.getD a 0) (e.2.2.getD b 0)

/-- The size bound is positive and met, and every input tree has an entry. Every entry gives a
ranked simple edge list with one edge less than vertices, and distinct images in its vertex range.
The adjacency of the images is ranked by the first list and is the same in all entries. -/
private def Check (i : CommonSubtreeInstance) (c : Cert) : Prop :=
  i.1 ≠ [] ∧ 0 < i.2 ∧ i.2 ≤ c.1.length ∧ (∀ t ∈ i.1, ∃ e ∈ c.2, e.1 = t) ∧
  ∀ e ∈ c.2, (Simple e.1 ∧ e.2.1.length = e.1.1 ∧ e.1.2.length + 1 = e.1.1 ∧
    Ranked (Joins e.1.2) e.2.1) ∧ Ranked e.Adj c.1 ∧
    ∀ a ∈ List.range c.1.length, e.2.2.getD a 0 < e.1.1 ∧ ∀ b ∈ List.range c.1.length,
      (e.2.2.getD a 0 ≠ e.2.2.getD b 0 ∨ a = b) ∧ ∀ e' ∈ c.2, ¬e.Adj a b ∨ e'.Adj a b

private theorem check_sound {i : CommonSubtreeInstance} {c : Cert} (h : Check i c) :
    WellFormed i ∧ CommonSubtreeFeasible i := by
  obtain ⟨hne, hk, hle, hcov, hall⟩ := h
  have tree e (he : e ∈ c.2) : (Graph e.1).IsTree := by
    obtain ⟨⟨hs, hl, hn, hr⟩, -⟩ := hall e he
    exact (tree_iff hs).mpr ⟨hr.connected (joins_iff e.1) hl (by omega), hn⟩
  let f e (he : e ∈ c.2) (a : Fin c.1.length) : Fin e.1.1 :=
    ⟨e.2.2.getD a 0, ((hall e he).2.2 a (by simp)).1⟩
  have pair e he (a b : Fin c.1.length) := ((hall e he).2.2 a (by simp)).2 b (by simp)
  have hf e he : Function.Injective (f e he) := fun a b hab =>
    Fin.ext ((pair e he a b).1.resolve_left (not_ne_iff.mpr (congrArg Fin.val hab)))
  have hadj e he a b : e.Adj a b ↔ (Graph e.1).Adj (f e he a) (f e he b) :=
    joins_iff e.1 (f e he a) (f e he b)
  obtain ⟨t, ht⟩ := List.exists_mem_of_ne_nil _ hne
  obtain ⟨e, he, -⟩ := hcov t ht
  refine ⟨⟨hne, fun t ht => ?_, hk⟩, _, hle, (Graph e.1).comap (f e he),
    ⟨(hall e he).2.1.connected (hadj e he) rfl (by omega),
      (tree e he).isAcyclic.of_comap ⟨_, hf e he⟩⟩, fun t ht => ?_⟩
  · obtain ⟨e, he, rfl⟩ := hcov t ht
    exact ⟨(hall e he).1.1.1, (hall e he).1.1.2, tree e he⟩
  · obtain ⟨e', he', rfl⟩ := hcov t ht
    refine ⟨⟨⟨f e' he', hf e' he'⟩, @fun a b => ?_⟩⟩
    have imp e he e' he' := imp_iff_not_or.mpr ((pair e he a b).2 e' he')
    exact (hadj e' he' a b).symm.trans
      (Iff.trans ⟨imp e' he' e he, imp e he e' he'⟩ (hadj e he a b))

/-! ### Constructing a certificate -/

private theorem small_nat {a M : ℕ} (h : a ≤ M) : (bitEncode a).length ≤ M := by
  rw [BinaryNatEncoding.length_bitEncode]
  exact (size_le_self a).trans h

/-- Size expression over a semiring. For a well-formed, feasible instance of canonical bit
length `M`, it bounds the encoded length of the certificate constructed below. -/
private def budget {A : Type} [Semiring A] (M : A) : A :=
  let ns := listSize M M
  pairSize ns (listSize M (pairSize M (pairSize ns ns)))

private theorem check_complete {i : CommonSubtreeInstance} (hw : WellFormed i)
    (hf : CommonSubtreeFeasible i) :
    ∃ c, Check i c ∧ (bitEncode c).length ≤ budget (bitEncode i).length := by
  obtain ⟨hne, ht, hk⟩ := hw
  obtain ⟨m, hkm, T, hT, hemb⟩ := hf
  obtain ⟨d, rfl, hdb, hd⟩ := exists_ranked hT.connected
  let M := (bitEncode i).length
  have hi : 2 * (bitEncode i.1).length ≤ M := by
    simp only [M, length_bitEncode_prod]
    omega
  have nats {n : ℕ} {l : List ℕ} (hl : l.length ≤ n) (hb : ∀ x ∈ l, x < n) (hn : n ≤ M) :
      (bitEncode l).length ≤ listSize M M :=
    list_bound (hl.trans hn) fun x hx => small_nat ((hb x hx).le.trans hn)
  have entry t (h : t ∈ i.1) : ∃ e : Entry, e.1 = t ∧ (Simple e.1 ∧ e.2.1.length = e.1.1 ∧
      e.1.2.length + 1 = e.1.1 ∧ Ranked (Joins e.1.2) e.2.1) ∧ d.length ≤ M ∧
      (∀ a : Fin d.length, e.2.2.getD a 0 < e.1.1) ∧
      (∀ a b : Fin d.length, e.2.2.getD a 0 = e.2.2.getD b 0 → a = b) ∧
      (∀ a b : Fin d.length, e.Adj a b ↔ T.Adj a b) ∧
      (bitEncode e).length ≤ pairSize M (pairSize (listSize M M) (listSize M M)) := by
    obtain ⟨f⟩ := hemb t h
    have hs : Simple t := ⟨(ht t h).1, (ht t h).2.1⟩
    obtain ⟨hc, hn⟩ := (tree_iff hs).mp (ht t h).2.2
    obtain ⟨r, hrl, hrb, hr⟩ := exists_ranked hc
    have hle : d.length ≤ t.1 := by simpa using Fintype.card_le_of_injective f f.injective
    have ⟨htM, hnM⟩ : (bitEncode t).length ≤ M ∧ t.1 ≤ M := by
      have := length_bitEncode_le_of_mem h
      have := length_le_length_bitEncode t.2
      have := length_bitEncode_prod t
      omega
    have hg (a : Fin d.length) : (List.ofFn fun a => (f a).val).getD a 0 = f a := by simp
    refine ⟨(t, r, List.ofFn fun a => (f a).val), rfl, ⟨hs, hrl, hn, hr _ (joins_iff t)⟩,
      hle.trans hnM, fun a => ?_, fun a b hab => ?_, fun a b => ?_,
      pair_bound htM (pair_bound (nats hrl.le hrb hnM)
        (nats (by simpa using hle) (List.forall_mem_ofFn_iff.mpr fun a => (f a).isLt) hnM))⟩
    · exact (hg a).trans_lt (f a).isLt
    · exact f.injective (Fin.ext ((hg a).symm.trans (hab.trans (hg b))))
    · rw [Entry.Adj, hg, hg, joins_iff, f.map_rel_iff]
  choose! g hg using entry
  obtain ⟨t, hmem⟩ := List.exists_mem_of_ne_nil _ hne
  refine ⟨(d, i.1.map g), ⟨hne, hk, hkm, fun t h => ⟨_, List.mem_map_of_mem h, (hg t h).1⟩, ?_⟩,
    pair_bound (nats le_rfl hdb (hg t hmem).2.2.1) (list_bound ?_ ?_)⟩
  · refine List.forall_mem_map.mpr fun t h => ?_
    obtain ⟨-, hv, -, hlt, hinj, hadj, -⟩ := hg t h
    refine ⟨hv, hd _ hadj, fun a ha => ?_⟩
    have ha := List.mem_range.mp ha
    refine ⟨hlt ⟨a, ha⟩, fun b hb => ?_⟩
    have hb := List.mem_range.mp hb
    exact ⟨imp_iff_not_or.mp fun hab => congrArg Fin.val (hinj ⟨a, ha⟩ ⟨b, hb⟩ hab),
      List.forall_mem_map.mpr fun u hu => imp_iff_not_or.mp fun h' =>
        ((hg u hu).2.2.2.2.2.1 ⟨a, ha⟩ ⟨b, hb⟩).mpr ((hadj ⟨a, ha⟩ ⟨b, hb⟩).mp h')⟩
  · have := length_le_length_bitEncode i.1
    rw [List.length_map]
    omega
  · exact List.forall_mem_map.mpr fun t h => (hg t h).2.2.2.2.2.2

/-! ### Membership in NP -/

attribute [local fun_prop] PolyRaw.le

open Classical in
private theorem polyCheck :
    PolyRaw (fun q : CommonSubtreeInstance × Cert => decide (Check q.1 q.2)) := by
  simp only [Check, Simple, Ranked, Entry.Adj, Joins, ← List.dedup_eq_self, ne_eq,
    List.decide_forall_mem, List.decide_exists_mem, Bool.decide_and, Bool.decide_or, decide_not]
  fun_prop

/-- **COMMON SUBTREE belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem commonSubtree_mem_NP : commonSubtreeDec ∈ Cslib.Complexity.NP := by
  classical
  refine mem_NP_of_polyRaw (α := CommonSubtreeInstance) (β := Cert)
    (P := fun i => WellFormed i ∧ CommonSubtreeFeasible i)
    ?canonInst ?decodeInst ?canonCert ?decodeCert (fun x => ?_) polyCheck
    (fun _ _ h => check_sound (of_decide_eq_true h)) (budget Polynomial.X) fun i hi => ?_
  case canonInst | canonCert =>
    repeat' first | exact polyCanonical_nat | apply polyCanonical_prod | apply polyCanonical_list
  case decodeInst | decodeCert =>
    repeat' first | exact polyDecodable_nat | apply polyDecodable_prod | apply polyDecodable_list
  · cases hx : bitDecode (α := CommonSubtreeInstance) x <;> simp [commonSubtreeDec, hx]
  · obtain ⟨c, hc, hlen⟩ := check_complete hi.1 hi.2
    exact ⟨c, decide_eq_true hc, by simpa [budget, pairSize, listSize] using hlen⟩

end MetaMathlibExt.Complexity.NPComplete.CommonSubtree
