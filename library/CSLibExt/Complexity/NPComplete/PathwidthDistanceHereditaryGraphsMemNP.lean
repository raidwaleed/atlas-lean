/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.PathwidthDistanceHereditaryGraphsDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Enum
import Mathlib.Tactic.Linarith
import MathlibExt.Combinatorics.SimpleGraph.ConnectedParent

/-!
# PATHWIDTH on distance-hereditary graphs belongs to NP

For each directed edge `s → x`, delete all neighbors of `s` except `x`. Certify a set
containing `x` and closed under steps to non-neighbors of `s`. Every vertex of this set
at distance two from `s` must be adjacent to `x`. This makes the first step of a shortest
path in a connected induced subgraph a valid first step in the whole graph.

Both these sets and the path decomposition need only list edge endpoints. As in
`PathwidthBipartiteMemNP`, keep one bag per oriented edge and restore missing vertices separately.
-/

namespace MetaMathlibExt.Complexity.NPComplete.PathwidthDistanceHereditaryGraphs

open SimpleGraph BitstringEncoding
open PathwidthChordalGraphs (Graph PathwidthChordalGraphsInstance PathwidthChordalGraphsFeasible)
open Cslib.Complexity.PolynomialEncoding FrameLoop

/-! ### A local certificate for distance heredity -/

private def Cut {V : Type} (G : SimpleGraph V) (s x : V) (U : Set V) : Prop :=
  x ∈ U ∧ ∀ y z, G.Adj y z → y ∈ U →
    (¬G.Adj s z → z ∈ U) ∧ (s ≠ y → ¬G.Adj s y → G.Adj s z → G.Adj x y)

variable {n : ℕ} {G : SimpleGraph (Fin n)}

private theorem cut_exists (h : IsDistanceHereditary G) {s x : Fin n} (hx : G.Adj s x) :
    ∃ U, Cut G s x U := by
  let U := {y | ∃ S : Set (Fin n), (G.induce S).Connected ∧ s ∈ S ∧ y ∈ S ∧
    ∀ z ∈ S, G.Adj s z → z = x}
  refine ⟨U, ?_, ?_⟩
  · refine ⟨{s, x}, induce_pair_connected_of_adj hx, by simp, by simp, ?_⟩
    intro z hz hsz
    exact (Set.mem_insert_iff.mp hz).resolve_left hsz.ne.symm
  · rintro y z hyz ⟨S, hS, hs, hy, only⟩
    constructor
    · intro hz
      refine ⟨S ∪ {y, z}, induce_union_connected hS.preconnected
        (induce_pair_connected_of_adj hyz).preconnected ⟨y, hy, by simp⟩,
        Or.inl hs, Or.inr (by simp), ?_⟩
      rintro w (hw | hw) hsw
      · exact only w hw hsw
      · rcases Set.mem_insert_iff.mp hw with rfl | hw
        · exact only _ hy hsw
        · exact (hz (Set.mem_singleton_iff.mp hw ▸ hsw)).elim
    · intro hne hny hsz
      let a : S := ⟨s, hs⟩
      let b : S := ⟨y, hy⟩
      obtain ⟨p, hp, hd⟩ := exists_parent hS (show a ≠ b from fun e => hne (congrArg Subtype.val e))
      rw [dist_comm (u := b) (v := a), h S hS a b] at hd
      have hub := hsz.reachable.dist_triangle_left y
      rw [dist_eq_one_iff_adj.mpr hsz, dist_eq_one_iff_adj.mpr hyz.symm] at hub
      have hlo := (hsz.reachable.trans hyz.symm.reachable).one_lt_dist_of_ne_of_not_adj hne hny
      change (G.induce S).dist b p + 1 = G.dist s y at hd
      have hyp : (G.induce S).Adj b p := dist_eq_one_iff_adj.mp (by omega)
      rw [← only p p.property hp]
      exact hyp.symm

/-- A member at distance greater than one from `s` is strictly closer to `x` than to `s`. -/
private theorem Cut.closer {s x : Fin n} {U : Set (Fin n)} (hc : Cut G s x U)
    {t : Fin n} (ht : t ∈ U) (hd : 1 < G.dist s t) : G.dist x t < G.dist s t := by
  induction d : G.dist s t using Nat.strong_induction_on generalizing t with
  | ind k ih =>
    have hne : s ≠ t := fun e => by subst t; simp at hd
    have hna : ¬G.Adj s t := fun e => by rw [dist_eq_one_iff_adj.mpr e] at hd; omega
    obtain ⟨p, hp⟩ := exists_walk_of_dist_ne_zero (G := G) (u := t) (v := s)
      (by rw [dist_comm]; omega)
    cases p with
    | nil => exact (hne rfl).elim
    | @cons _ y _ hty q =>
      rw [Walk.length_cons, dist_comm] at hp
      have hl := dist_le q
      rw [dist_comm] at hl
      have hu := hty.symm.reachable.dist_triangle_right s
      rw [dist_eq_one_iff_adj.mpr hty.symm] at hu
      obtain ⟨step, last⟩ := hc.2 _ _ hty ht
      by_cases hy : G.Adj s y
      · rw [dist_eq_one_iff_adj.mpr (last hne hna hy)]
        omega
      · have := mt dist_eq_one_iff_adj.mp hy
        have := ih (G.dist s y) (by omega) (step hy) (by omega) rfl
        have := hty.symm.reachable.dist_triangle_right x
        rw [dist_eq_one_iff_adj.mpr hty.symm] at this
        omega

/-- Choose a first step on a shortest path inside `S`. All subsequent steps go to
non-neighbors of the start, hence remain in every cut certified for that first step. -/
private theorem first_step {S : Set (Fin n)} (hS : (G.induce S).Connected) {s t : S}
    (hne : s ≠ t) : ∃ x : S, (G.induce S).Adj s x ∧
      (G.induce S).dist x t + 1 = (G.induce S).dist s t ∧
      ∀ U, Cut G s x U → t.val ∈ U := by
  induction d : (G.induce S).dist s t using Nat.strong_induction_on generalizing t with
  | ind k ih =>
    by_cases hst : (G.induce S).Adj s t
    · exact ⟨t, hst, by simp [← d, dist_eq_one_iff_adj.mpr hst], fun _ hc => hc.1⟩
    obtain ⟨p, htp, hp⟩ := exists_parent hS hne.symm
    have hsp : s ≠ p := fun e => hst (e.symm ▸ htp.symm)
    obtain ⟨x, hx, hxp, hcut⟩ := ih _ (show (G.induce S).dist s p < k by omega) hsp rfl
    refine ⟨x, hx, ?_, fun U hc => (hc.2 _ _ htp.symm (hcut U hc)).1 hst⟩
    have h₁ := hS.dist_triangle (u := x) (v := p) (w := t)
    have h₂ := hS.dist_triangle (u := s) (v := x) (w := t)
    rw [dist_eq_one_iff_adj.mpr htp.symm] at h₁
    rw [dist_eq_one_iff_adj.mpr hx] at h₂
    omega

private theorem hereditary_of_cuts (h : ∀ s x, G.Adj s x → ∃ U, Cut G s x U) :
    IsDistanceHereditary G := by
  intro S hS s t
  induction d : (G.induce S).dist s t using Nat.strong_induction_on generalizing s with
  | ind k ih =>
    by_cases he : s = t
    · subst s; simp_all
    by_cases ha : G.Adj s t
    · rw [← d, dist_eq_one_iff_adj.mpr (induce_adj.mpr ha : (G.induce S).Adj s t),
        dist_eq_one_iff_adj.mpr ha]
    obtain ⟨x, hx, hxt, hu⟩ := first_step hS he
    obtain ⟨U, hc⟩ := h _ _ hx
    have hr : G.Reachable s.val t.val := (hS.preconnected s t).map (Embedding.induce S).toHom
    have hl : G.dist s.val t.val ≤ (G.induce S).dist s t :=
      (Embedding.induce S).toHom.dist_le (hS.preconnected s t)
    have hu' : G.dist x.val t.val < G.dist s.val t.val :=
      hc.closer (hu U hc) (hr.one_lt_dist_of_ne_of_not_adj (mt Subtype.ext he) ha)
    have := ih _ (show (G.induce S).dist x t < k by omega) (s := x) rfl
    omega

/-! ### Checks on the edge list -/

private abbrev Edges := List (ℕ × ℕ)
private abbrev Rows := List (List ℕ)
private abbrev Instance := PathwidthChordalGraphsInstance

private def Simple (n : ℕ) (es : Edges) : Prop :=
  es.Nodup ∧ ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ es

private def arcs (es : Edges) := es ++ es.map fun e => (e.2, e.1)

private def Small (n m : ℕ) (R : Rows) : Prop :=
  R.length ≤ 2 * m ∧ ∀ b ∈ R, b.length ≤ 2 * m ∧ ∀ v ∈ b, v < n

variable {es : Edges} {K : ℕ}

private theorem mem_arcs {u v : ℕ} : (u, v) ∈ arcs es ↔ (u, v) ∈ es ∨ (v, u) ∈ es := by
  simp [arcs]

private theorem ends_lt (hs : Simple n es) {u v : ℕ} (h : (u, v) ∈ arcs es) :
    u < n ∧ v < n ∧ u ≠ v := by
  rcases mem_arcs.mp h with he | he
  · obtain ⟨hu, hv, hne, -⟩ := hs.2 _ he
    exact ⟨hu, hv, hne⟩
  · obtain ⟨hv, hu, hne, -⟩ := hs.2 _ he
    exact ⟨hu, hv, hne.symm⟩

private theorem arc_iff (hs : Simple n es) {u v : Fin n} :
    (u.val, v.val) ∈ arcs es ↔ (Graph (n, es, K)).Adj u v :=
  ⟨fun h => ⟨fun e => (ends_lt hs h).2.2 (congrArg Fin.val e), mem_arcs.mp h⟩,
    fun h => mem_arcs.mpr h.2⟩

private theorem all_arcs (hs : Simple n es) (K : ℕ) (P : ℕ → ℕ → Prop) :
    (∀ e ∈ arcs es, P e.1 e.2) ↔ ∀ u v : Fin n, (Graph (n, es, K)).Adj u v → P u v := by
  refine ⟨fun h u v huv => h _ ((arc_iff hs).mpr huv), ?_⟩
  rintro h ⟨u, v⟩ he
  obtain ⟨hu, hv, -⟩ := ends_lt hs he
  exact h ⟨u, hu⟩ ⟨v, hv⟩ ((arc_iff hs).mp he)

private def Certifies (E : Edges) (s x : ℕ) (L : List ℕ) : Prop :=
  x ∈ L ∧ ∀ e ∈ E, e.1 ∈ L → ((s, e.2) ∉ E → e.2 ∈ L) ∧
    (s ≠ e.1 → (s, e.1) ∉ E → (s, e.2) ∈ E → (x, e.1) ∈ E)

private def Cuts (E : Edges) (R : Rows) : Prop :=
  ∀ e ∈ E, ∃ L ∈ R, Certifies E e.1 e.2 L

private theorem certifies_iff (hs : Simple n es) (K : ℕ) (s x : Fin n) (L : List ℕ) :
    Certifies (arcs es) s x L ↔ Cut (Graph (n, es, K)) s x {v | v.val ∈ L} := by
  unfold Certifies Cut
  rw [all_arcs hs K (fun y z => y ∈ L → ((s.val, z) ∉ arcs es → z ∈ L) ∧
    (s.val ≠ y → (s.val, y) ∉ arcs es → (s.val, z) ∈ arcs es → (x.val, y) ∈ arcs es))]
  simp only [arc_iff (K := K) hs, ne_eq, Fin.val_inj, Set.mem_ofPred_eq]

private theorem cuts_sound (hs : Simple n es) {R : Rows} (h : Cuts (arcs es) R) :
    IsDistanceHereditary (Graph (n, es, K)) := by
  apply hereditary_of_cuts
  intro s x hx
  obtain ⟨L, -, hL⟩ := h _ ((arc_iff hs).mpr hx)
  exact ⟨_, (certifies_iff hs K s x L).mp hL⟩

private theorem cuts_complete (hs : Simple n es) (h : IsDistanceHereditary (Graph (n, es, K))) :
    ∃ R, Cuts (arcs es) R ∧ Small n es.length R := by
  classical
  let A := (arcs es).map Prod.fst
  have len : (arcs es).length = 2 * es.length := by simp [arcs, two_mul]
  have rows : ∀ e ∈ arcs es, ∃ L, Certifies (arcs es) e.1 e.2 L ∧
      L.length ≤ 2 * es.length ∧ ∀ v ∈ L, v < n := by
    apply (all_arcs hs K (fun s x => ∃ L, Certifies (arcs es) s x L ∧
      L.length ≤ 2 * es.length ∧ ∀ v ∈ L, v < n)).mpr
    intro s x hx
    obtain ⟨U, hU⟩ := cut_exists h hx
    let L := A.filter fun v => decide (∃ w : Fin n, w.val = v ∧ w ∈ U)
    have mem (y z : Fin n) (hyz : (Graph (n, es, K)).Adj y z) : y.val ∈ L ↔ y ∈ U := by
      have hy : y.val ∈ A := List.mem_map_of_mem ((arc_iff hs).mpr hyz)
      simp [L, hy, Fin.val_inj]
    refine ⟨L, (certifies_iff hs K s x L).mpr ⟨(mem x s hx.symm).mpr hU.1, ?_⟩,
      (List.length_filter_le _ _).trans (by simp [A, len]), ?_⟩
    · intro y z hyz hy
      obtain ⟨step, last⟩ := hU.2 y z hyz ((mem y z hyz).mp hy)
      exact ⟨fun hz => (mem z y hyz.symm).mpr (step hz), last⟩
    · intro v hv
      obtain ⟨w, rfl, -⟩ := of_decide_eq_true (List.mem_filter.mp hv).2
      exact w.isLt
  choose row hrow using rows
  refine ⟨(arcs es).attach.map (fun e => row e.val e.property), ?_, ?_, ?_⟩
  · exact fun e he => ⟨row e he, List.mem_map_of_mem (List.mem_attach _ ⟨e, he⟩), (hrow e he).1⟩
  · simp [len]
  · rw [List.forall_mem_map]
    exact fun e _ => (hrow e.val e.property).2

/-! ### Sparse path decompositions -/

private def Bags (E : Edges) (K : ℕ) (R : Rows) : Prop :=
  (∀ e ∈ E, ∃ b ∈ R, e.1 ∈ b ∧ e.2 ∈ b) ∧ (∀ b ∈ R, b.length ≤ K + 1) ∧
    ∀ a ∈ R.zipIdx, ∀ b ∈ R.zipIdx, ∀ c ∈ R.zipIdx, ∀ v ∈ a.1,
      a.2 ≤ b.2 → b.2 ≤ c.2 → v ∈ c.1 → v ∈ b.1

/-- Append a singleton for each missing vertex, leaving the other extra bags empty. -/
private theorem bags_sound (hs : Simple n es) {R : Rows} (h : Bags (arcs es) K R) :
    PathwidthChordalGraphsFeasible (n, es, K) := by
  classical
  obtain ⟨edge, bound, run⟩ := h
  simp only [List.forall_mem_zipIdx'] at run
  let X (i : Fin (R.length + n)) := Finset.univ.filter fun v : Fin n =>
    if hi : i.val < R.length then v.val ∈ R[i.val]
    else i.val = R.length + v.val ∧ ∀ b ∈ R, v.val ∉ b
  have left (i : Fin (R.length + n)) (hi : i.val < R.length) (v : Fin n) :
      v ∈ X i ↔ v.val ∈ R[i.val] := by simp [X, hi]
  have right (i : Fin (R.length + n)) (hi : ¬i.val < R.length) (v : Fin n) :
      v ∈ X i ↔ i.val = R.length + v.val ∧ ∀ b ∈ R, v.val ∉ b := by simp [X, hi]
  refine ⟨R.length + n, X, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro v
    by_cases hv : ∃ b ∈ R, v.val ∈ b
    · obtain ⟨b, hb, hv⟩ := hv
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hb
      exact ⟨⟨i, by omega⟩, (left _ hi _).mpr hv⟩
    · push Not at hv
      exact ⟨⟨R.length + v.val, by omega⟩, (right _ (by simp) _).mpr ⟨rfl, hv⟩⟩
  · intro u v huv
    obtain ⟨b, hb, hu, hv⟩ := edge _ ((arc_iff hs).mpr huv)
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hb
    exact ⟨⟨i, by omega⟩, (left _ hi _).mpr hu, (left _ hi _).mpr hv⟩
  · intro v i j k hij hjk hi hk
    by_cases hk' : k.val < R.length
    · rw [left _ hk'] at hk
      rw [left _ (by omega)] at hi ⊢
      exact run i.val _ j.val _ k.val _ _ hi hij hjk hk
    obtain ⟨he, hmiss⟩ := (right _ hk' _).mp hk
    by_cases hi' : i.val < R.length
    · exact (hmiss _ (List.getElem_mem hi') ((left _ hi' _).mp hi)).elim
    have := ((right _ hi' _).mp hi).1
    rwa [show j = i by omega]
  · intro i
    by_cases hi : i.val < R.length
    · refine le_trans ?_ ((List.toFinset_card_le _).trans (bound _ (List.getElem_mem hi)))
      exact Finset.card_le_card_of_injOn Fin.val
        (fun v hv => List.mem_toFinset.mpr ((left _ hi _).mp hv)) (fun _ _ _ _ e => Fin.ext e)
    refine le_trans (Finset.card_le_one.mpr ?_) (Nat.le_add_left 1 K)
    intro u hu v hv
    have := ((right _ hi _).mp hu).1
    have := ((right _ hi _).mp hv).1
    omega

/-- Select one time per oriented edge and restrict the selected bags to edge endpoints. -/
private theorem bags_complete (hs : Simple n es) (h : PathwidthChordalGraphsFeasible (n, es, K)) :
    ∃ R, Bags (arcs es) K R ∧ Small n es.length R := by
  classical
  obtain ⟨r, X, ⟨-, edge, run⟩, bound⟩ := h
  let A := ((arcs es).map Prod.fst).toFinset
  let B (t : Fin r) := (X t).map Fin.valEmbedding ∩ A
  have mem (v : Fin n) (t : Fin r) : v.val ∈ B t ↔ v ∈ X t ∧ v.val ∈ A := by
    simp [B, Fin.val_inj]
  have hit : ∀ e ∈ arcs es, ∃ t, e.1 ∈ B t ∧ e.2 ∈ B t := by
    apply (all_arcs hs K (fun u v => ∃ t, u ∈ B t ∧ v ∈ B t)).mpr
    intro u v huv
    obtain ⟨t, hu, hv⟩ := edge _ _ huv
    have active {a b : Fin n} (hab : (Graph (n, es, K)).Adj a b) : a.val ∈ A :=
      List.mem_toFinset.mpr (List.mem_map_of_mem ((arc_iff hs).mpr hab))
    exact ⟨t, (mem _ _).mpr ⟨hu, active huv⟩, (mem _ _).mpr ⟨hv, active huv.symm⟩⟩
  choose time htime using hit
  let T := ((arcs es).attach.map fun e => time e.val e.property).toFinset
  let stamp := T.orderIsoOfFin rfl
  let row (i : Fin T.card) := (B (stamp i).val).toList
  have len : (arcs es).length = 2 * es.length := by simp [arcs, two_mul]
  refine ⟨List.ofFn row, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro e he
    have ht : time e he ∈ T := List.mem_toFinset.mpr
      (List.mem_map_of_mem (List.mem_attach _ ⟨e, he⟩))
    obtain ⟨i, hi⟩ := stamp.surjective ⟨time e he, ht⟩
    refine ⟨row i, List.mem_ofFn.mpr ⟨i, rfl⟩, ?_⟩
    simpa [row, hi] using htime e he
  · intro b hb
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hb
    simp only [row, Finset.length_toList]
    exact (Finset.card_le_card Finset.inter_subset_left).trans (by simpa using bound (stamp i).val)
  · simp only [List.forall_mem_zipIdx', List.getElem_ofFn, row, Finset.mem_toList]
    intro i hi j hj k hk v hv hij hjk hw
    obtain ⟨u, -, rfl⟩ := Finset.mem_map.mp (Finset.mem_inter.mp hv).1
    rw [show Fin.valEmbedding u = u.val from rfl] at hv hw ⊢
    rw [mem] at hv hw ⊢
    exact ⟨run u _ _ _ (stamp.monotone hij) (stamp.monotone hjk) hv.1 hw.1, hv.2⟩
  · rw [List.length_ofFn]
    exact (List.toFinset_card_le _).trans (by simp [len])
  · intro b hb
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hb
    simp only [row, Finset.length_toList, Finset.mem_toList]
    refine ⟨(Finset.card_le_card Finset.inter_subset_right).trans
      ((List.toFinset_card_le _).trans (by simp [len])), ?_⟩
    intro v hv
    obtain ⟨u, -, rfl⟩ := Finset.mem_map.mp (Finset.mem_inter.mp hv).1
    exact u.isLt

/-! ### The certificate and its length -/

private abbrev Data := Instance × Rows × Rows

private def Accepts (p : Data) : Prop :=
  Simple p.1.1 p.1.2.1 ∧ 0 < p.1.2.2 ∧ Cuts (arcs p.1.2.1) p.2.1 ∧
    Bags (arcs p.1.2.1) p.1.2.2 p.2.2

private theorem sound {i : Instance} {c : Rows × Rows} (h : Accepts (i, c)) :
    WellFormed i ∧ PathwidthChordalGraphsFeasible i := by
  obtain ⟨hs, hk, hc, hb⟩ := h
  exact ⟨⟨hs, cuts_sound hs hc, hk⟩, bags_sound hs hb⟩

private theorem complete {i : Instance} (hw : WellFormed i)
    (hf : PathwidthChordalGraphsFeasible i) : ∃ c : Rows × Rows, Accepts (i, c) ∧
      (bitEncode c).length ≤ 24 * ((bitEncode i).length + 1) ^ 3 := by
  obtain ⟨n, es, K⟩ := i
  obtain ⟨C, hc, sc⟩ := cuts_complete hw.1 hw.2.1
  obtain ⟨B, hb, sb⟩ := bags_complete hw.1 hf
  refine ⟨(C, B), ⟨hw.1, hw.2.2, hc, hb⟩, ?_⟩
  have hm := PolyRaw.length_le_encode_list es
  set L := (bitEncode (n, es, K)).length with hL
  simp only [PolyRaw.length_encode_prod] at hL
  have size (R : Rows) (h : Small n es.length R) :
      (bitEncode R).length ≤ 2 * L * (2 * (2 * L * L) + 1) := by
    refine (PolyRaw.length_encode_list_le R (2 * L * L) fun b hb => ?_).trans
      (Nat.mul_le_mul_right _ (h.1.trans (by omega)))
    obtain ⟨hl, hv⟩ := h.2 b hb
    exact (PolyRaw.length_encode_list_le b _ fun v hv' => PolyRaw.length_encode_nat_mono
      (hv v hv').le).trans (Nat.mul_le_mul (hl.trans (by omega)) (by omega))
  rw [PolyRaw.length_encode_prod]
  nlinarith [size C sc, size B sb]

/-! ### Membership in NP -/

attribute [local fun_prop] PolyRaw.le

open Classical in
private theorem polyAccepts : PolyRaw fun z : Data => decide (Accepts z) := by
  simp only [Accepts, Simple, Cuts, Certifies, Bags, arcs, ← List.dedup_eq_self,
    List.decide_forall_mem, List.decide_exists_mem, Bool.decide_and]
  simp only [ne_eq, imp_iff_not_or, Bool.decide_and, Bool.decide_or, decide_not]
  fun_prop

/-- **PATHWIDTH OF DISTANCE-HEREDITARY GRAPHS belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem pathwidthDistanceHereditaryGraphs_mem_NP :
    pathwidthDistanceHereditaryGraphsDec ∈ Cslib.Complexity.NP := by
  classical
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  have cr := polyCanonical_list (polyCanonical_list cn)
  have dr := polyDecodable_list (polyDecodable_list dn)
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ PathwidthChordalGraphsFeasible i)
    (polyCanonical_prod cn (polyCanonical_prod (polyCanonical_list (polyCanonical_prod cn cn)) cn))
    (polyDecodable_prod dn (polyDecodable_prod (polyDecodable_list (polyDecodable_prod dn dn)) dn))
    (polyCanonical_prod cr cr) (polyDecodable_prod dr dr) (fun x => ?_) polyAccepts
    (fun i c h => sound (of_decide_eq_true h)) (Polynomial.C 24 * (Polynomial.X + 1) ^ 3)
    (fun i hi => by simpa using complete hi.1 hi.2)
  unfold pathwidthDistanceHereditaryGraphsDec
  cases bitDecode (α := Instance) x <;> simp

end MetaMathlibExt.Complexity.NPComplete.PathwidthDistanceHereditaryGraphs
