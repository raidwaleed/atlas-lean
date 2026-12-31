/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.SteinerTreeChordalBipartiteDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.List.ProdSigma

/-!
# Steiner tree in chordal bipartite graphs belongs to NP

For every three-edge walk `a b c d` whose ends are not adjacent, keep only edges between
vertices that can lie on a chordless return path: among the neighbours of `b` only `a` is
allowed, and among the neighbours of `c` only `d`. In a bipartite graph a shortest remaining
return path would close a chordless cycle of length at least six. Conversely any such cycle
supplies a return path. We certify disconnection by cuts and terminal connectivity by a table
of decreasing ranks on pairs of vertices in the selected subgraph. For a yes-instance, edge
endpoints and terminals suffice for both constructions, even with a binary vertex count.
-/

namespace MetaMathlibExt.Complexity.NPComplete.SteinerTreeChordalBipartite

open SimpleGraph SimpleGraph.Walk
open SteinerTree (SteinerTreeInstance SteinerTreeFeasible)

section Cycles

variable {V : Type*} {G : SimpleGraph V} {a b c d : V}

private def triple (R : V → V → Prop) (a b c d : V) : Prop :=
  R a b ∧ R b c ∧ R c d ∧ ¬R d a

private def allowed (R : V → V → Prop) (a b c d x : V) : Prop :=
  (R b x → x = a) ∧ (R c x → x = d)

private def remaining (G : SimpleGraph V) (a b c d : V) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ allowed G.Adj a b c d x ∧ allowed G.Adj a b c d y
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

-- A subwalk between adjacent vertices of a shortest walk has length one.
private theorem shortest_chordless {p : G.Walk a b} (hp : p.length = G.dist a b) :
    p.IsChordless := by
  have segment {x y : V} (h : G.Adj x y) {q : G.Walk x y} (hq : q.IsSubwalk p) :
      s(x, y) ∈ p.edges := by
    have hl := (length_eq_dist_of_subwalk hp hq).trans (dist_eq_one_iff_adj.mpr h)
    apply hq.edges_subset
    rw [eq_of_length_le_one hl.le (show h.toWalk.length ≤ 1 by simp)]
    simp
  apply isChordless_iff_forall_mem_edges.mpr
  intro x y hx hy h
  obtain ⟨l, r, he⟩ := mem_support_iff_exists_append.mp hx
  rw [he, mem_support_append_iff] at hy
  rcases hy with hy | hy
  · obtain ⟨_, q, hq⟩ := mem_support_iff_exists_append.mp hy
    rw [Sym2.eq_swap]
    exact segment h.symm ((isSubwalk_of_append_right hq).trans (isSubwalk_of_append_left he))
  · obtain ⟨q, _, hq⟩ := mem_support_iff_exists_append.mp hy
    exact segment h ((isSubwalk_of_append_left hq).trans (isSubwalk_of_append_right he))

private theorem no_return (hg : IsChordalBipartite G) (ht : triple G.Adj a b c d) :
    ¬(remaining G a b c d).Reachable d a := by
  intro hr
  obtain ⟨hab, hbc, hcd, hda⟩ := ht
  obtain ⟨q, hq, hm⟩ := hr.exists_path_of_dist
  have le : remaining G a b c d ≤ G := fun _ _ h => h.1
  let p := q.mapLe le
  let w := cons hab (cons hbc (cons hcd p))
  have hl : 6 ≤ w.length := by
    obtain ⟨m, he⟩ := isBipartite_iff_forall_walk_even_length.mp hg.1 a w
    have hn : p.length ≠ 1 := fun h => hda (adj_of_length_eq_one h)
    simp only [w, length_cons] at he ⊢
    omega
  have clean : ∀ x ∈ p.support, allowed G.Adj a b c d x := by
    intro x hx
    rw [show p = q.mapLe le from rfl, support_mapLe_eq_support] at hx
    have hn : ¬q.Nil := by
      rw [← length_eq_zero_iff]
      simp only [w, p, length_cons, length_mapLe] at hl
      omega
    obtain ⟨e, he, hx⟩ := (mem_support_iff_exists_mem_edges_of_not_nil hn).mp hx
    induction e using Sym2.inductionOn with
    | _ u v =>
      have huv := q.adj_of_mem_edges he
      rcases Sym2.mem_iff.mp hx with rfl | rfl
      · exact huv.2.1
      · exact huv.2.2
  have hb : b ∉ p.support := fun h => hda (by rw [(clean b h).2 hbc.symm] at hab; exact hab.symm)
  have hc : c ∉ p.support := fun h => hda (by rw [(clean c h).1 hbc] at hcd; exact hcd.symm)
  have hw : w.IsCycle := by
    simp only [w, cons_isCycle_iff, cons_isPath_iff, support_cons, List.mem_cons, edges_cons]
    refine ⟨⟨⟨(isPath_mapLe le).mpr hq, hc⟩, not_or.mpr ⟨hbc.ne, hb⟩⟩, ?_⟩
    have ha := p.end_mem_support
    have hd := p.start_mem_support
    have hn : s(a, b) ∉ p.edges := fun hm => hb (p.snd_mem_support_of_mem_edges hm)
    have hne := hbc.ne
    grind only [Sym2.eq_iff]
  obtain ⟨e, he⟩ := hg.2 a w hw hl
  have hp : p.IsChordless := by
    apply isChordless_iff_forall_mem_edges.mpr
    intro x y hx hy hxy
    have h : (remaining G a b c d).Adj x y := ⟨hxy, clean x hx, clean y hy⟩
    simp only [p, support_mapLe_eq_support, edges_mapLe_eq_edges] at hx hy ⊢
    exact (shortest_chordless hm).mem_edges hx hy h
  suffices w.IsChordless from this he
  apply isChordless_iff_forall_mem_edges.mpr
  intro x y hx hy hxy
  have ha := p.end_mem_support
  have hd := p.start_mem_support
  simp only [w, support_cons, List.mem_cons, edges_cons] at hx hy ⊢
  have hsym := hxy.symm
  have hne := hxy.ne
  have caseB (z) (hz : z ∈ p.support) := (clean z hz).1
  have caseC (z) (hz : z ∈ p.support) := (clean z hz).2
  have both (hx : x ∈ p.support) (hy : y ∈ p.support) := hp.mem_edges hx hy hxy
  grind only [Sym2.eq_iff]

private theorem of_no_return (hg : G.IsBipartite)
    (h : ∀ a b c d, triple G.Adj a b c d → ¬(remaining G a b c d).Reachable d a) :
    IsChordalBipartite G := by
  refine ⟨hg, ?_⟩
  intro a w hw hl
  by_contra! he
  have chordless : w.IsChordless := fun {e} => he e
  cases w with
  | nil => simp at hl
  | @cons _ b _ hab w =>
    cases w with
    | nil => simp at hl
    | @cons _ c _ hbc w =>
      cases w with
      | nil => simp at hl
      | @cons _ d _ hcd p =>
        simp only [cons_isCycle_iff, cons_isPath_iff, support_cons, List.mem_cons,
          not_or] at hw
        obtain ⟨⟨⟨hp, hc⟩, hbc', hb⟩, -⟩ := hw
        have hd := p.start_mem_support
        have ha := p.end_mem_support
        have edges := isChordless_iff_forall_mem_edges.mp chordless
        simp only [edges_cons, support_cons, List.mem_cons] at edges
        have hda : ¬ G.Adj d a := by
          intro hda
          have hm := edges (.inr (.inr (.inr hd))) (.inl rfl) hda
          have hm' : s(d, a) ∈ p.edges := by grind only [Sym2.eq_iff]
          have := hp.length_eq_one_of_mem_edges hm'
          simp only [length_cons] at hl
          omega
        apply h a b c d ⟨hab, hbc, hcd, hda⟩
        have clean : ∀ x ∈ p.support, allowed G.Adj a b c d x := by
          intro x hx
          constructor
          · intro hbx
            have hm := edges (.inr (.inl rfl)) (.inr (.inr (.inr hx))) hbx
            have hn : s(b, x) ∉ p.edges := fun m => hb (p.fst_mem_support_of_mem_edges m)
            grind only [Sym2.eq_iff]
          · intro hcx
            have hm := edges (.inr (.inr (.inl rfl))) (.inr (.inr (.inr hx))) hcx
            have hn : s(c, x) ∉ p.edges := fun m => hc (p.fst_mem_support_of_mem_edges m)
            grind only [Sym2.eq_iff]
        exact ⟨p.transfer _ (by
          intro e he
          induction e using Sym2.inductionOn with
          | _ x y => exact ⟨p.adj_of_mem_edges he, clean x (p.fst_mem_support_of_mem_edges he),
              clean y (p.snd_mem_support_of_mem_edges he)⟩)⟩

end Cycles

/-! ### A list of cuts on the active vertices -/

private abbrev Edges := List (ℕ × ℕ × ℕ)
private abbrev Cert := ℕ × List ℕ × List ℕ × List (List ℕ)

private def linked (E : Edges) (x y : ℕ) : Prop :=
  x ≠ y ∧ ∃ e ∈ E, (e.1 = x ∧ e.2.1 = y) ∨ (e.1 = y ∧ e.2.1 = x)

private theorem linked_iff {i : SteinerTreeInstance} {T : Edges} {x y : Fin i.1} :
    linked T x y ↔ (SteinerTree.Graph i T).Adj x y := by
  change _ ↔ x ≠ y ∧ ((x.val, y.val) ∈ T.map (fun e => (e.1, e.2.1)) ∨
    (y.val, x.val) ∈ T.map (fun e => (e.1, e.2.1)))
  simp only [linked, ne_eq, Fin.ext_iff, List.mem_map, Prod.mk.injEq, and_or_left, exists_or]

private theorem linked.left_mem {E : Edges} {x y : ℕ} {L : List ℕ} (h : linked E x y)
    (ends : ∀ e ∈ E, e.1 ∈ L ∧ e.2.1 ∈ L) : x ∈ L := by
  obtain ⟨-, e, he, hxy⟩ := h
  rcases hxy with ⟨rfl, -⟩ | ⟨-, rfl⟩
  · exact (ends e he).1
  · exact (ends e he).2

private def separates (E : Edges) (L : List ℕ) (a b c d : ℕ) (S : List ℕ) : Prop :=
  d ∈ S ∧ a ∉ S ∧ ∀ x ∈ L, ∀ y ∈ L, linked E x y →
    allowed (linked E) a b c d x → allowed (linked E) a b c d y → (x ∈ S ↔ y ∈ S)

-- The first field supplies the predecessor of the vertex budget. No quantifier ranges
-- over all vertices: the list L only has to cover the two ends of each edge.
private def valid (i : SteinerTreeInstance) (q : Cert) : Prop :=
  0 < i.1 ∧ q.1 + 1 = i.2.2.2 ∧
  (∀ e ∈ i.2.1, e.2.2 = 1 ∧ e.1 ∈ q.2.1 ∧ e.2.1 ∈ q.2.1) ∧
  (∀ x ∈ q.2.1, ∀ y ∈ q.2.1, linked i.2.1 x y → ¬(x ∈ q.2.2.1 ↔ y ∈ q.2.2.1)) ∧
  ∀ a ∈ q.2.1, ∀ b ∈ q.2.1, ∀ c ∈ q.2.1, ∀ d ∈ q.2.1,
    triple (linked i.2.1) a b c d → ∃ S ∈ q.2.2.2, separates i.2.1 q.2.1 a b c d S

private theorem valid_sound {i : SteinerTreeInstance} {q : Cert} (hv : valid i q)
    (hi : SteinerTree.WellFormed i) : WellFormed i := by
  obtain ⟨k, L, C, cuts⟩ := q
  obtain ⟨hn, hk, he, hc, hs⟩ := hv
  let G := SteinerTree.Graph i i.2.1
  have cover {x y : Fin i.1} (h : G.Adj x y) : x.val ∈ L :=
    (linked_iff.mpr h).left_mem fun e hem => (he e hem).2
  have hb : G.IsBipartite := by
    refine ⟨Coloring.mk (fun x => if x.val ∈ C then (0 : Fin 2) else 1) ?_⟩
    intro x y hxy
    have h := hc _ (cover hxy) _ (cover hxy.symm) (linked_iff.mpr hxy)
    split_ifs <;> first | decide | exact (h (by tauto)).elim
  refine ⟨hi, fun e h => (he e h).1, of_no_return hb ?_, hn, by omega⟩
  intro a b c d ht hr
  obtain ⟨hab, hbc, hcd, hda⟩ := ht
  obtain ⟨S, -, hd, ha, hS⟩ := hs _ (cover hab) _ (cover hbc) _ (cover hcd) _ (cover hcd.symm)
    ⟨linked_iff.mpr hab, linked_iff.mpr hbc, linked_iff.mpr hcd, mt linked_iff.mp hda⟩
  have step {x y} (h : (remaining G a b c d).Adj x y) : x.val ∈ S ↔ y.val ∈ S := by
    apply hS _ (cover h.1) _ (cover h.1.symm) (linked_iff.mpr h.1)
    · simpa only [allowed, linked_iff, ← Fin.ext_iff] using h.2.1
    · simpa only [allowed, linked_iff, ← Fin.ext_iff] using h.2.2
  have keep {x y} (p : (remaining G a b c d).Walk x y) : x.val ∈ S ↔ y.val ∈ S := by
    induction p with
    | nil => rfl
    | cons h _ ih => exact (step h).trans ih
  exact ha ((keep hr.some).mp hd)

private noncomputable def side {n : ℕ} (U : List (Fin n))
    (P : Fin n → Prop) : List ℕ := by
  classical
  exact (U.filter (fun x => decide (P x))).map Fin.val

private theorem side_mem {n : ℕ} {U : List (Fin n)} {x : Fin n}
    (hx : x ∈ U) (P : Fin n → Prop) : x.val ∈ side U P ↔ P x := by
  simp [side, ← Fin.ext_iff, hx]

private noncomputable def cert (i : SteinerTreeInstance) (U : List (Fin i.1))
    (f : Fin i.1 → Fin 2) : Cert :=
  let pairs := U ×ˢ U
  (i.2.2.2 - 1, U.map Fin.val, side U (fun x => f x = 0),
    (pairs ×ˢ pairs).map fun t =>
      side U ((remaining (SteinerTree.Graph i i.2.1) t.1.1 t.1.2 t.2.1 t.2.2).Reachable t.2.2))

private theorem valid_cert {i : SteinerTreeInstance} (hw : WellFormed i) (U : List (Fin i.1))
    (hu : ∀ e ∈ i.2.1, e.1 ∈ U.map Fin.val ∧ e.2.1 ∈ U.map Fin.val)
    (f : (SteinerTree.Graph i i.2.1).Coloring (Fin 2)) : valid i (cert i U f) := by
  obtain ⟨-, he, hg, hn, hk⟩ := hw
  simp only [valid, cert, List.forall_mem_map]
  refine ⟨hn, by omega, fun e h => ⟨he e h, hu e h⟩, ?_, ?_⟩
  · intro x hx y hy hxy
    rw [side_mem hx, side_mem hy]
    have h := f.valid (linked_iff.mp hxy)
    omega
  intro a ha b hb c hc d hd ht
  let H := remaining (SteinerTree.Graph i i.2.1) a b c d
  have h : ¬H.Reachable d a := no_return hg (by simpa only [triple, linked_iff] using ht)
  refine ⟨side U (H.Reachable d), List.mem_map.mpr ⟨((a, b), (c, d)),
    by simp [ha, hb, hc, hd], rfl⟩, (side_mem hd _).mpr .rfl, mt (side_mem ha _).mp h, ?_⟩
  simp only [List.forall_mem_map, allowed, linked_iff, ← Fin.ext_iff]
  intro x hx y hy hxy px py
  have e : H.Adj x y := ⟨hxy, px, py⟩
  rw [side_mem hx, side_mem hy]
  exact ⟨fun h => h.trans e.reachable, fun h => h.trans e.symm.reachable⟩

/-! ### Connecting the terminals -/

-- Each row (x, y, k) claims reachability from x to y in the selected edges. A nontrivial
-- row needs one edge to a row with the same destination and a strictly smaller rank.
private abbrev Table := List (ℕ × ℕ × ℕ)
private abbrev Witness := Edges × Table × Cert

private def check (i : SteinerTreeInstance) (w : Witness) : Prop :=
  SteinerTree.WellFormed i ∧ valid i w.2.2 ∧
  w.1 = i.2.1.filter (fun e => decide (e ∈ w.1)) ∧ (w.1.map fun e => e.2.2).sum ≤ w.2.2.1 ∧
  (∀ a ∈ i.2.2.1, ∀ b ∈ i.2.2.1, ∃ p ∈ w.2.1, p.1 = a ∧ p.2.1 = b) ∧
  ∀ p ∈ w.2.1, p.1 = p.2.1 ∨ ∃ q ∈ w.2.1,
    q.1 < i.1 ∧ linked w.1 p.1 q.1 ∧ q.2.1 = p.2.1 ∧ q.2.2 < p.2.2

private theorem sound {i : SteinerTreeInstance} {w : Witness} (h : check i w) :
    WellFormed i ∧ SteinerTreeFeasible (toEdgeBudget i) := by
  obtain ⟨T, D, c⟩ := w
  obtain ⟨hi, hv, ht, hk, hp, hs⟩ := h
  have reach (k : ℕ) (x y : Fin i.1) (hm : (x.val, y.val, k) ∈ D) :
      (SteinerTree.Graph i T).Reachable x y := by
    induction k using Nat.strong_induction_on generalizing x with
    | ind k ih =>
      rcases hs _ hm with he | ⟨⟨z, b, m⟩, hz, hzn, hxz, hb, hmk⟩
      · exact (Fin.ext he : x = y) ▸ Reachable.rfl
      · change b = y.val at hb
        subst b
        have step : (SteinerTree.Graph i T).Adj x ⟨z, hzn⟩ := linked_iff.mp hxz
        exact step.reachable.trans (ih m hmk ⟨z, hzn⟩ hz)
  have sub : T.Sublist i.2.1 := by
    dsimp only at ht
    rw [ht]
    exact List.filter_sublist
  refine ⟨valid_sound hv hi, T, sub, ?_, hi.2.2.2.2, ?_⟩
  · change (T.map fun e => e.2.2).sum ≤ i.2.2.2 - 1
    rw [← hv.2.1, Nat.add_sub_cancel]
    exact hk
  · intro a ha hna b hb hnb
    obtain ⟨⟨x, y, k⟩, hm, rfl, rfl⟩ := hp a ha b hb
    exact reach k ⟨x, hna⟩ ⟨y, hnb⟩ hm

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop
open PolyRaw (length_encode_list_le length_encode_prod)

attribute [local fun_prop] PolyRaw.le PolyRaw.listSum in
open Classical in
private theorem polyCheck : PolyRaw fun z : SteinerTreeInstance × Witness =>
    decide (check z.1 z.2) := by
  have implies (p q : Prop) [Decidable (p → q)] [Decidable p] [Decidable q] :
      decide (p → q) = (!decide p || decide q) := by
    rw [Bool.eq_iff_iff]
    simp [imp_iff_not_or]
  simp only [check, SteinerTree.WellFormed, valid, triple, separates, allowed, linked,
    ← List.dedup_eq_self, ne_eq, List.decide_forall_mem, List.decide_exists_mem, Bool.decide_and,
    Bool.decide_or, ↓decide_not, implies, Bool.decide_iff_dist, beq_eq_decide]
  fun_prop

/-! ### Size of the constructed witness -/

private theorem cert_size {i : SteinerTreeInstance} {N : ℕ} (hn : i.1.size ≤ N + 1)
    (hk : i.2.2.2.size ≤ N + 1) {U : List (Fin i.1)} (hu : U.length ≤ 2 * N)
    (f : Fin i.1 → Fin 2) : (bitEncode (cert i U f)).length ≤ 300 * (N + 1) ^ 6 := by
  let B := 2 * N * (2 * (N + 1) + 1)
  have bound (L : List (Fin i.1)) (hl : L.length ≤ 2 * N) :
      (bitEncode (L.map Fin.val)).length ≤ B := by
    refine (length_encode_list_le _ (B := N + 1) ?_).trans
      (Nat.mul_le_mul_right _ (by simpa using hl))
    intro x hx
    obtain ⟨y, -, rfl⟩ := List.mem_map.mp hx
    rw [BinaryNatEncoding.length_bitEncode]
    exact (Nat.size_le_size y.isLt.le).trans hn
  have hs (P : Fin i.1 → Prop) : (bitEncode (side U P)).length ≤ B :=
    bound _ ((List.length_filter_le ..).trans hu)
  let t := cert i U f
  have ht : (bitEncode t.2.2.2).length ≤ (2 * N) ^ 4 * (2 * B + 1) := by
    refine (length_encode_list_le _ (B := B) ?_).trans (Nat.mul_le_mul_right _ ?_)
    · intro S hS
      obtain ⟨p, -, rfl⟩ := List.mem_map.mp hS
      exact hs _
    · simp only [t, cert, List.length_map, List.length_product]
      rw [show (2 * N) ^ 4 = 2 * N * (2 * N) * (2 * N * (2 * N)) by ring]
      gcongr
  have hk' : (bitEncode t.1).length ≤ N + 1 := by
    rw [BinaryNatEncoding.length_bitEncode]
    exact (Nat.size_le_size (Nat.sub_le _ _)).trans hk
  have hl : (bitEncode t.2.1).length ≤ B := bound U hu
  have hc : (bitEncode t.2.2.1).length ≤ B := hs _
  change (bitEncode t).length ≤ _
  simp only [length_encode_prod]
  unfold B at ht hl hc
  ring_nf at ht hl hc ⊢
  omega

private theorem complete {i : SteinerTreeInstance} (hw : WellFormed i)
    (hf : SteinerTreeFeasible (toEdgeBudget i)) :
    ∃ w : Witness, check i w ∧ (bitEncode w).length ≤ 400 * ((bitEncode i).length + 1) ^ 6 := by
  classical
  obtain ⟨T, hT, hk, hr, hp⟩ := hf
  simp only [toEdgeBudget] at hT hk hr hp
  let U : List (Fin i.1) :=
    i.2.1.attach.map (fun e => ⟨e.val.1, (hw.1.2.1 e.val e.property).1⟩) ++
    i.2.1.attach.map (fun e => ⟨e.val.2.1, (hw.1.2.1 e.val e.property).2.1⟩) ++
    i.2.2.1.attach.map (fun t => ⟨t.val, hr _ t.property⟩)
  have ends (e) (he : e ∈ i.2.1) : e.1 ∈ U.map Fin.val ∧ e.2.1 ∈ U.map Fin.val := by
    simp only [U, List.map_append, List.map_map, List.mem_append]
    exact ⟨.inl (.inl (List.mem_map.mpr ⟨⟨e, he⟩, List.mem_attach .., rfl⟩)),
      .inl (.inr (List.mem_map.mpr ⟨⟨e, he⟩, List.mem_attach .., rfl⟩))⟩
  let G := SteinerTree.Graph i T
  let pairs := (U ×ˢ U).filter (fun p => decide (G.Reachable p.1 p.2))
  let D := pairs.map fun p => (p.1.val, p.2.val, G.dist p.1 p.2)
  have row {x y : Fin i.1} (hx : x ∈ U) (hy : y ∈ U) (h : G.Reachable x y) :
      (x.val, y.val, G.dist x y) ∈ D :=
    List.mem_map.mpr ⟨(x, y), by simp [pairs, hx, hy, h], rfl⟩
  obtain ⟨f⟩ := hw.2.2.1.1
  refine ⟨(T, D, cert i U f), ⟨hw.1, valid_cert hw U ends f, ?_, hk, ?_, ?_⟩, ?_⟩
  · have h := hT.filter (fun e => decide (e ∈ T))
    rw [List.filter_eq_self.mpr (fun e he => decide_eq_true he)] at h
    exact h.eq_of_length_le ((hw.1.1.filter _).subperm (fun _ he =>
      of_decide_eq_true (List.mem_filter.mp he).2)).length_le
  · have mem (t) (ht : t ∈ i.2.2.1) : (⟨t, hr t ht⟩ : Fin i.1) ∈ U :=
      List.mem_append_right _ (List.mem_map.mpr ⟨⟨t, ht⟩, List.mem_attach .., rfl⟩)
    intro a ha b hb
    exact ⟨_, row (mem a ha) (mem b hb) (hp a ha _ b hb _), rfl, rfl⟩
  · intro p hm
    obtain ⟨⟨x, y⟩, hxy, rfl⟩ := List.mem_map.mp hm
    obtain ⟨hu, h⟩ := List.mem_filter.mp hxy
    have r : G.Reachable x y := of_decide_eq_true h
    obtain ⟨w, hw'⟩ := r.exists_walk_length_eq_dist
    cases w with
    | nil => exact .inl rfl
    | @cons _ z _ hxz w =>
      have hz : z ∈ U := by
        apply (List.mem_map_of_injective Fin.val_injective).mp
        exact (linked_iff.mpr hxz.symm).left_mem fun e he => ends e (hT.subset he)
      exact .inr ⟨_, row hz (List.mem_product.mp hu).2 ⟨w⟩, z.isLt, linked_iff.mpr hxz, rfl,
        (dist_le w).trans_lt (by rw [← hw', length_cons]; exact Nat.lt_succ_self _)⟩
  · let N := (bitEncode i).length
    have hn : i.1.size ≤ N + 1 ∧ i.2.2.2.size ≤ N + 1 ∧ U.length ≤ 2 * N ∧
        (bitEncode i.2.1).length ≤ N := by
      have := PolyRaw.length_le_encode_list i.2.1
      have := PolyRaw.length_le_encode_list i.2.2.1
      simp only [N, U, length_encode_prod, BinaryNatEncoding.length_bitEncode,
        List.length_append, List.length_map, List.length_attach]
      omega
    have hc := cert_size hn.1 hn.2.1 hn.2.2.1 f
    have he := (Cslib.Complexity.PolyTimeKit.length_bitEncode_sublist hT).trans hn.2.2.2
    have hd : (bitEncode D).length ≤ (2 * N) ^ 2 * (2 * (5 * (N + 1) + 2) + 1) := by
      refine (length_encode_list_le D (5 * (N + 1) + 2) ?_).trans (Nat.mul_le_mul_right _ ?_)
      · intro p hm
        obtain ⟨⟨x, y⟩, hxy, rfl⟩ := List.mem_map.mp hm
        have h : G.Reachable x y := of_decide_eq_true (List.mem_filter.mp hxy).2
        obtain ⟨w, hw', heq⟩ := h.exists_path_of_dist
        have hd : G.dist x y < i.1 := by simpa only [heq, Nat.card_fin] using hw'.length_lt_natCard
        have small (z : ℕ) (hz : z < i.1) := (Nat.size_le_size hz.le).trans hn.1
        simp only [length_encode_prod, BinaryNatEncoding.length_bitEncode]
        have := small x x.isLt
        have := small y y.isLt
        have := small _ hd
        omega
      · simp only [D, List.length_map, pairs, sq]
        apply (List.length_filter_le ..).trans
        rw [List.length_product]
        exact Nat.mul_le_mul hn.2.2.1 hn.2.2.1
    rw [length_encode_prod, length_encode_prod (D, cert i U f)]
    change 2 * (bitEncode T).length + 1 + (2 * (bitEncode D).length + 1 +
      (bitEncode (cert i U f)).length) ≤ 400 * (N + 1) ^ 6
    ring_nf at hc hd ⊢
    omega

/-- **STEINER TREE IN CHORDAL BIPARTITE GRAPHS belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem steinerTreeChordalBipartite_mem_NP :
    steinerTreeChordalBipartiteDec ∈ Cslib.Complexity.NP := by
  classical
  have c := polyCanonical_nat
  have d := polyDecodable_nat
  have cl := polyCanonical_list c
  have dl := polyDecodable_list d
  have ce := polyCanonical_list (polyCanonical_prod c (polyCanonical_prod c c))
  have de := polyDecodable_list (polyDecodable_prod d (polyDecodable_prod d d))
  have cc := polyCanonical_prod c
    (polyCanonical_prod cl (polyCanonical_prod cl (polyCanonical_list cl)))
  have dc := polyDecodable_prod d
    (polyDecodable_prod dl (polyDecodable_prod dl (polyDecodable_list dl)))
  refine mem_NP_of_polyRaw (α := SteinerTreeInstance) (β := Witness)
    (polyCanonical_prod c (polyCanonical_prod ce (polyCanonical_prod cl c)))
    (polyDecodable_prod d (polyDecodable_prod de (polyDecodable_prod dl d)))
    (polyCanonical_prod ce (polyCanonical_prod ce cc))
    (polyDecodable_prod de (polyDecodable_prod de dc))
    (P := fun i => WellFormed i ∧ SteinerTreeFeasible (toEdgeBudget i))
    (fun x => ?_) polyCheck (fun _ _ h => sound (of_decide_eq_true h))
    (Polynomial.C 400 * (Polynomial.X + 1) ^ 6) (fun i h => ?_)
  · cases h : bitDecode (α := SteinerTreeInstance) x <;> simp [steinerTreeChordalBipartiteDec, h]
  · simpa using complete h.1 h.2

end MetaMathlibExt.Complexity.NPComplete.SteinerTreeChordalBipartite
