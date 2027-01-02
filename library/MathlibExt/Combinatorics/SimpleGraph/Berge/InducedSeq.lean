/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.BergeGraph
import MathlibExt.Combinatorics.SimpleGraph.BergeOddPath

/-! # Induced paths and cycles as sequences of vertices

The files on Berge graphs describe induced paths and cycles by sequences of vertices. An induced
path with `L` edges is given by the terms `0` to `L` of a sequence (`InducedSeq`); later terms do
not matter. A hole, that is an induced cycle with `n ≥ 4` vertices, is given by a sequence of period
`n` (`InducedHole`), so that a shift of the sequence changes the starting vertex. Applied to `Gᶜ`,
the same definitions give antipaths and antiholes. Sequences of the first kind correspond to
embeddings of path graphs, those of the second kind to embeddings of cycle graphs.

Many statements speak of the vertices of a path or a hole that are adjacent to all vertices of a set
`X`. Such a vertex is called complete to `X` (`CompleteTo`).

Two vertices that are joined by a walk are joined by an induced path, and such a path can be found
inside a connected set. Two suitable vertices can take the place of the ends of an induced path. One
further vertex, or a second induced path with the same ends, can close an induced path to a hole. In
a Berge graph every hole has even length, so this determines the parity of the length of the path.
The last lemma is the lemma of Roussel and Rubio for sequences (2.1 of the reference).

With this file begins the proof of the strong perfect graph theorem. A map of its first chapter is
at the top of `RookOutcome`.

## References

* [M. Chudnovsky, N. Robertson, P. Seymour and R. Thomas, *The strong perfect graph theorem*
  (Section 2)][chudnovsky2006strong]
-/

@[expose] public section

namespace SimpleGraph.Berge

namespace Internal
end Internal

open SimpleGraph.Berge.Internal

variable {V : Type*} {G : SimpleGraph V}

/-- The terms `w 0, …, w L` are distinct and form, in this order, an induced path with `L` edges. -/
def InducedSeq (G : SimpleGraph V) (w : ℕ → V) (L : ℕ) : Prop :=
  ∀ i j, i < j → j ≤ L → w i ≠ w j ∧ (G.Adj (w i) (w j) ↔ j = i + 1)

/-- A periodic traversal of an induced cycle on `n ≥ 4` distinct vertices. -/
structure InducedHole (G : SimpleGraph V) (c : ℕ → V) (n : ℕ) : Prop where
  /-- A hole has at least four vertices. -/
  four : 4 ≤ n
  /-- The sequence repeats after `n` steps. -/
  periodic : ∀ i, c (i + n) = c i
  /-- The first `n` terms are different. -/
  ne : ∀ i j, i < j → j < n → c i ≠ c j
  /-- Among the first `n` terms the edges join successive terms, and the last term to the first. -/
  adj : ∀ i j, i < j → j < n → (G.Adj (c i) (c j) ↔ j = i + 1 ∨ i = 0 ∧ j + 1 = n)

/-- Every member of the set `X` is adjacent to the vertex `v`. -/
def CompleteTo (G : SimpleGraph V) (X : Set V) (v : V) : Prop := ∀ x ∈ X, G.Adj x v

/- Different positions of an induced sequence hold different vertices. -/
theorem InducedSeq.inj {w : ℕ → V} {L i j : ℕ} (h : InducedSeq G w L) (iL : i ≤ L) (jL : j ≤ L)
    (e : w i = w j) : i = j := by
  rcases lt_trichotomy i j with l | l | l
  · exact ((h i j l jL).1 e).elim
  · exact l
  · exact ((h j i l iL).1 e.symm).elim

/- Adjacency in an induced sequence, in either order. -/
theorem InducedSeq.adj_iff {w : ℕ → V} {L i j : ℕ} (h : InducedSeq G w L) (iL : i ≤ L)
    (jL : j ≤ L) : G.Adj (w i) (w j) ↔ j = i + 1 ∨ i = j + 1 := by
  rcases lt_trichotomy i j with l | l | l
  · rw [(h i j l jL).2]
    omega
  · subst l
    exact iff_of_false (G.loopless.irrefl _) (by omega)
  · rw [G.adj_comm, (h j i l iL).2]
    omega

/- Successive terms are adjacent. -/
theorem InducedSeq.adj_succ {w : ℕ → V} {L i : ℕ} (h : InducedSeq G w L) (iL : i < L) :
    G.Adj (w i) (w (i + 1)) :=
  (h i (i + 1) (by omega) iL).2.mpr rfl

/-- An induced path given as a sequence is an embedding of a path graph with the same vertices in
the same order. -/
theorem InducedSeq.embedding {w : ℕ → V} {L : ℕ} (h : InducedSeq G w L) :
    ∃ g : pathGraph (L + 1) ↪g G, ∀ i, g i = w i.val := by
  refine ⟨⟨⟨fun i => w i.val, fun i j e => Fin.ext (h.inj (by omega) (by omega) e)⟩,
    fun {i j} => ?_⟩, fun _ => rfl⟩
  change G.Adj (w i.val) (w j.val) ↔ _
  rw [pathGraph_adj, h.adj_iff (by omega) (by omega)]
  omega

/-- An embedding of a path graph gives a sequence that lists the same induced path. -/
theorem exists_inducedSeq {L : ℕ} (p : pathGraph (L + 1) ↪g G) :
    ∃ w : ℕ → V, InducedSeq G w L ∧ ∀ i : Fin (L + 1), w i.val = p i := by
  let w (i : ℕ) : V := if h : i < L + 1 then p ⟨i, h⟩ else p 0
  have wv (i : ℕ) (h : i < L + 1) : w i = p ⟨i, h⟩ := dite_eq_left h
  refine ⟨w, fun i j ij jL => ?_, fun i => wv i.val i.isLt⟩
  rw [wv i (by omega), wv j (by omega)]
  refine ⟨fun e => ?_, ?_⟩
  · have := congrArg Fin.val (p.injective e)
    dsimp only at this
    omega
  · rw [p.map_adj_iff, pathGraph_adj]
    dsimp only
    omega

/- **Replacing the ends of an induced path.** Take an induced path with at least two edges and two
nonadjacent vertices `a` and `b` different from its inner vertices. Suppose that among the inner
vertices `a` is adjacent exactly to the first one and `b` exactly to the last one. Then `a`, the
inner vertices and `b` form an induced path, too. -/
theorem InducedSeq.replace_ends {w : ℕ → V} {L : ℕ} (h : InducedSeq G w L) (two : 2 ≤ L) {a b : V}
    (ab : Gᶜ.Adj a b) (ha : ∀ i, 0 < i → i < L → a ≠ w i ∧ (G.Adj a (w i) ↔ i = 1))
    (hb : ∀ i, 0 < i → i < L → b ≠ w i ∧ (G.Adj b (w i) ↔ i + 1 = L)) :
    ∃ s : ℕ → V, InducedSeq G s L ∧ s 0 = a ∧ s L = b ∧ ∀ i, 0 < i → i < L → s i = w i := by
  let s (i : ℕ) : V := if i = 0 then a else if i = L then b else w i
  have s0 : s 0 = a := by simp only [s, ite_true]
  have sL : s L = b := by simp only [s, show ¬L = 0 by omega, ite_false, ite_true]
  have sm (i : ℕ) (i0 : 0 < i) (iL : i < L) : s i = w i := by
    simp only [s, show ¬i = 0 by omega, show ¬i = L by omega, ite_false]
  refine ⟨s, fun i j ij jL => ?_, s0, sL, sm⟩
  by_cases i0 : i = 0 <;> by_cases jE : j = L
  · rw [i0, jE, s0, sL]
    exact ⟨ab.1, iff_of_false ab.2 (by omega)⟩
  · rw [i0, s0, sm j (by omega) (by omega)]
    have := ha j (by omega) (by omega)
    exact ⟨this.1, this.2.trans (by omega)⟩
  · rw [jE, sL, sm i (by omega) (by omega)]
    have := hb i (by omega) (by omega)
    exact ⟨this.1.symm, (G.adj_comm _ _).trans (this.2.trans (by omega))⟩
  · rw [sm i (by omega) (by omega), sm j (by omega) (by omega)]
    exact h i j ij jL

/- Reachable vertices are joined by an induced path, represented as a sequence. -/
theorem Internal.exists_inducedSeq_of_reachable {a b : V} (h : G.Reachable a b) :
    ∃ (w : ℕ → V) (L : ℕ), InducedSeq G w L ∧ w 0 = a ∧ w L = b := by
  obtain ⟨p, hp⟩ := h.exists_walk_length_eq_dist
  refine ⟨p.getVert, p.length, fun i j hij hj => ?_, p.getVert_zero, p.getVert_length⟩
  have key (q : G.Walk (p.getVert i) (p.getVert j)) : j - i ≤ q.length := by
    have := G.dist_le (((p.take i).append q).append (p.drop j))
    rw [← hp, Walk.length_append, Walk.length_append, Walk.take_length, Walk.drop_length] at this
    omega
  refine ⟨fun e => ?_, fun e => ?_, fun e => ?_⟩
  · have := key (Walk.nil.copy rfl e)
    simp only [Walk.length_copy, Walk.length_nil] at this
    omega
  · have := key (Walk.cons e Walk.nil)
    simp only [Walk.length_cons, Walk.length_nil] at this
    omega
  · subst e
    exact p.adj_getVert_succ (by omega)

/- Two distinct nonadjacent vertices, each with a neighbour in a connected set, have an induced
path with nonempty interior in that set. -/
theorem Internal.exists_inducedSeq_through {K : Set V} (conn : (G.induce K).Preconnected) {u v : V}
    (uv : u ≠ v) (nuv : ¬G.Adj u v) (uK : ∃ a ∈ K, G.Adj u a) (vK : ∃ a ∈ K, G.Adj v a) :
    ∃ (w : ℕ → V) (m : ℕ), InducedSeq G w m ∧ 2 ≤ m ∧ w 0 = u ∧ w m = v ∧
      ∀ i, 0 < i → i < m → w i ∈ K := by
  obtain ⟨a, ha, ua⟩ := uK
  obtain ⟨b, hb, vb⟩ := vK
  let S : Set V := insert u (insert v K)
  have sub : K ⊆ S := fun x hx => Or.inr (Or.inr hx)
  have e1 : (G.induce S).Adj ⟨u, Or.inl rfl⟩ ⟨a, sub ha⟩ := ua
  have e2 : (G.induce S).Adj ⟨b, sub hb⟩ ⟨v, Or.inr (Or.inl rfl)⟩ := vb.symm
  have mid := (conn ⟨a, ha⟩ ⟨b, hb⟩).map (induceHomOfLE (G := G) sub).toHom
  obtain ⟨w, m, line, w0, wm⟩ :=
    exists_inducedSeq_of_reachable ((e1.reachable.trans mid).trans e2.reachable)
  have v0 : (w 0).val = u := congrArg Subtype.val w0
  have vm : (w m).val = v := congrArg Subtype.val wm
  have path : InducedSeq G (fun i => (w i).val) m := fun i j ij jm =>
    ⟨fun e => (line i j ij jm).1 (Subtype.ext e), (line i j ij jm).2⟩
  refine ⟨_, m, path, ?_, v0, vm, fun i i0 im => ?_⟩
  · by_contra lt
    obtain rfl | rfl : m = 0 ∨ m = 1 := by omega
    · exact uv (v0.symm.trans vm)
    · have := (path 0 1 (by omega) le_rfl).2.mpr rfl
      dsimp only at this
      rw [v0, vm] at this
      exact nuv this
  · rcases (w i).property with e | e | e
    · exact ((path 0 i i0 im.le).1 (v0.trans e.symm)).elim
    · exact ((path i m im le_rfl).1 (e.trans vm.symm)).elim
    · exact e

/-- Every vertex `a` of a set `S` lies in a connected subset `K` of `S` that no edge joins to the
rest of `S`. -/
theorem _root_.SimpleGraph.exists_connected_part (G : SimpleGraph V) {S : Set V} {a : V}
    (ha : a ∈ S) :
    ∃ K ⊆ S, a ∈ K ∧ (G.induce K).Preconnected ∧ ∀ x ∈ K, ∀ y ∈ S, y ∉ K → ¬G.Adj x y := by
  let K : Set V := {v | ∃ hv : v ∈ S, (G.induce S).Reachable ⟨a, ha⟩ ⟨v, hv⟩}
  have lift : ∀ u v : S, (G.induce S).Walk u v → ∀ (hu : u.val ∈ K) (hv : v.val ∈ K),
      (G.induce K).Reachable ⟨u.val, hu⟩ ⟨v.val, hv⟩ := by
    intro u v p
    induction p with
    | nil => exact fun _ _ => .refl _
    | @cons u t v e _ ih =>
      intro hu hv
      have ht : t.val ∈ K := by
        obtain ⟨_, r⟩ := hu
        exact ⟨t.property, r.trans e.reachable⟩
      have step : (G.induce K).Adj ⟨u.val, hu⟩ ⟨t.val, ht⟩ := e
      exact step.reachable.trans (ih ht hv)
  refine ⟨K, fun v hv => hv.1, ⟨ha, .refl _⟩, fun x y => ?_, fun x hx y hy ny e => ?_⟩
  · obtain ⟨hx, rx⟩ := x.property
    obtain ⟨hy, ry⟩ := y.property
    obtain ⟨p⟩ := rx.symm.trans ry
    exact lift _ _ p x.property y.property
  · obtain ⟨sx, rx⟩ := hx
    have step : (G.induce S).Adj ⟨x, sx⟩ ⟨y, hy⟩ := e
    exact ny ⟨hy, rx.trans step.reachable⟩

/-- On a cycle with `k ≥ 2`, adjacency means succession in either direction, including
wraparound. -/
theorem _root_.SimpleGraph.cycleGraph_adj_iff_val {k : ℕ} (hk : 2 ≤ k) (u v : Fin k) :
    (cycleGraph k).Adj u v ↔
      (v.val = u.val + 1 ∨ u.val + 1 = k ∧ v.val = 0) ∨
        (u.val = v.val + 1 ∨ v.val + 1 = k ∧ u.val = 0) := by
  have lu := u.isLt
  have lv := v.isLt
  constructor
  · intro h
    have := cycleGraph_adj_val h
    omega
  · intro h
    rw [cycleGraph_adj', Fin.val_sub, Fin.val_sub]
    rcases h with (h | h) | (h | h)
    · right
      rw [show k - u.val + v.val = 1 + k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · right
      rw [show k - u.val + v.val = 1 by omega, Nat.mod_eq_of_lt (by omega)]
    · left
      rw [show k - v.val + u.val = 1 + k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · left
      rw [show k - v.val + u.val = 1 by omega, Nat.mod_eq_of_lt (by omega)]

/-- A hole given as a sequence is an embedding of a cycle graph with the same vertices in the same
order. -/
theorem InducedHole.embedding {c : ℕ → V} {n : ℕ} (h : InducedHole G c n) :
    ∃ f : cycleGraph n ↪g G, ∀ i, f i = c i.val := by
  refine ⟨⟨⟨fun i => c i.val, fun i j e => ?_⟩, fun {i j} => ?_⟩, fun _ => rfl⟩
  · rcases lt_trichotomy i.val j.val with l | l | l
    · exact (h.ne _ _ l j.isLt e).elim
    · exact Fin.ext l
    · exact (h.ne _ _ l i.isLt e.symm).elim
  · change G.Adj (c i.val) (c j.val) ↔ _
    have four := h.four
    rw [cycleGraph_adj_iff_val (by omega)]
    rcases lt_trichotomy i.val j.val with l | l | l
    · rw [h.adj _ _ l j.isLt]
      omega
    · rw [l]
      exact iff_of_false (G.loopless.irrefl _) (by omega)
    · rw [G.adj_comm, h.adj _ _ l i.isLt]
      omega

/-- An embedding of a cycle graph with at least four vertices gives a periodic sequence that lists
the same hole. -/
theorem exists_inducedHole {n : ℕ} (four : 4 ≤ n) (f : cycleGraph n ↪g G) :
    ∃ c : ℕ → V, InducedHole G c n ∧ ∀ i : Fin n, c i.val = f i := by
  have pos : 0 < n := by omega
  let c (i : ℕ) : V := f ⟨i % n, Nat.mod_lt _ pos⟩
  have low (i : ℕ) (hi : i < n) : c i = f ⟨i, hi⟩ :=
    congrArg f (Fin.ext (Nat.mod_eq_of_lt hi))
  refine ⟨c, ⟨four, fun i => congrArg f (Fin.ext (Nat.add_mod_right _ _)), fun i j ij jn e => ?_,
    fun i j ij jn => ?_⟩, fun i => low i.val i.isLt⟩
  · rw [low i (by omega), low j jn] at e
    have := congrArg Fin.val (f.injective e)
    dsimp only at this
    omega
  · rw [low i (by omega), low j jn, f.map_adj_iff, cycleGraph_adj_iff_val (by omega)]
    dsimp only
    omega

/- A new vertex adjacent precisely to the ends of an induced path with at least two edges closes
the path to a hole. -/
theorem InducedSeq.close {w : ℕ → V} {L : ℕ} (h : InducedSeq G w L) (two : 2 ≤ L) {z : V}
    (off : ∀ i ≤ L, w i ≠ z) (see : ∀ i ≤ L, (G.Adj (w i) z ↔ i = 0 ∨ i = L)) :
    ∃ c : ℕ → V, InducedHole G c (L + 2) ∧ (∀ i ≤ L, c i = w i) ∧ c (L + 1) = z := by
  let c (i : ℕ) : V := if i % (L + 2) ≤ L then w (i % (L + 2)) else z
  have low (i : ℕ) (hi : i ≤ L) : c i = w i := by
    simp only [c, Nat.mod_eq_of_lt (show i < L + 2 by omega), hi, ite_true]
  have top : c (L + 1) = z := by
    simp only [c, Nat.mod_eq_of_lt (show L + 1 < L + 2 by omega), show ¬L + 1 ≤ L by omega,
      ite_false]
  refine ⟨c, ⟨by omega, fun i => ?_, fun i j ij jn => ?_, fun i j ij jn => ?_⟩, low, top⟩
  · simp only [c, Nat.add_mod_right]
  · by_cases jL : j ≤ L
    · rw [low i (by omega), low j jL]
      exact (h i j ij jL).1
    · obtain rfl : j = L + 1 := by omega
      rw [low i (by omega), top]
      exact off i (by omega)
  · by_cases jL : j ≤ L
    · rw [low i (by omega), low j jL, (h i j ij jL).2]
      omega
    · obtain rfl : j = L + 1 := by omega
      rw [low i (by omega), top, see i (by omega)]
      omega

/- Two induced paths, each with at least two edges, with the same ends and disjoint anticomplete
interiors form a hole: follow `p` and return along `q`. -/
theorem InducedSeq.close_seq {p q : ℕ → V} {k m : ℕ} (hp : InducedSeq G p k)
    (hq : InducedSeq G q m) (k2 : 2 ≤ k) (m2 : 2 ≤ m) (e0 : q 0 = p 0) (e1 : q m = p k)
    (apart : ∀ i j, 0 < i → i < k → 0 < j → j < m → p i ≠ q j ∧ ¬G.Adj (p i) (q j)) :
    ∃ c : ℕ → V, InducedHole G c (k + m) ∧ (∀ i ≤ k, c i = p i) ∧
      ∀ j ≤ m, c (k + j) = q (m - j) := by
  let c (i : ℕ) : V := if i % (k + m) ≤ k then p (i % (k + m)) else q (k + m - i % (k + m))
  have low (i : ℕ) (hi : i ≤ k) : c i = p i := by
    simp only [c, Nat.mod_eq_of_lt (show i < k + m by omega), hi, ite_true]
  have high (i : ℕ) (ki : k ≤ i) (hi : i < k + m) : c i = q (k + m - i) := by
    by_cases ik : i = k
    · rw [ik, low k le_rfl, show k + m - k = m by omega, e1]
    · simp only [c, Nat.mod_eq_of_lt hi, show ¬i ≤ k by omega, ite_false]
  have per (i : ℕ) : c (i + (k + m)) = c i := by simp only [c, Nat.add_mod_right]
  refine ⟨c, ⟨by omega, per, fun i j ij jn => ?_, fun i j ij jn => ?_⟩, low, fun j jm => ?_⟩
  · by_cases jk : j ≤ k
    · rw [low i (by omega), low j jk]
      exact (hp i j ij jk).1
    rw [high j (by omega) jn]
    by_cases ik : k ≤ i
    · rw [high i ik (by omega)]
      exact (hq (k + m - j) (k + m - i) (by omega) (by omega)).1.symm
    rw [low i (by omega)]
    by_cases i0 : i = 0
    · rw [i0, ← e0]
      exact (hq 0 (k + m - j) (by omega) (by omega)).1
    · exact (apart i (k + m - j) (by omega) (by omega) (by omega) (by omega)).1
  · by_cases jk : j ≤ k
    · rw [low i (by omega), low j jk, (hp i j ij jk).2]
      omega
    rw [high j (by omega) jn]
    by_cases ik : k ≤ i
    · rw [high i ik (by omega), G.adj_comm, (hq (k + m - j) (k + m - i) (by omega) (by omega)).2]
      omega
    rw [low i (by omega)]
    by_cases i0 : i = 0
    · rw [i0, ← e0, (hq 0 (k + m - j) (by omega) (by omega)).2]
      omega
    · exact iff_of_false (apart i (k + m - j) (by omega) (by omega) (by omega) (by omega)).2
        (by omega)
  · by_cases h : j = m
    · rw [h, Nat.sub_self, e0, ← low 0 (by omega), ← per 0, Nat.zero_add]
    · rw [high (k + j) (by omega) (by omega), show k + m - (k + j) = m - j by omega]

/-- Holes of a Berge graph have even length. -/
theorem _root_.SimpleGraph.IsBerge.even_hole (hG : IsBerge G) {c : ℕ → V} {n : ℕ}
    (h : InducedHole G c n) :
    Even n := by
  by_contra odd
  rw [Nat.not_even_iff_odd] at odd
  obtain ⟨f, -⟩ := h.embedding
  have four := h.four
  obtain ⟨k, hk⟩ := id odd
  exact (hG n (by omega) odd).1.false f

/- In a Berge graph an induced path with at least two edges has even length if some vertex off the
path is adjacent exactly to its ends. -/
theorem _root_.SimpleGraph.IsBerge.even_of_close (hG : IsBerge G) {w : ℕ → V} {L : ℕ}
    (h : InducedSeq G w L)
    (two : 2 ≤ L) {z : V} (off : ∀ i ≤ L, w i ≠ z)
    (see : ∀ i ≤ L, (G.Adj (w i) z ↔ i = 0 ∨ i = L)) : Even L := by
  obtain ⟨c, hole, -⟩ := h.close two off see
  obtain ⟨k, hk⟩ := hG.even_hole hole
  exact ⟨k - 1, by omega⟩

/- In a Berge graph, take two induced paths with the same ends and with at least two edges each,
whose inner vertices are different and not joined by an edge. Then their total length is even. -/
theorem _root_.SimpleGraph.IsBerge.even_add (hG : IsBerge G) {p q : ℕ → V} {k m : ℕ}
    (hp : InducedSeq G p k)
    (hq : InducedSeq G q m) (k2 : 2 ≤ k) (m2 : 2 ≤ m) (e0 : q 0 = p 0) (e1 : q m = p k)
    (apart : ∀ i j, 0 < i → i < k → 0 < j → j < m → p i ≠ q j ∧ ¬G.Adj (p i) (q j)) :
    Even (k + m) := by
  obtain ⟨c, hole, -⟩ := hp.close_seq hq k2 m2 e0 e1 apart
  exact hG.even_hole hole

/-- **The lemma of Roussel and Rubio for sequences.** In a Berge graph let `X` be a finite set of
vertices that is connected in the complement. Take an induced path outside `X` with an odd number
`L` of edges whose two ends are adjacent to all of `X`. Then at least one of three things holds. Two
successive vertices of the path are adjacent to all of `X`. Or `L = 3`, and in the complement the
two inner vertices of the path are joined by an induced path with an odd number of edges whose inner
vertices all lie in `X`. Or `L ≥ 5`, and `X` contains two vertices `a` and `b`, not adjacent in `G`,
such that on the path `a` is adjacent exactly to the first two vertices and the last one, and `b`
exactly to the first one and the last two. This is `IsBerge.odd_path_attachment` for a path that is
given as a sequence.

Source: [M. Chudnovsky, N. Robertson, P. Seymour and R. Thomas, *The strong perfect graph theorem*
(2.1, p. 5)][chudnovsky2006strong]. -/
theorem _root_.SimpleGraph.IsBerge.odd_seq_attachment (hG : IsBerge G) {X : Set V} (fin : X.Finite)
    (conn : ((Gᶜ).induce X).Preconnected) {w : ℕ → V} {L : ℕ} (h : InducedSeq G w L) (odd : Odd L)
    (off : ∀ i ≤ L, w i ∉ X) (first : CompleteTo G X (w 0)) (last : CompleteTo G X (w L)) :
    (∃ i < L, CompleteTo G X (w i) ∧ CompleteTo G X (w (i + 1))) ∨
    (L = 3 ∧ ∃ (q : ℕ → V) (m : ℕ), InducedSeq Gᶜ q m ∧ Odd m ∧ q 0 = w 1 ∧ q m = w 2 ∧
      ∀ k, 0 < k → k < m → q k ∈ X) ∨
    (5 ≤ L ∧ ∃ a ∈ X, ∃ b ∈ X, Gᶜ.Adj a b ∧
      (∀ i ≤ L, (G.Adj a (w i) ↔ i = 0 ∨ i = 1 ∨ i = L)) ∧
      ∀ i ≤ L, (G.Adj b (w i) ↔ i = 0 ∨ i + 1 = L ∨ i = L)) := by
  obtain ⟨p, hp⟩ := h.embedding
  rcases hG.odd_path_attachment fin conn p odd (fun i => by rw [hp]; exact off _ (by omega))
    (fun x hx => by rw [hp]; exact first x hx) (fun x hx => by rw [hp]; exact last x hx) with
    ⟨i, j, ij, e⟩ | ⟨rfl, m, q, om, ⟨i, j, i1, j2, q0, qm⟩, mid⟩ | ⟨five, a, ha, b, hb, ab, sa, sb⟩
  · have := j.isLt
    refine .inl ⟨i.val, by omega, fun x hx => ?_, fun x hx => ?_⟩
    · have := (e x hx).1
      rwa [hp] at this
    · have := (e x hx).2
      rwa [hp, ij] at this
  · obtain ⟨v, hv, vq⟩ := exists_inducedSeq q
    refine .inr (.inl ⟨rfl, v, m, hv, om, ?_, ?_, fun k k0 km => ?_⟩)
    · rw [← i1, ← hp, ← q0]
      exact vq 0
    · rw [← j2, ← hp, ← qm]
      exact vq (Fin.last m)
    · have := mid ⟨k, by omega⟩ k0 km
      rwa [← vq] at this
  · refine .inr (.inr ⟨five, a, ha, b, hb, ab, fun i hi => ?_, fun i hi => ?_⟩)
    · have := sa ⟨i, by omega⟩
      rwa [hp] at this
    · have := sb ⟨i, by omega⟩
      rwa [hp] at this

end SimpleGraph.Berge
