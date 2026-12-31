/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Stream.Defs
public import MathlibExt.Combinatorics.SimpleGraph.Berge.InducedSeq
import MathlibExt.Combinatorics.SimpleGraph.Berge.BalancedPair
import MathlibExt.Combinatorics.SimpleGraph.EdgeBoundary

/-! # Cutting and joining induced paths, and edges complete to a set

This file continues the study of induced paths and holes that are given as sequences of vertices.
Paths can be cut, reversed and joined, one further vertex can be put at either end, and a path in a
connected set can be stopped at its first vertex with a given property. On a hole only the position
modulo the length matters. The starting vertex and the direction can be changed. Two nonadjacent
vertices of a hole split it into two induced paths, and two induced paths with the same ends and at
least two edges each form a hole if they have no inner vertex in common and no edge joins their
inner vertices.

The second part is about a finite set `X` of vertices of a Berge graph that is connected in the
complement, and about a path or a hole outside `X`. An edge is complete to `X` if both its ends are
adjacent to all of `X`. Suppose that a path has an odd number of edges, that both its ends are
complete to `X`, and that no edge is. Then every vertex complete to `X` has a neighbour strictly
inside the path (2.2 of the reference). If a hole contains at least three vertices complete to `X`,
then on every arc between two such vertices the number of complete edges has the parity of the
length of the arc, and on the whole hole this number is even (2.3 for holes). Both follow from the
lemma of Roussel and Rubio.

## References

* [M. Chudnovsky, N. Robertson, P. Seymour and R. Thomas, *The strong perfect graph theorem*
  (2.2 and 2.3)][chudnovsky2006strong]
-/

@[expose] public section

namespace SimpleGraph.Berge

open SimpleGraph.Berge.Internal

variable {V : Type*} {G : SimpleGraph V}

/- Terms agreeing with an induced sequence up to its length form one as well. -/
theorem InducedSeq.congr {v w : ℕ → V} {L : ℕ} (h : InducedSeq G w L) (e : ∀ i ≤ L, v i = w i) :
    InducedSeq G v L := by
  intro i j ij jL
  rw [e i (by omega), e j jL]
  exact h i j ij jL

/- The part of an induced sequence between two positions. -/
theorem InducedSeq.segment {w : ℕ → V} {L s t : ℕ} (h : InducedSeq G w L) (st : s ≤ t)
    (tL : t ≤ L) : InducedSeq G (fun i => w (s + i)) (t - s) := by
  intro i j ij jt
  have := h (s + i) (s + j) (by omega) (by omega)
  exact ⟨this.1, this.2.trans ⟨fun e => by omega, fun e => by omega⟩⟩

/- An initial part of an induced sequence. -/
theorem InducedSeq.take {w : ℕ → V} {L t : ℕ} (h : InducedSeq G w L) (tL : t ≤ L) :
    InducedSeq G w t :=
  fun i j ij jt => h i j ij (by omega)

/- A final part of an induced sequence. -/
theorem InducedSeq.drop {w : ℕ → V} {L s : ℕ} (h : InducedSeq G w L) (sL : s ≤ L) :
    InducedSeq G (fun i => w (s + i)) (L - s) :=
  h.segment sL le_rfl

/- An induced sequence read backwards. -/
theorem InducedSeq.reverse {w : ℕ → V} {L : ℕ} (h : InducedSeq G w L) :
    InducedSeq G (fun i => w (L - i)) L := by
  intro i j ij jL
  have := h (L - j) (L - i) (by omega) (by omega)
  refine ⟨this.1.symm, ?_⟩
  rw [G.adj_comm, this.2]
  omega

/- A single vertex is an induced sequence without edges. -/
theorem Internal.inducedSeq_zero (G : SimpleGraph V) (z : V) : InducedSeq G (fun _ => z) 0 :=
  fun i j ij j0 => absurd ij (by omega)

/- The terms of `w` up to `L`, followed by those of `v`. -/
def Internal.joinSeq (w : ℕ → V) (L : ℕ) (v : ℕ → V) (i : ℕ) : V := if i ≤ L then w i else v
    (i - (L + 1))

/- A joined sequence starts with the terms of the first one. -/
theorem Internal.joinSeq_left {w v : ℕ → V} {L i : ℕ} (h : i ≤ L) : joinSeq w L v i = w i := by
  simp only [joinSeq, h, ite_true]

/- After position `L`, a joined sequence lists the terms of the second one. -/
theorem Internal.joinSeq_right {w v : ℕ → V} {L i : ℕ} (h : L < i) :
    joinSeq w L v i = v (i - (L + 1)) := by
  simp only [joinSeq, show ¬i ≤ L by omega, ite_false]

/- In a concatenation, the term of index `i` of the second sequence occurs at `L + 1 + i`. -/
theorem Internal.joinSeq_add {w v : ℕ → V} {L i : ℕ} : joinSeq w L v (L + 1 + i) = v i := by
  rw [joinSeq_right (by omega), show L + 1 + i - (L + 1) = i by omega]

/- Two induced sequences can be joined if they have no common vertex and the only edge between them
joins the last vertex of the first one to the first vertex of the second one. -/
theorem InducedSeq.join {w v : ℕ → V} {L M : ℕ} (hw : InducedSeq G w L) (hv : InducedSeq G v M)
    (apart : ∀ i ≤ L, ∀ j ≤ M, w i ≠ v j ∧ (G.Adj (w i) (v j) ↔ i = L ∧ j = 0)) :
    InducedSeq G (joinSeq w L v) (L + M + 1) := by
  intro i j ij jt
  by_cases jl : j ≤ L
  · rw [joinSeq_left jl, joinSeq_left (by omega)]
    exact hw i j ij jl
  rw [joinSeq_right (show L < j by omega)]
  by_cases il : i ≤ L
  · rw [joinSeq_left il]
    have := apart i il (j - (L + 1)) (by omega)
    exact ⟨this.1, this.2.trans (by omega)⟩
  · rw [joinSeq_right (show L < i by omega)]
    have := hv (i - (L + 1)) (j - (L + 1)) (by omega) (by omega)
    exact ⟨this.1, this.2.trans (by omega)⟩

/- Extend an induced path by a new vertex whose only neighbour on it is its last vertex. -/
theorem InducedSeq.snoc {w : ℕ → V} {L : ℕ} (h : InducedSeq G w L) {z : V}
    (off : ∀ i ≤ L, w i ≠ z) (see : ∀ i ≤ L, (G.Adj (w i) z ↔ i = L)) :
    InducedSeq G (joinSeq w L fun _ => z) (L + 1) :=
  h.join (inducedSeq_zero G z) fun i hi j hj =>
    ⟨off i hi, (see i hi).trans ⟨fun e => ⟨e, by omega⟩, fun e => e.1⟩⟩

/- Prepend a new vertex whose only neighbour on the induced path is its first vertex. -/
theorem InducedSeq.cons {w : ℕ → V} {L : ℕ} (h : InducedSeq G w L) {z : V}
    (off : ∀ i ≤ L, w i ≠ z) (see : ∀ i ≤ L, (G.Adj (w i) z ↔ i = 0)) :
    InducedSeq G (joinSeq (fun _ => z) 0 w) (L + 1) := by
  have := (inducedSeq_zero G z).join h fun i hi j hj =>
    ⟨(off j hj).symm, by rw [G.adj_comm, see j hj]; omega⟩
  rwa [Nat.zero_add] at this

/- The sequence that starts with `v` and goes on with `w`: `Stream'.cons` for functions on `ℕ`. -/
abbrev Internal.seqCons (v : V) (w : ℕ → V) : ℕ → V := Stream'.cons v w

/- One more vertex in front of an induced path, adjacent exactly to its first one. -/
theorem InducedSeq.precede {w : ℕ → V} {L : ℕ} (h : InducedSeq G w L) {v : V}
    (see : ∀ i ≤ L, v ≠ w i ∧ (G.Adj v (w i) ↔ i = 0)) : InducedSeq G (seqCons v w) (L + 1) := by
  rintro (_ | i) (_ | j) ij jL
  · omega
  · have := see j (by omega)
    exact ⟨this.1, this.2.trans (by omega)⟩
  · omega
  · have := h i j (by omega) (by omega)
    exact ⟨this.1, this.2.trans (by omega)⟩

/- Three vertices forming an induced path. -/
theorem inducedSeq_two {a b c : V} (ab : G.Adj a b) (bc : G.Adj b c) (ac : a ≠ c)
    (nac : ¬G.Adj a c) : InducedSeq G (seqCons a (seqCons b fun _ => c)) 2 := by
  have h₁ : InducedSeq G (seqCons b fun _ => c) 1 :=
    (inducedSeq_zero G c).precede fun i hi => ⟨bc.ne, iff_of_true bc (by omega)⟩
  refine h₁.precede ?_
  rintro (_ | i) hi
  · exact ⟨ab.ne, iff_of_true ab rfl⟩
  · exact ⟨ac, iff_of_false nac (by omega)⟩

/- Four vertices forming an induced path. -/
theorem inducedSeq_three {a b c d : V} (ab : G.Adj a b) (bc : G.Adj b c) (cd : G.Adj c d)
    (ac : a ≠ c) (ad : a ≠ d) (bd : b ≠ d) (nac : ¬G.Adj a c) (nad : ¬G.Adj a d)
    (nbd : ¬G.Adj b d) : InducedSeq G (seqCons a (seqCons b (seqCons c fun _ => d))) 3 := by
  refine (inducedSeq_two bc cd bd nbd).precede ?_
  rintro (_ | _ | i) hi
  · exact ⟨ab.ne, iff_of_true ab rfl⟩
  · exact ⟨ac, iff_of_false nac (by omega)⟩
  · exact ⟨ad, iff_of_false nad (by omega)⟩

/- An induced path with three edges, as a sequence. -/
theorem Internal.exists_inducedSeq_three {x u v y : V} (xu : G.Adj x u) (uv : G.Adj u v)
    (vy : G.Adj v y)
    (xv : ¬G.Adj x v) (uy : ¬G.Adj u y) (xy : ¬G.Adj x y) :
    ∃ q : ℕ → V, InducedSeq G q 3 ∧ q 0 = x ∧ q 1 = u ∧ q 2 = v ∧ q 3 = y :=
  ⟨_, inducedSeq_three xu uv vy (fun e => xy (e ▸ vy)) (fun e => uy (e ▸ xu.symm))
    (fun e => xy (e ▸ xu)) xv xy uy, rfl, rfl, rfl, rfl⟩

/- Two terms of an induced path at distance at least two are adjacent in the complement. -/
theorem InducedSeq.compl_adj {w : ℕ → V} {L : ℕ} (h : InducedSeq G w L) {i j : ℕ} (hi : i ≤ L)
    (hj : j ≤ L) (far : i + 2 ≤ j ∨ j + 2 ≤ i) : Gᶜ.Adj (w i) (w j) :=
  ⟨fun e => by have := h.inj hi hj e; omega, fun e => by have := (h.adj_iff hi hj).mp e; omega⟩

/- One more vertex in front of an induced sequence, with the terms of the longer one. -/
theorem InducedSeq.exists_cons {w : ℕ → V} {L : ℕ} (h : InducedSeq G w L) {z : V}
    (off : ∀ i ≤ L, w i ≠ z) (see : ∀ i ≤ L, (G.Adj (w i) z ↔ i = 0)) :
    ∃ p : ℕ → V, InducedSeq G p (L + 1) ∧ p 0 = z ∧ ∀ i, p (i + 1) = w i :=
  ⟨seqCons z w, h.precede fun i hi => ⟨(off i hi).symm, (G.adj_comm _ _).trans (see i hi)⟩, rfl,
    fun _ => rfl⟩

/- One more vertex behind an induced sequence, with the terms of the longer one. -/
theorem InducedSeq.exists_snoc {w : ℕ → V} {L : ℕ} (h : InducedSeq G w L) {z : V}
    (off : ∀ i ≤ L, w i ≠ z) (see : ∀ i ≤ L, (G.Adj (w i) z ↔ i = L)) :
    ∃ p : ℕ → V, InducedSeq G p (L + 1) ∧ (∀ i ≤ L, p i = w i) ∧ p (L + 1) = z :=
  ⟨_, h.snoc off see, fun _ hi => joinSeq_left hi, joinSeq_right (by omega)⟩

/- One more vertex on either side of an induced sequence, with the terms of the longer one. -/
theorem InducedSeq.exists_caps {w : ℕ → V} {L : ℕ} (h : InducedSeq G w L) {x z : V} (xz : x ≠ z)
    (nxz : ¬G.Adj x z) (offx : ∀ i ≤ L, w i ≠ x) (seex : ∀ i ≤ L, (G.Adj (w i) x ↔ i = 0))
    (offz : ∀ i ≤ L, w i ≠ z) (seez : ∀ i ≤ L, (G.Adj (w i) z ↔ i = L)) :
    ∃ p : ℕ → V, InducedSeq G p (L + 2) ∧ p 0 = x ∧ (∀ i ≤ L, p (i + 1) = w i) ∧
      p (L + 2) = z := by
  obtain ⟨p, hp, pw, pz⟩ := h.exists_snoc offz seez
  obtain ⟨u, hu, u0, us⟩ := hp.exists_cons (z := x) (fun i hi => by
    by_cases iL : i ≤ L
    · rw [pw i iL]; exact offx i iL
    · obtain rfl : i = L + 1 := by omega
      rw [pz]; exact xz.symm) (fun i hi => by
    by_cases iL : i ≤ L
    · rw [pw i iL]; exact seex i iL
    · obtain rfl : i = L + 1 := by omega
      rw [pz]; exact iff_of_false (fun e => nxz e.symm) (by omega))
  exact ⟨u, hu, u0, fun i hi => (us i).trans (pw i hi), (us (L + 1)).trans pz⟩

/- **Replacing the first vertex of an induced path.** A vertex `z` can take its place if `z` is
different from all other vertices of the path and adjacent only to the second one. -/
theorem InducedSeq.replace_first {w : ℕ → V} {L : ℕ} (h : InducedSeq G w L) {z : V}
    (hz : ∀ i, 0 < i → i ≤ L → z ≠ w i ∧ (G.Adj z (w i) ↔ i = 1)) :
    ∃ s : ℕ → V, InducedSeq G s L ∧ s 0 = z ∧ ∀ i, 0 < i → s i = w i := by
  let s (i : ℕ) : V := if i = 0 then z else w i
  have s0 : s 0 = z := by simp only [s, ite_true]
  have sw (i : ℕ) (i0 : 0 < i) : s i = w i := by
    simp only [s, show ¬i = 0 by omega, ite_false]
  refine ⟨s, fun i j ij jL => ?_, s0, sw⟩
  rw [sw j (by omega)]
  by_cases i0 : i = 0
  · rw [i0, s0]
    have := hz j (by omega) jL
    exact ⟨this.1, this.2.trans (by omega)⟩
  · rw [sw i (by omega)]
    exact h i j ij jL

/- The vertices of an induced sequence are connected. -/
theorem InducedSeq.preconnected {w : ℕ → V} {L : ℕ} (h : InducedSeq G w L) :
    (G.induce {v | ∃ i ≤ L, w i = v}).Preconnected := by
  have start (i : ℕ) (hi : i ≤ L) : (G.induce {v | ∃ i ≤ L, w i = v}).Reachable
      ⟨w 0, 0, Nat.zero_le _, rfl⟩ ⟨w i, i, hi, rfl⟩ := by
    induction i with
    | zero => exact .refl _
    | succ i ih =>
      have e : (G.induce {v | ∃ i ≤ L, w i = v}).Adj ⟨w i, i, by omega, rfl⟩
        ⟨w (i + 1), i + 1, hi, rfl⟩ := h.adj_succ (by omega)
      exact (ih (by omega)).trans e.reachable
  rintro ⟨_, i, hi, rfl⟩ ⟨_, j, hj, rfl⟩
  exact (start i hi).symm.trans (start j hj)

/- The vertices of a sequence between two positions. -/
def Internal.segSet (w : ℕ → V) (s e : ℕ) : Set V := {x | ∃ i, s ≤ i ∧ i ≤ e ∧ w i = x}

/- A segment of an induced path is connected. -/
theorem InducedSeq.segment_preconnected {w : ℕ → V} {L s e : ℕ} (h : InducedSeq G w L)
    (se : s ≤ e) (eL : e ≤ L) : (G.induce (segSet w s e)).Preconnected := by
  have eq : segSet w s e = {v | ∃ i ≤ e - s, w (s + i) = v} := by
    ext x
    constructor
    · rintro ⟨i, si, ie, rfl⟩
      exact ⟨i - s, by omega, by rw [Nat.add_sub_cancel' si]⟩
    · rintro ⟨i, ie, rfl⟩
      exact ⟨s + i, by omega, by omega, rfl⟩
  rw [eq]
  exact (h.segment se eL).preconnected

/- A single vertex is connected. -/
theorem Internal.preconnected_singleton (v : V) : (G.induce {v}).Preconnected :=
  Preconnected.of_subsingleton

/- Two connected sets with an edge between them have a connected union. -/
theorem Internal.preconnected_union {S K : Set V} (hS : (G.induce S).Preconnected)
    (hK : (G.induce K).Preconnected) {a b : V} (ha : a ∈ S) (hb : b ∈ K) (e : G.Adj a b) :
    (G.induce (S ∪ K)).Preconnected :=
  (connected_induce_union hS hK ha hb e).preconnected

/- A connected set stays connected with a further vertex that is adjacent to it. -/
theorem preconnected_insert {K : Set V} (hK : (G.induce K).Preconnected) {a v : V}
    (ha : a ∈ K) (e : G.Adj v a) : (G.induce (insert v K)).Preconnected := by
  rw [Set.insert_eq]
  exact preconnected_union (preconnected_singleton v) hK rfl ha e

/- A property of indices that holds somewhere has a least index. -/
theorem Internal.exists_least_index {P : ℕ → Prop} (h : ∃ i, P i) : ∃ i, P i ∧ ∀ k < i, ¬P k := by
  classical
  exact ⟨Nat.find h, Nat.find_spec h, fun k hk => Nat.find_min h hk⟩

/- A property that holds for some index up to a bound has a greatest one there. -/
theorem Internal.exists_greatest_index {P : ℕ → Prop} {b : ℕ} (h : ∃ i ≤ b, P i) :
    ∃ i ≤ b, P i ∧ ∀ k, i < k → k ≤ b → ¬P k := by
  classical
  obtain ⟨i, ib, hi⟩ := h
  exact ⟨Nat.findGreatest P b, Nat.findGreatest_le b, Nat.findGreatest_spec ib hi,
    fun k h₁ h₂ => Nat.findGreatest_is_greatest h₁ h₂⟩

/- If a property holds for an index `s ≤ L`, then there are a least and a greatest index up to `L`
for which it holds. -/
theorem Internal.exists_span {P : ℕ → Prop} {L s : ℕ} (sL : s ≤ L) (hs : P s) :
    ∃ p q, p ≤ s ∧ s ≤ q ∧ q ≤ L ∧ P p ∧ P q ∧ ∀ r ≤ L, P r → p ≤ r ∧ r ≤ q := by
  obtain ⟨p, hp, low⟩ := exists_least_index ⟨s, hs⟩
  obtain ⟨q, qL, hq, high⟩ := exists_greatest_index ⟨s, sL, hs⟩
  have span (r : ℕ) (rL : r ≤ L) (hr : P r) : p ≤ r ∧ r ≤ q :=
    ⟨not_lt.mp fun lt => low r lt hr, not_lt.mp fun lt => high r lt rL hr⟩
  exact ⟨p, q, (span s sL hs).1, (span s sL hs).2, qL, hp, hq, span⟩

/- Two vertices of a connected set are joined by an induced path inside the set. -/
theorem Internal.exists_inducedSeq_within {K : Set V} (conn : (G.induce K).Preconnected) {a b : V}
    (ha : a ∈ K) (hb : b ∈ K) : ∃ (w : ℕ → V) (L : ℕ), InducedSeq G w L ∧ w 0 = a ∧ w L = b ∧
      ∀ i, w i ∈ K := by
  obtain ⟨w, L, line, w0, wL⟩ := exists_inducedSeq_of_reachable (conn ⟨a, ha⟩ ⟨b, hb⟩)
  exact ⟨fun i => (w i).val, L, fun i j ij jL =>
    ⟨fun e => (line i j ij jL).1 (Subtype.ext e), (line i j ij jL).2⟩, congrArg Subtype.val w0,
    congrArg Subtype.val wL, fun i => (w i).property⟩

/- In a connected set, a vertex can reach a vertex with a specified property by an induced path
inside the set on which only the final vertex has the property, provided some member has it. -/
theorem Internal.exists_inducedSeq_first {K : Set V} (conn : (G.induce K).Preconnected) {a : V}
    (ha : a ∈ K) {P : V → Prop} (some : ∃ b ∈ K, P b) : ∃ (w : ℕ → V) (L : ℕ), InducedSeq G w L ∧
      w 0 = a ∧ P (w L) ∧ (∀ i < L, ¬P (w i)) ∧ ∀ i, w i ∈ K := by
  classical
  obtain ⟨b, hb, pb⟩ := some
  obtain ⟨w, L, line, w0, wL, inK⟩ := exists_inducedSeq_within conn ha hb
  have ex : ∃ i, P (w i) := ⟨L, by rw [wL]; exact pb⟩
  refine ⟨w, Nat.find ex, line.take (Nat.find_min' ex (by rw [wL]; exact pb)), w0,
    Nat.find_spec ex, fun i hi => Nat.find_min ex hi, inK⟩

/- Inside `D`, a set `K` with no outgoing edges contains every connected subset of `D` it meets. -/
theorem Internal.subset_of_preconnected_of_closed {D K W : Set V}
    (closed : ∀ x ∈ K, ∀ y ∈ D, y ∉ K → ¬G.Adj x y)
    (sub : W ⊆ D) (conn : (G.induce W).Preconnected) {z : V} (zW : z ∈ W) (zK : z ∈ K) :
    W ⊆ K := by
  intro y hy
  by_contra no
  obtain ⟨a, ha, b, hb, edge⟩ := conn.exists_adj_of_mem_of_notMem (s := {x : W | x.val ∈ K})
    (u := ⟨z, zW⟩) (v := ⟨y, hy⟩) zK no
  exact closed a.val ha b.val (sub b.property) hb edge

/-- Adding the same number to two numbers does not change whether they are congruent modulo `n`. -/
private theorem add_mod_iff (s a b n : ℕ) : (s + a) % n = (s + b) % n ↔ a % n = b % n :=
  ⟨Nat.ModEq.add_left_cancel' s, Nat.ModEq.add_left s⟩

/-- From one index to the next, the remainder modulo `n` goes up by one, or from `n - 1` back to
zero. -/
private theorem succ_mod (i : ℕ) {n : ℕ} (pos : 0 < n) :
    i % n + 1 = n ∧ (i + 1) % n = 0 ∨ i % n + 1 < n ∧ (i + 1) % n = i % n + 1 := by
  have lt := Nat.mod_lt i pos
  have e : (i + 1) % n = (i % n + 1) % n := (Nat.mod_add_mod _ _ _).symm
  by_cases h : i % n + 1 = n
  · exact Or.inl ⟨h, by rw [e, h, Nat.mod_self]⟩
  · exact Or.inr ⟨by omega, by rw [e, Nat.mod_eq_of_lt (by omega)]⟩

/- A hole has a positive length. -/
theorem InducedHole.pos {c : ℕ → V} {n : ℕ} (h : InducedHole G c n) : 0 < n := by
  have := h.four
  omega

/- Only the index modulo the length matters. -/
theorem InducedHole.mod {c : ℕ → V} {n : ℕ} (h : InducedHole G c n) (i : ℕ) : c (i % n) = c i := by
  have step (k r : ℕ) : c (r + k * n) = c r := by
    induction k with
    | zero => rw [Nat.zero_mul, Nat.add_zero]
    | succ k ih => rw [Nat.succ_mul, ← Nat.add_assoc, h.periodic, ih]
  have e : i % n + i / n * n = i := by rw [Nat.mul_comm]; exact Nat.mod_add_div i n
  have := step (i / n) (i % n)
  rw [e] at this
  exact this.symm

/- Every term of a hole is one of the first `n`. -/
theorem InducedHole.exists_lt {c : ℕ → V} {n : ℕ} (h : InducedHole G c n) (i : ℕ) :
    ∃ j < n, c i = c j := ⟨i % n, Nat.mod_lt _ h.pos, (h.mod i).symm⟩

/- Two indices give the same vertex exactly when they agree modulo the length. -/
theorem InducedHole.eq_iff {c : ℕ → V} {n i j : ℕ} (h : InducedHole G c n) :
    c i = c j ↔ i % n = j % n := by
  have li := Nat.mod_lt i h.pos
  have lj := Nat.mod_lt j h.pos
  rw [← h.mod i, ← h.mod j]
  refine ⟨fun e => ?_, fun e => by rw [e]⟩
  rcases lt_trichotomy (i % n) (j % n) with l | l | l
  · exact (h.ne _ _ l lj e).elim
  · exact l
  · exact (h.ne _ _ l li e.symm).elim

/- Adjacency on a hole for arbitrary indices. -/
theorem InducedHole.adj_iff {c : ℕ → V} {n i j : ℕ} (h : InducedHole G c n) :
    G.Adj (c i) (c j) ↔ (i + 1) % n = j % n ∨ (j + 1) % n = i % n := by
  have four := h.four
  have li := Nat.mod_lt i h.pos
  have lj := Nat.mod_lt j h.pos
  have si := succ_mod i h.pos
  have sj := succ_mod j h.pos
  rw [← h.mod i, ← h.mod j]
  rcases lt_trichotomy (i % n) (j % n) with l | l | l
  · rw [h.adj _ _ l lj]
    omega
  · rw [l]
    exact iff_of_false (G.loopless.irrefl _) (by omega)
  · rw [G.adj_comm, h.adj _ _ l li]
    omega

/- Successive terms of a hole are adjacent. -/
theorem InducedHole.adj_succ {c : ℕ → V} {n : ℕ} (h : InducedHole G c n) (i : ℕ) :
    G.Adj (c i) (c (i + 1)) :=
  h.adj_iff.mpr (Or.inl rfl)

/- A hole read from another starting vertex. -/
theorem InducedHole.shift {c : ℕ → V} {n : ℕ} (h : InducedHole G c n) (s : ℕ) :
    InducedHole G (fun i => c (s + i)) n where
  four := h.four
  periodic i := by
    rw [← Nat.add_assoc]
    exact h.periodic _
  ne i j ij jn e := by
    have := (add_mod_iff s i j n).mp (h.eq_iff.mp e)
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt jn] at this
    omega
  adj i j ij jn := by
    rw [h.adj_iff, Nat.add_assoc s i 1, Nat.add_assoc s j 1, add_mod_iff, add_mod_iff,
      ← h.adj_iff, h.adj i j ij jn]

/- A hole read in the other direction. -/
theorem InducedHole.reverse {c : ℕ → V} {n : ℕ} (h : InducedHole G c n) :
    InducedHole G (fun i => c (n - i % n)) n where
  four := h.four
  periodic i := by
    rw [Nat.add_mod_right]
  ne i j ij jn e := by
    rw [Nat.mod_eq_of_lt (show i < n by omega), Nat.mod_eq_of_lt jn] at e
    by_cases i0 : i = 0
    · subst i0
      rw [Nat.sub_zero, ← h.mod n, Nat.mod_self] at e
      exact h.ne 0 (n - j) (by omega) (by omega) e
    · exact h.ne (n - j) (n - i) (by omega) (by omega) e.symm
  adj i j ij jn := by
    have four := h.four
    rw [Nat.mod_eq_of_lt (show i < n by omega), Nat.mod_eq_of_lt jn]
    by_cases i0 : i = 0
    · subst i0
      rw [Nat.sub_zero, ← h.mod n, Nat.mod_self, h.adj 0 (n - j) (by omega) (by omega)]
      omega
    · rw [G.adj_comm, h.adj (n - j) (n - i) (by omega) (by omega)]
      omega

/- All vertices of a hole but one form an induced path. -/
theorem InducedHole.path {c : ℕ → V} {n : ℕ} (h : InducedHole G c n) : InducedSeq G c (n - 2) := by
  have four := h.four
  intro i j ij jn
  refine ⟨h.ne i j ij (by omega), ?_⟩
  rw [h.adj i j ij (by omega)]
  omega

/- A run of at most `n - 2` edges along an `n`-vertex hole is an induced path. -/
theorem InducedHole.arc {c : ℕ → V} {n L : ℕ} (h : InducedHole G c n) (s : ℕ) (hL : L ≤ n - 2) :
    InducedSeq G (fun i => c (s + i)) L :=
  (h.shift s).path.take hL

/- Adjacency on a hole for two indices below its length. -/
theorem InducedHole.adj_lt {c : ℕ → V} {n i j : ℕ} (h : InducedHole G c n) (hi : i < n)
    (hj : j < n) : G.Adj (c i) (c j) ↔
      j = i + 1 ∨ i = j + 1 ∨ i = 0 ∧ j + 1 = n ∨ j = 0 ∧ i + 1 = n := by
  have four := h.four
  rcases lt_trichotomy i j with l | l | l
  · rw [h.adj i j l hj]
    omega
  · subst l
    exact iff_of_false (G.loopless.irrefl _) (by omega)
  · rw [G.adj_comm, h.adj j i l hi]
    omega

/- Every vertex of a hole appears within one turn from any starting index. -/
theorem InducedHole.exists_add {c : ℕ → V} {n : ℕ} (h : InducedHole G c n) (s j : ℕ) :
    ∃ t < n, c (s + t) = c j := by
  have ls := Nat.mod_lt s h.pos
  have lj := Nat.mod_lt j h.pos
  have key (t : ℕ) (e : (s % n + t) % n = j % n) : c (s + t) = c j :=
    h.eq_iff.mpr (by rw [← Nat.mod_add_mod, e])
  by_cases le : s % n ≤ j % n
  · exact ⟨j % n - s % n, by omega, key _ (by
      rw [show s % n + (j % n - s % n) = j % n by omega, Nat.mod_mod])⟩
  · exact ⟨j % n + n - s % n, by omega, key _ (by
      rw [show s % n + (j % n + n - s % n) = j % n + n by omega, Nat.add_mod_right, Nat.mod_mod])⟩

/- A hole of one graph is a hole of another one that has the same edges on its vertices. -/
theorem InducedHole.transfer {H : SimpleGraph V} {c : ℕ → V} {n : ℕ} (h : InducedHole H c n)
    (e : ∀ i j, H.Adj (c i) (c j) ↔ G.Adj (c i) (c j)) : InducedHole G c n :=
  ⟨h.four, h.periodic, h.ne, fun i j ij jn => (e i j).symm.trans (h.adj i j ij jn)⟩

/- Two nonadjacent vertices `c 0` and `c j` of a hole split it into two induced paths, both from
`c 0` to `c j`. The inner vertices of the two paths are different and not joined by an edge. -/
theorem InducedHole.arcs {c : ℕ → V} {n j : ℕ} (h : InducedHole G c n) (j2 : 2 ≤ j)
    (jn : j + 2 ≤ n) : InducedSeq G c j ∧ InducedSeq G (fun t => c (n - t)) (n - j) ∧
      ∀ s t, 0 < s → s < j → 0 < t → t < n - j →
        c s ≠ c (n - t) ∧ ¬G.Adj (c s) (c (n - t)) := by
  refine ⟨h.path.take (by omega), (h.reverse.path.take (show n - j ≤ n - 2 by omega)).congr
    fun t ht => ?_, fun s t s0 sj t0 tn => ⟨h.ne _ _ (by omega) (by omega), fun e => ?_⟩⟩
  · rw [Nat.mod_eq_of_lt (show t < n by omega)]
  · have := (h.adj s (n - t) (by omega) (by omega)).mp e
    omega

/- Two induced paths joining the same two vertices form a hole if each has at least two edges and
their interiors are disjoint and anticomplete. -/
theorem Internal.hole_of_two {w z : ℕ → V} {L M : ℕ} (hw : InducedSeq G w L)
    (hz : InducedSeq G z M) (l2 : 2 ≤ L) (m2 : 2 ≤ M) (e0 : w 0 = z 0) (e1 : w L = z M)
    (cross : ∀ i j, 0 < i → i < L → 0 < j → j < M → w i ≠ z j ∧ ¬G.Adj (w i) (z j)) :
    ∃ c, InducedHole G c (L + M) ∧ (∀ i ≤ L, c i = w i) ∧
      ∀ j, 0 < j → j ≤ M → c (L + M - j) = z j := by
  obtain ⟨c, hc, low, high⟩ := hw.close_seq hz l2 m2 e0.symm e1.symm cross
  refine ⟨c, hc, low, fun j j0 jM => ?_⟩
  have := high (M - j) (by omega)
  rwa [show L + (M - j) = L + M - j by omega, Nat.sub_sub_self jM] at this

/- In a Berge graph, let an induced path of the complement have odd length and at least two edges,
and let a vertex be adjacent to neither of its two ends. Then the vertex has a nonneighbour among
the inner vertices of the path. -/
theorem _root_.SimpleGraph.IsBerge.exists_inner_not_adj (hG : IsBerge G) {q : ℕ → V} {m : ℕ}
    (hq : InducedSeq Gᶜ q m)
    (odd : Odd m) (two : 2 ≤ m) {z : V} (z0 : Gᶜ.Adj (q 0) z) (zm : Gᶜ.Adj (q m) z) :
    ∃ s, 0 < s ∧ s < m ∧ ¬G.Adj (q s) z := by
  by_contra! all
  have pair : BalancedPair G {q 0, q m} {v | ∃ s, 0 < s ∧ s < m ∧ q s = v} := hG.balancedPair
    (by rintro _ (rfl | rfl); exacts [⟨z0.1, z0.2⟩, ⟨zm.1, zm.2⟩])
    (by rintro _ ⟨s, s0, sm, rfl⟩; exact all s s0 sm)
  exact Nat.not_even_iff_odd.mpr odd (pair.antipaths q m hq two (Or.inl rfl) (Or.inr rfl)
    fun s s0 sm => ⟨s, s0, sm, rfl⟩)

/-- **Interior neighbours** (2.2 in the reference). In a Berge graph, let `X` be a finite set of
vertices that is connected in the complement. If an induced odd path avoids `X` and has both ends
but no edge complete to `X`, every vertex complete to `X` is adjacent to a vertex strictly inside
the path.

Source: [M. Chudnovsky, N. Robertson, P. Seymour and R. Thomas, *The strong perfect graph theorem*
(2.2)][chudnovsky2006strong]. -/
theorem _root_.SimpleGraph.IsBerge.sees_interior (hG : IsBerge G) {X : Set V} (fin : X.Finite)
    (conn : ((Gᶜ).induce X).Preconnected) {w : ℕ → V} {L : ℕ} (h : InducedSeq G w L) (odd : Odd L)
    (off : ∀ i ≤ L, w i ∉ X) (first : CompleteTo G X (w 0)) (last : CompleteTo G X (w L))
    (none : ∀ i < L, ¬(CompleteTo G X (w i) ∧ CompleteTo G X (w (i + 1)))) {v : V}
    (hv : CompleteTo G X v) : ∃ i, 0 < i ∧ i < L ∧ G.Adj v (w i) := by
  by_contra! miss
  have three : 3 ≤ L := by
    obtain ⟨k, hk⟩ := id odd
    have : L ≠ 1 := by
      rintro rfl
      exact none 0 Nat.one_pos ⟨first, last⟩
    omega
  have ne (i : ℕ) (i0 : 0 < i) (iL : i < L) : w i ≠ v := by
    intro e
    by_cases next : i + 1 < L
    · exact miss (i + 1) (by omega) next (by rw [← e]; exact h.adj_succ iL)
    · refine miss (i - 1) (by omega) (by omega) ?_
      have := (h.adj_succ (i := i - 1) (by omega)).symm
      rwa [show i - 1 + 1 = i by omega, e] at this
  -- the inner vertices and `X` form a balanced pair, but an antipath or a leap has odd length
  have pair : BalancedPair G {u | ∃ i, 0 < i ∧ i < L ∧ w i = u} X := hG.balancedPair
    (by
      rintro _ ⟨i, i0, iL, rfl⟩
      exact ⟨ne i i0 iL, fun e => miss i i0 iL e.symm⟩) hv
  rcases hG.odd_seq_attachment fin conn h odd off first last with
    ⟨i, iL, e⟩ | ⟨rfl, q, m, hq, om, q0, qm, mid⟩ | ⟨-, a, ha, b, hb, ab, sa, sb⟩
  · exact none i iL e
  · have two : 2 ≤ m := by
      obtain ⟨k, hk⟩ := id om
      have : m ≠ 1 := by
        rintro rfl
        have := hq.adj_succ Nat.one_pos
        rw [q0, qm] at this
        exact this.2 (h.adj_succ (i := 1) (by omega))
      omega
    exact Nat.not_even_iff_odd.mpr om (pair.antipaths q m hq two
      (by rw [q0]; exact ⟨1, by omega, by omega, rfl⟩)
      (by rw [qm]; exact ⟨2, by omega, by omega, rfl⟩) mid)
  · have out {x : V} (hx : x ∈ X) (i : ℕ) (iL : i < L) : x ≠ w i := fun e =>
      off i iL.le (by rw [← e]; exact hx)
    obtain ⟨s, leap, s0, sL, sm⟩ := h.replace_ends (by omega) ab
      (fun i i0 iL => ⟨out ha i iL, (sa i iL.le).trans (by omega)⟩)
      fun i i0 iL => ⟨out hb i iL, (sb i iL.le).trans (by omega)⟩
    exact Nat.not_even_iff_odd.mpr odd (pair.paths s L leap (by omega) (by rw [s0]; exact ha)
      (by rw [sL]; exact hb) fun i i0 iL => by rw [sm i i0 iL]; exact ⟨i, i0, iL, rfl⟩)

/- **One gap on an induced path** (a case of 2.3 in the reference). In a Berge graph take a finite
set `X`, connected in the complement, off the path. Let `s ≤ t` index vertices complete to `X` with
no such vertex strictly between them. If a vertex complete to `X` has no neighbour strictly between
these positions, `t - s` is one or even.

Source: [M. Chudnovsky, N. Robertson, P. Seymour and R. Thomas, *The strong perfect graph theorem*
(2.3)][chudnovsky2006strong]. -/
theorem _root_.SimpleGraph.IsBerge.path_gap (hG : IsBerge G) {X : Set V} (fin : X.Finite)
    (conn : ((Gᶜ).induce X).Preconnected) {w : ℕ → V} {L s t : ℕ} (h : InducedSeq G w L)
    (off : ∀ i ≤ L, w i ∉ X) (st : s ≤ t) (tL : t ≤ L) (first : CompleteTo G X (w s))
    (last : CompleteTo G X (w t)) (none : ∀ i, s < i → i < t → ¬CompleteTo G X (w i)) {v : V}
    (hv : CompleteTo G X v) (far : ∀ i, s < i → i < t → ¬G.Adj v (w i)) :
    t = s + 1 ∨ Even (t - s) := by
  by_cases one : t = s + 1
  · exact Or.inl one
  right
  by_contra odd
  rw [Nat.not_even_iff_odd] at odd
  obtain ⟨i, i0, iL, e⟩ := hG.sees_interior fin conn (h.segment st tL) odd
    (fun i hi => off (s + i) (by omega)) first
    (show CompleteTo G X (w (s + (t - s))) by rw [show s + (t - s) = t by omega]; exact last)
    (fun i iL a => by
      by_cases i0 : i = 0
      · exact none (s + (i + 1)) (by omega) (by omega) a.2
      · exact none (s + i) (by omega) (by omega) a.1) hv
  exact far (s + i) (by omega) (by omega) e

/- **One gap on a hole** (a case of 2.3 in the reference). In a Berge graph let a finite set `X`
that is connected in the complement avoid a hole of length `n`. Suppose `c 0`, `c L` and `c k` are
complete to `X`, where `L < k < n`, but no position strictly between `0` and `L` is complete to `X`.
Then `L` is one or even.

Source: [M. Chudnovsky, N. Robertson, P. Seymour and R. Thomas, *The strong perfect graph theorem*
(2.3)][chudnovsky2006strong]. -/
theorem _root_.SimpleGraph.IsBerge.hole_gap (hG : IsBerge G) {X : Set V} (fin : X.Finite)
    (conn : ((Gᶜ).induce X).Preconnected) {c : ℕ → V} {n L k : ℕ} (h : InducedHole G c n)
    (off : ∀ i, c i ∉ X) (first : CompleteTo G X (c 0)) (last : CompleteTo G X (c L)) (Lk : L < k)
    (kn : k < n) (third : CompleteTo G X (c k))
    (none : ∀ i, 0 < i → i < L → ¬CompleteTo G X (c i)) : L = 1 ∨ Even L := by
  have := hG.path_gap fin conn (h.path) (fun i _ => off i) (Nat.zero_le L) (by omega) first last
    none third fun i i0 iL e => by
      have := (h.adj i k (by omega) kn).mp e.symm
      omega
  simpa using this

open scoped Classical in
/-- Let a property hold for `0` and for `L`. Suppose that any two indices up to `L` with this
property, without a further one between them, differ by one or by an even number. Then the number of
indices `i < L` for which it holds at both `i` and `i + 1` has the parity of `L`. -/
private theorem good_parity (P : ℕ → Prop) (L : ℕ) (first : P 0) (last : P L)
    (gap : ∀ s t, s < t → t ≤ L → P s → P t → (∀ i, s < i → i < t → ¬P i) →
      t = s + 1 ∨ Even (t - s)) :
    ((Finset.range L).filter fun i => P i ∧ P (i + 1)).card % 2 = L % 2 := by
  induction L using Nat.strong_induction_on with
  | _ L ih =>
    rcases Nat.eq_zero_or_pos L with rfl | pos
    · simp
    obtain ⟨s, sl, ps, none⟩ : ∃ s, s < L ∧ P s ∧ ∀ i, s < i → i < L → ¬P i := by
      refine ⟨Nat.findGreatest P (L - 1), ?_, Nat.findGreatest_spec (P := P) (Nat.zero_le _) first,
        fun i si il => Nat.findGreatest_is_greatest si (by omega)⟩
      have := Nat.findGreatest_le (P := P) (L - 1)
      omega
    have prev := ih s sl ps fun a b ab bs => gap a b ab (by omega)
    by_cases one : L = s + 1
    · have split : (Finset.range L).filter (fun i => P i ∧ P (i + 1)) =
          insert s ((Finset.range s).filter fun i => P i ∧ P (i + 1)) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert]
        constructor
        · rintro ⟨il, a⟩
          by_cases h : i = s
          · exact .inl h
          · exact .inr ⟨by omega, a⟩
        · rintro (rfl | ⟨a, b⟩)
          · exact ⟨sl, ps, one ▸ last⟩
          · exact ⟨by omega, b⟩
      rw [split, Finset.card_insert_of_notMem (by simp)]
      omega
    · obtain ⟨k, hk⟩ := (gap s L sl le_rfl ps last none).resolve_left one
      have split : (Finset.range L).filter (fun i => P i ∧ P (i + 1)) =
          (Finset.range s).filter fun i => P i ∧ P (i + 1) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_range]
        constructor
        · rintro ⟨il, a⟩
          refine ⟨?_, a⟩
          by_contra h
          rcases Nat.lt_or_ge s i with si | si
          · exact none i si il a.1
          · exact none (i + 1) (by omega) (by omega) a.2
        · rintro ⟨a, b⟩
          exact ⟨by omega, b⟩
      rw [split]
      omega

/-- Mark both endpoints of the interval from `0` to `L`. If successive marks are one or an even
number of steps apart, the number of unit steps with both ends marked has the parity of `L`. -/
private theorem ncard_steps_mod_two (P : ℕ → Prop) {L : ℕ} (first : P 0) (last : P L)
    (gap : ∀ s t, s < t → t ≤ L → P s → P t → (∀ i, s < i → i < t → ¬P i) →
      t = s + 1 ∨ Even (t - s)) : {i | i < L ∧ P i ∧ P (i + 1)}.ncard % 2 = L % 2 := by
  classical
  have same : {i | i < L ∧ P i ∧ P (i + 1)} =
      ((Finset.range L).filter fun i => P i ∧ P (i + 1) : Finset ℕ) := by
    ext i
    simp
  rw [same, Set.ncard_coe_finset, ← good_parity P L first last gap]

/- **Counting complete edges on an arc** (2.3 in the reference, for a hole). In a Berge graph let
`X` be a finite set, connected in the complement, off a hole of length `n` that has three or more
vertices complete to `X`. Let `c 0` and `c L` be complete to `X`, where `L ≤ n`. Among the first `L`
edges, the number with both ends complete to `X` has the parity of `L`.

Source: [M. Chudnovsky, N. Robertson, P. Seymour and R. Thomas, *The strong perfect graph theorem*
(2.3)][chudnovsky2006strong]. -/
theorem _root_.SimpleGraph.IsBerge.complete_edges_stretch (hG : IsBerge G) {X : Set V}
    (fin : X.Finite)
    (conn : ((Gᶜ).induce X).Preconnected) {c : ℕ → V} {n L : ℕ} (h : InducedHole G c n)
    (off : ∀ i, c i ∉ X) (many : ∃ i j k, i < j ∧ j < k ∧ k < n ∧ CompleteTo G X (c i) ∧
      CompleteTo G X (c j) ∧ CompleteTo G X (c k)) (Ln : L ≤ n) (first : CompleteTo G X (c 0))
    (last : CompleteTo G X (c L)) :
    {i | i < L ∧ CompleteTo G X (c i) ∧ CompleteTo G X (c (i + 1))}.ncard % 2 = L % 2 := by
  refine ncard_steps_mod_two (fun i => CompleteTo G X (c i)) first last
    fun s t st tL ps pt no => ?_
  -- a complete vertex other than the two ends of the gap
  obtain ⟨r, rn, rs, rt, rz, pr⟩ :
      ∃ r, r < n ∧ r ≠ s ∧ r ≠ t ∧ (t ≠ n ∨ r ≠ 0) ∧ CompleteTo G X (c r) := by
    obtain ⟨i, j, k, ij, jk, kn, pi, pj, pk⟩ := many
    by_cases hi : i ≠ s ∧ i ≠ t ∧ (t ≠ n ∨ i ≠ 0)
    · exact ⟨i, by omega, hi.1, hi.2.1, hi.2.2, pi⟩
    by_cases hj : j ≠ s ∧ j ≠ t ∧ (t ≠ n ∨ j ≠ 0)
    · exact ⟨j, by omega, hj.1, hj.2.1, hj.2.2, pj⟩
    exact ⟨k, kn, by omega, by omega, by omega, pk⟩
  have out : r < s ∨ t < r := by
    by_contra! b
    exact no r (by omega) (by omega) pr
  obtain ⟨k, k1, k2, pk⟩ : ∃ k, t - s < k ∧ k < n ∧ CompleteTo G X (c (s + k)) := by
    rcases out with o | o
    · exact ⟨r + n - s, by omega, by omega, by
        rw [show s + (r + n - s) = r + n by omega, h.periodic]; exact pr⟩
    · exact ⟨r - s, by omega, by omega, by rw [show s + (r - s) = r by omega]; exact pr⟩
  have := hG.hole_gap fin conn (h.shift s) (fun i => off (s + i)) ps
    (show CompleteTo G X (c (s + (t - s))) by rw [show s + (t - s) = t by omega]; exact pt) k1 k2 pk
    fun i i0 iL => no (s + i) (by omega) (by omega)
  exact this.imp_left fun e => by omega

/-- **Counting complete edges on a hole** (the last part of 2.3 in the reference). In a Berge graph
let a finite set `X` that is connected in the complement avoid a hole. If `X` is complete to three
distinct hole vertices, the number of edges with both endpoints complete to `X` is even.

Source: [M. Chudnovsky, N. Robertson, P. Seymour and R. Thomas, *The strong perfect graph theorem*
(2.3)][chudnovsky2006strong]. -/
theorem _root_.SimpleGraph.IsBerge.even_complete_edges (hG : IsBerge G) {X : Set V} (fin : X.Finite)
    (conn : ((Gᶜ).induce X).Preconnected) {c : ℕ → V} {n : ℕ} (h : InducedHole G c n)
    (off : ∀ i, c i ∉ X) (many : ∃ i j k, i < j ∧ j < k ∧ k < n ∧ CompleteTo G X (c i) ∧
      CompleteTo G X (c j) ∧ CompleteTo G X (c k)) :
    Even {i | i < n ∧ CompleteTo G X (c i) ∧ CompleteTo G X (c (i + 1))}.ncard := by
  have pos := h.pos
  obtain ⟨i, j, k, ij, jk, kn, pi, pj, pk⟩ := many
  -- read the hole from `c i`; this only rotates the edges
  have turn := hG.complete_edges_stretch fin conn (h.shift i) (fun t => off (i + t)) (L := n)
    ⟨0, j - i, k - i, by omega, by omega, by omega, pi,
      by rwa [show i + (j - i) = j by omega], by rwa [show i + (k - i) = k by omega]⟩
    le_rfl pi (by rwa [h.periodic])
  rw [Nat.even_iff, ← Nat.even_iff.mp (hG.even_hole h), ← turn]
  refine congrArg (· % 2) (Set.ncard_congr (fun t _ => (i + t) % n) (fun t ht => ?_)
    (fun s t hs ht e => ?_) fun u hu => ?_).symm
  · refine ⟨Nat.mod_lt _ pos, by rw [h.mod]; exact ht.2.1, ?_⟩
    rw [h.eq_iff.mpr (show ((i + t) % n + 1) % n = (i + (t + 1)) % n by
      rw [Nat.mod_add_mod, Nat.add_assoc])]
    exact ht.2.2
  · have := (add_mod_iff i s t n).mp e
    rwa [Nat.mod_eq_of_lt hs.1, Nat.mod_eq_of_lt ht.1] at this
  · obtain ⟨t, tn, e⟩ := h.exists_add i u
    have e' : (i + t) % n = u := (h.eq_iff.mp e).trans (Nat.mod_eq_of_lt hu.1)
    refine ⟨t, ⟨tn, by rw [e]; exact hu.2.1, ?_⟩, e'⟩
    rw [h.eq_iff.mpr (show (i + (t + 1)) % n = (u + 1) % n by
      rw [← Nat.add_assoc, ← Nat.mod_add_mod, e'])]
    exact hu.2.2

end SimpleGraph.Berge
