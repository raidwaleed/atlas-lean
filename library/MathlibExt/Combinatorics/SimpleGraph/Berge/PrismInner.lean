/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.Berge.PrismAttachments
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import MathlibExt.Combinatorics.SimpleGraph.Berge.Internal.PathDetours

/-! # Attachments inside a rung of a prism

This file draws three conclusions from the description of a connected set outside a prism, 10.1 of
the reference, in a Berge graph. A vertex is major for a prism if at least two corners of each
triangle are among its neighbours.

Take an induced path outside the prism whose two ends are adjacent to the two ends of an edge each,
on two different rungs, and let there be no other edges between path and prism. If the first vertex
of the path is not major, the graph contains the line graph of some bipartite subdivision of `K₄`.
This is the construction behind 10.1 and 10.2 of the reference. The line graph is nondegenerate
unless both rungs are single edges.

Now suppose that the graph contains no nondegenerate line graph of this kind. Let a connected set
outside the prism contain no major vertex, and let it have neighbours on two rungs, at least one of
them an inner vertex of its rung. Then it contains an induced path whose first vertex is adjacent to
the two corners of one triangle on the other rungs, and whose last vertex has a neighbour outside
this triangle on the rung of the inner vertex. This is 10.3 of the reference.

Finally, let the attachments of a connected set avoid one of the three rungs, and let them lie
neither on one rung nor in one triangle. Under the same assumptions, they are then the four ends of
the other two rungs. This is 10.4 of the reference (`Prism.attachments_of_avoid`).

## References

* [M. Chudnovsky, N. Robertson, P. Seymour and R. Thomas, *The strong perfect graph theorem* (5.3
  and Section 10)][chudnovsky2006strong]
-/

@[expose] public section

namespace SimpleGraph.Berge

open SimpleGraph.Berge.Internal

variable {V : Type*} {G : SimpleGraph V} {d : Fin 3 → ℕ} {w : Fin 3 → ℕ → V} {f : ℕ → V} {n : ℕ}

/-- In a Berge graph let the edges between a prism and an induced path outside it be those of an
`EdgeJump`, at the positions `p` and `q`. If `p` and the length `n` of the path are not both zero,
then the path and the parts of the two rungs up to the first triangle form a hole, so `p + q + n` is
odd. -/
private theorem Prism.edge_parity (hG : IsBerge G) (h : Prism G d w) (line : InducedSeq G f n)
    (off : ∀ l ≤ n, ∀ p, ∀ s ≤ d p, f l ≠ w p s) {i j : Fin 3} (ij : i ≠ j) {p q : ℕ}
    (pi : p < d i) (qj : q < d j) (see : ∀ l ≤ n, ∀ r, ∀ z ≤ d r, (G.Adj (f l) (w r z) ↔
      l = 0 ∧ r = i ∧ (z = p ∨ z = p + 1) ∨ l = n ∧ r = j ∧ (z = q ∨ z = q + 1)))
    (big : 0 < p + n) : Odd (p + q + n) := by
  have one := ((h.seq i).take pi.le).join line fun s sp l ln => by
    refine ⟨(off l ln i s (by omega)).symm, ?_⟩
    rw [G.adj_comm, see l ln i s (by omega)]
    constructor
    · rintro (a | a)
      exacts [by omega, (ij a.2.1).elim]
    · rintro ⟨rfl, rfl⟩
      exact Or.inl ⟨rfl, rfl, Or.inl rfl⟩
  have two := (((h.seq j).take qj.le).snoc (z := f n)
    (fun s sq => (off n le_rfl j s (by omega)).symm) fun s sq => by
      rw [G.adj_comm, see n le_rfl j s (by omega)]
      constructor
      · rintro (a | a)
        exacts [(ij a.2.1.symm).elim, by omega]
      · rintro rfl
        exact Or.inr ⟨rfl, rfl, Or.inl rfl⟩).precede (v := w i 0) fun t tq => by
      by_cases t' : t ≤ q
      · rw [joinSeq_left t']
        have := h.apart i j ij 0 (Nat.zero_le _) t (by omega)
        exact ⟨this.1, this.2.trans (by omega)⟩
      · rw [joinSeq_right (by omega)]
        refine ⟨(off n le_rfl i 0 (Nat.zero_le _)).symm, ?_⟩
        rw [G.adj_comm, see n le_rfl i 0 (Nat.zero_le _)]
        constructor
        · rintro (a | a)
          exacts [by omega, (ij a.2.1).elim]
        · omega
  obtain ⟨x, hx⟩ := hG.even_add one two (by omega) (by omega)
    (by rw [joinSeq_left (Nat.zero_le _)]; rfl)
    (by
      change joinSeq (w j) q (fun _ => f n) (q + 1) = _
      rw [joinSeq_right (by omega), joinSeq_right (by omega)]
      congr 1
      omega) fun a b a0 an b0 bq => by
      obtain ⟨b, rfl⟩ : ∃ x, b = x + 1 := ⟨b - 1, by omega⟩
      change joinSeq (w i) p f a ≠ joinSeq (w j) q (fun _ => f n) b ∧
        ¬G.Adj (joinSeq (w i) p f a) (joinSeq (w j) q (fun _ => f n) b)
      rw [joinSeq_left (by omega : b ≤ q)]
      by_cases a' : a ≤ p
      · rw [joinSeq_left a']
        have := h.apart i j ij a (by omega) b (by omega)
        exact ⟨this.1, fun e => by have := this.2.mp e; omega⟩
      · rw [joinSeq_right (by omega)]
        refine ⟨off _ (by omega) j b (by omega), fun e => ?_⟩
        rcases (see _ (by omega) j b (by omega)).mp e with a | a
        exacts [ij a.2.1.symm, by omega]
  exact ⟨x - 2, by omega⟩

private theorem branch_cases : ∀ e : Branch, e = ⟨(0, 1), by decide⟩ ∨ e = ⟨(0, 2), by decide⟩ ∨
    e = ⟨(0, 3), by decide⟩ ∨ e = ⟨(1, 2), by decide⟩ ∨ e = ⟨(1, 3), by decide⟩ ∨
    e = ⟨(2, 3), by decide⟩ := by decide

private def sixth {α : Type*} (a b c d e f : α) (x : Branch) : α :=
  if x.val = (0, 1) then a else if x.val = (0, 2) then b else if x.val = (0, 3) then c else
    if x.val = (1, 2) then d else if x.val = (1, 3) then e else f

private theorem corner_meet (d : Branch → ℕ) (e f : Branch) (i j : ℕ) :
    (∃ v, Branch.AtCorner d e i v ∧ Branch.AtCorner d f j v) ↔
      i = 0 ∧ j = 0 ∧ e.val.1 = f.val.1 ∨ i = 0 ∧ j + 1 = d f ∧ e.val.1 = f.val.2 ∨
      i + 1 = d e ∧ j = 0 ∧ e.val.2 = f.val.1 ∨ i + 1 = d e ∧ j + 1 = d f ∧ e.val.2 = f.val.2 := by
  constructor
  · rintro ⟨v, ⟨a, rfl⟩ | ⟨a, rfl⟩, ⟨b, c⟩ | ⟨b, c⟩⟩
    exacts [.inl ⟨a, b, c⟩, .inr (.inl ⟨a, b, c⟩), .inr (.inr (.inl ⟨a, b, c⟩)),
      .inr (.inr (.inr ⟨a, b, c⟩))]
  · rintro (⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩)
    exacts [⟨_, .inl ⟨a, rfl⟩, .inl ⟨b, c⟩⟩, ⟨_, .inl ⟨a, rfl⟩, .inr ⟨b, c⟩⟩,
      ⟨_, .inr ⟨a, rfl⟩, .inl ⟨b, c⟩⟩, ⟨_, .inr ⟨a, rfl⟩, .inr ⟨b, c⟩⟩]

/-- Contacts between the rungs `0`, `1`, `2` with last positions `a`, `b`, `c`, and the path `3`
with last position `n`. -/
private def Contact (p q a b c n : ℕ) (x : Fin 4) (s : ℕ) (y : Fin 4) (t : ℕ) : Prop :=
  x = y ∧ (s + 1 = t ∨ t + 1 = s) ∨
  x = 0 ∧ y = 1 ∧ (s = 0 ∧ t = 0 ∨ s = a ∧ t = b) ∨
  x = 1 ∧ y = 0 ∧ (s = 0 ∧ t = 0 ∨ s = b ∧ t = a) ∨
  x = 0 ∧ y = 2 ∧ (s = 0 ∧ t = 0 ∨ s = a ∧ t = c) ∨
  x = 2 ∧ y = 0 ∧ (s = 0 ∧ t = 0 ∨ s = c ∧ t = a) ∨
  x = 1 ∧ y = 2 ∧ (s = 0 ∧ t = 0 ∨ s = b ∧ t = c) ∨
  x = 2 ∧ y = 1 ∧ (s = 0 ∧ t = 0 ∨ s = c ∧ t = b) ∨
  x = 3 ∧ y = 0 ∧ s = 0 ∧ (t = p ∨ t = p + 1) ∨ x = 0 ∧ y = 3 ∧ t = 0 ∧ (s = p ∨ s = p + 1) ∨
  x = 3 ∧ y = 1 ∧ s = n ∧ (t = q ∨ t = q + 1) ∨ x = 1 ∧ y = 3 ∧ t = n ∧ (s = q ∨ s = q + 1)

/- **Splitting two routes.** Take three disjoint induced paths of the same parity whose only
connections are the two triangles formed by their first and their last vertices. The third path may
be a single vertex. Let an induced path of length `n` lie outside them. Suppose that the neighbours
of its first vertex on the three paths are the vertices at positions `p` and `p + 1` of one path,
that those of its last vertex are the vertices at positions `q` and `q + 1` of another path, and
that its inner vertices have none. For `n = 0`, the only vertex of the path has all four of these
neighbours. If `p + q + n` is odd, these vertices form a `TetraLine` with the six given branch
lengths. The construction follows the arguments for 5.3 and 10.2 in the reference.

Source: [M. Chudnovsky, N. Robertson, P. Seymour and R. Thomas, *The strong perfect graph theorem*
(5.3 and 10.2)][chudnovsky2006strong]. -/
theorem Internal.tetra_of_split_routes (seq : ∀ i, InducedSeq G (w i) (d i))
    (apart : ∀ i j, i ≠ j → ∀ s ≤ d i, ∀ t ≤ d j, w i s ≠ w j t ∧
      (G.Adj (w i s) (w j t) ↔ s = 0 ∧ t = 0 ∨ s = d i ∧ t = d j))
    (line : InducedSeq G f n)
    (off : ∀ l ≤ n, ∀ p, ∀ s ≤ d p, f l ≠ w p s) {i j k : Fin 3} (ij : i ≠ j) (ik : i ≠ k)
    (jk : j ≠ k) {p q : ℕ} (pi : p < d i) (qj : q < d j)
    (see : ∀ l ≤ n, ∀ r, ∀ z ≤ d r, (G.Adj (f l) (w r z) ↔
      l = 0 ∧ r = i ∧ (z = p ∨ z = p + 1) ∨ l = n ∧ r = j ∧ (z = q ∨ z = q + 1)))
    (odd : Odd (p + q + n)) (eij : Even (d i) ↔ Even (d j)) (eik : Even (d i) ↔ Even (d k)) :
    ∃ l v, TetraLine G l v ∧ l ⟨(0, 1), by decide⟩ = p + 1 ∧
      l ⟨(0, 2), by decide⟩ = q + 1 ∧ l ⟨(0, 3), by decide⟩ = d k + 1 ∧
      l ⟨(1, 2), by decide⟩ = n + 1 ∧ l ⟨(1, 3), by decide⟩ = d i - p ∧
      l ⟨(2, 3), by decide⟩ = d j - q := by
  let pos (x : Fin 4) : ℕ → V := if x = 0 then w i else if x = 1 then w j else if x = 2 then w k
    else f
  let top (x : Fin 4) : ℕ := if x = 0 then d i else if x = 1 then d j else if x = 2 then d k else n
  have same (r : Fin 3) (x : Fin 4) (s t : ℕ) (hs : s ≤ d r) (ht : t ≤ d r) :
      (w r s = w r t ↔ x = x ∧ s = t) ∧ (G.Adj (w r s) (w r t) ↔ s + 1 = t ∨ t + 1 = s) :=
    ⟨⟨fun e => ⟨rfl, (seq r).inj hs ht e⟩, fun e => by rw [e.2]⟩,
      ((seq r).adj_iff hs ht).trans (by omega)⟩
  have facts (x y : Fin 4) (s t : ℕ) (hs : s ≤ top x) (ht : t ≤ top y) :
      (pos x s = pos y t ↔ x = y ∧ s = t) ∧
        (G.Adj (pos x s) (pos y t) ↔ Contact p q (d i) (d j) (d k) n x s y t) := by
    fin_cases x <;> fin_cases y <;>
      simp only [pos, top, Contact, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Fin.reduceEq, ↓reduceIte, one_ne_zero, zero_ne_one, true_and, false_and, and_false,
        and_self, or_false, false_or, or_self, iff_false] at hs ht ⊢
    · simpa using same i 0 s t hs ht
    · exact apart i j ij s hs t ht
    · exact apart i k ik s hs t ht
    · refine ⟨(off t ht i s hs).symm, (G.adj_comm _ _).trans ((see t ht i s hs).trans ?_)⟩
      simp [ij]
    · exact apart j i ij.symm s hs t ht
    · simpa using same j 1 s t hs ht
    · exact apart j k jk s hs t ht
    · refine ⟨(off t ht j s hs).symm, (G.adj_comm _ _).trans ((see t ht j s hs).trans ?_)⟩
      simp [ij.symm]
    · exact apart k i ik.symm s hs t ht
    · exact apart k j jk.symm s hs t ht
    · simpa using same k 2 s t hs ht
    · refine ⟨(off t ht k s hs).symm, fun e => ?_⟩
      have := (see t ht k s hs).mp e.symm
      simp [ik.symm, jk.symm] at this
    · refine ⟨off s hs i t ht, (see s hs i t ht).trans ?_⟩
      simp [ij]
    · refine ⟨off s hs j t ht, (see s hs j t ht).trans ?_⟩
      simp [ij.symm]
    · refine ⟨off s hs k t ht, fun e => ?_⟩
      have := (see s hs k t ht).mp e
      simp [ik.symm, jk.symm] at this
    · exact ⟨⟨line.inj hs ht, fun e => by rw [e]⟩, (line.adj_iff hs ht).trans (by omega)⟩
  let kind := sixth (0 : Fin 4) 1 2 3 0 1
  let start := sixth 0 0 0 0 (p + 1) (q + 1)
  let size := sixth (p + 1) (q + 1) (d k + 1) (n + 1) (d i - p) (d j - q)
  refine ⟨size, fun e s => pos (kind e) (start e + s), ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  refine ⟨⟨fun c => if c = 0 then false else
    if c = 1 then decide (p % 2 = 0) else if c = 2 then decide (q % 2 = 0) else
      decide (d k % 2 = 0), fun e => ?_⟩, fun e s hs f t ht => ?_⟩
  · rw [Nat.odd_iff] at odd
    rw [Nat.even_iff, Nat.even_iff] at eij eik
    rcases branch_cases e with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [size, sixth, Nat.odd_iff] <;> omega
  · have fine (e : Branch) (s : ℕ) (hs : s < size e) : start e + s ≤ top (kind e) := by
      rcases branch_cases e with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [size, start, kind, top, sixth] at hs ⊢ <;> omega
    have := facts (kind e) (kind f) (start e + s) (start f + t) (fine e s hs) (fine f t ht)
    refine ⟨this.1.trans ?_, this.2.trans ?_⟩
    · clear this
      rcases branch_cases e with rfl | rfl | rfl | rfl | rfl | rfl <;>
        rcases branch_cases f with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [size, start, kind, sixth] at hs ht ⊢ <;> omega
    · clear this
      rw [corner_meet]
      rcases branch_cases e with rfl | rfl | rfl | rfl | rfl | rfl <;>
        rcases branch_cases f with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [size, start, kind, sixth, Contact] at hs ht ⊢ <;> omega

/-- **An edge jump yields a line graph** (10.2 of the reference, with the construction of 10.1). In
a Berge graph, let an induced path outside a prism have the edges to it that `EdgeJump` describes,
and let its first vertex not be major. Then the graph contains the line graph of some bipartite
subdivision of `K₄`. This line graph is nondegenerate, or the two rungs that contain neighbours of
the path are single edges.

Source: [M. Chudnovsky, N. Robertson, P. Seymour and R. Thomas, *The strong perfect graph theorem*
(10.2 and 10.1)][chudnovsky2006strong]. -/
theorem Prism.tetra_of_edgeJump (hG : IsBerge G) (h : Prism G d w) (line : InducedSeq G f n)
    (off : ∀ l ≤ n, ∀ p, ∀ s ≤ d p, f l ≠ w p s) (e : EdgeJump G d w f n)
    (minor : ¬PrismMajor G d w (f 0)) : HasTetraLine G ∧ (HasProperTetraLine G ∨
      ∃ i j, i ≠ j ∧ d i = 1 ∧ d j = 1 ∧ ∀ s ≤ 1, G.Adj (f 0) (w i s) ∧ G.Adj (f n) (w j s)) := by
  obtain ⟨i, j, p, q, ij, pi, qj, see⟩ := e
  obtain ⟨k, ik, jk⟩ := Prism.other_index i j ij
  have eij := h.even_iff hG i j
  suffices odd : Odd (p + q + n) by
    obtain ⟨l, v, tetra, l01, l02, l03, -, l13, l23⟩ := tetra_of_split_routes h.seq h.apart line off
      ij ik jk pi qj see odd eij (h.even_iff hG i k)
    refine ⟨⟨l, v, tetra⟩, ?_⟩
    by_cases short : d i = 1 ∧ d j = 1
    · refine .inr ⟨i, j, ij, short.1, short.2, fun s s1 => ⟨?_, ?_⟩⟩
      · exact (see 0 (Nat.zero_le n) i s (by omega)).mpr (.inl ⟨rfl, rfl, by omega⟩)
      · exact (see n le_rfl j s (by omega)).mpr (.inr ⟨rfl, rfl, by omega⟩)
    · -- the third rung is long, and so is one of the four branches that meet it
      refine .inl ⟨l, v, tetra, fun e => ?_⟩
      have := h.pos i
      have := h.pos j
      have := h.pos k
      have long : 2 ≤ l ⟨(0, 3), by decide⟩ := by rw [l03]; omega
      obtain ⟨g, g₁, g₂, lg⟩ : ∃ g : Branch, g.val ≠ (0, 3) ∧ g.val ≠ (1, 2) ∧ 2 ≤ l g := by
        by_cases di : d i = 1
        · by_cases q0 : q = 0
          · exact ⟨⟨(2, 3), by decide⟩, by decide, by decide, by rw [l23]; omega⟩
          · exact ⟨⟨(0, 2), by decide⟩, by decide, by decide, by rw [l02]; omega⟩
        · by_cases p0 : p = 0
          · exact ⟨⟨(1, 3), by decide⟩, by decide, by decide, by rw [l13]; omega⟩
          · exact ⟨⟨(0, 1), by decide⟩, by decide, by decide, by rw [l01]; omega⟩
      have meet : ∀ e g : Branch, g.val ≠ (0, 3) → g.val ≠ (1, 2) →
          (g ≠ e ∧ Branch.Meet e g) ∨ (⟨(0, 3), by decide⟩ : Branch) ≠ e ∧
            Branch.Meet e ⟨(0, 3), by decide⟩ := by
        unfold Branch.Meet
        decide
      rcases meet e g g₁ g₂ with k | k
      exacts [⟨g, k.1, k.2, lg⟩, ⟨_, k.1, k.2, long⟩]
  by_cases big : 0 < p + n
  · exact h.edge_parity hG line off ij pi qj see big
  obtain rfl : n = 0 := by omega
  obtain rfl : p = 0 := by omega
  -- a single vertex may be read from either rung
  have turn {w' : Fin 3 → ℕ → V} {p q : ℕ} (see : ∀ l ≤ 0, ∀ r, ∀ z ≤ d r, (G.Adj (f l) (w' r z) ↔
      l = 0 ∧ r = i ∧ (z = p ∨ z = p + 1) ∨ l = 0 ∧ r = j ∧ (z = q ∨ z = q + 1))) :
      ∀ l ≤ 0, ∀ r, ∀ z ≤ d r, (G.Adj (f l) (w' r z) ↔
        l = 0 ∧ r = j ∧ (z = q ∨ z = q + 1) ∨ l = 0 ∧ r = i ∧ (z = p ∨ z = p + 1)) :=
    fun l l0 r z zr => (see l l0 r z zr).trans or_comm
  by_cases q0 : 0 < q
  · have := h.edge_parity hG line off ij.symm qj pi (turn see) (by omega)
    rwa [Nat.add_comm q 0] at this
  obtain rfl : q = 0 := by omega
  exfalso
  have back : ∀ l ≤ 0, ∀ r, ∀ z ≤ d r, (G.Adj (f l) (w r (d r - z)) ↔
      l = 0 ∧ r = i ∧ (z = d i - 1 ∨ z = d i - 1 + 1) ∨
        l = 0 ∧ r = j ∧ (z = d j - 1 ∨ z = d j - 1 + 1)) := fun l l0 r z zr => by
    rw [see l l0 r _ (by omega)]
    constructor
    · rintro (⟨a, rfl, b⟩ | ⟨a, rfl, b⟩)
      exacts [.inl ⟨a, rfl, by omega⟩, .inr ⟨a, rfl, by omega⟩]
    · rintro (⟨a, rfl, b⟩ | ⟨a, rfl, b⟩)
      exacts [.inl ⟨a, rfl, by omega⟩, .inr ⟨a, rfl, by omega⟩]
  have offb : ∀ l ≤ 0, ∀ p, ∀ s ≤ d p, f l ≠ w p (d p - s) := fun l l0 p s sp =>
    off l l0 p _ (by omega)
  rw [Nat.even_iff, Nat.even_iff] at eij
  by_cases di : 1 < d i
  · have := h.flip.edge_parity hG line offb ij (by omega) (by omega) back (by omega)
    rw [Nat.odd_iff] at this
    omega
  by_cases dj : 1 < d j
  · have := h.flip.edge_parity hG line offb ij.symm (by omega) (by omega) (turn back) (by omega)
    rw [Nat.odd_iff] at this
    omega
  · refine minor ⟨⟨i, j, ij, ?_, ?_⟩, ⟨i, j, ij, ?_, ?_⟩⟩
    · exact (see 0 le_rfl i 0 (by omega)).mpr (.inl ⟨rfl, rfl, .inl rfl⟩)
    · exact (see 0 le_rfl j 0 (by omega)).mpr (.inr ⟨rfl, rfl, .inl rfl⟩)
    · exact (see 0 le_rfl i _ le_rfl).mpr (.inl ⟨rfl, rfl, .inr (by omega)⟩)
    · exact (see 0 le_rfl j _ le_rfl).mpr (.inr ⟨rfl, rfl, .inr (by omega)⟩)

/-- The first vertex of the path is adjacent to the two first ends other than that of `k`, and the
last vertex has a neighbour on `k` other than the first end. All other edges between path and prism
lead to the first end of `k`, or from the last vertex of the path to `k`. -/
structure RungJump (G : SimpleGraph V) (d : Fin 3 → ℕ) (w : Fin 3 → ℕ → V) (k : Fin 3) (f : ℕ → V)
    (n : ℕ) : Prop where
  /-- The first vertex is adjacent to the two other first ends. -/
  start : ∀ r, r ≠ k → G.Adj (f 0) (w r 0)
  /-- The last vertex has a neighbour on rung `k` other than the first end. -/
  reach : ∃ z ≤ d k, 0 < z ∧ G.Adj (f n) (w k z)
  /-- All other edges lead to the first end of rung `k`, or from the last vertex to rung `k`. -/
  only : ∀ l ≤ n, ∀ r, ∀ z ≤ d r, G.Adj (f l) (w r z) → r = k ∧ (z = 0 ∨ l = n) ∨ l = 0 ∧ z = 0

/-- Every corner jump is a jump onto one of the rungs. -/
private theorem CornerJump.rung (h : CornerJump G d w f n) : ∃ k, RungJump G d w k f n := by
  obtain ⟨i, j, k, ij, ik, jk, e₁, e₂, reach, only⟩ := h
  refine ⟨k, fun r rk => ?_, reach, only⟩
  rcases Prism.index_cases i j k ij ik jk r with rfl | rfl | rfl
  exacts [e₁, e₂, (rk rfl).elim]

/- **Jumps when there is no edge jump.** As in 10.1, let a connected set outside a prism of a Berge
graph contain no major vertex and have two spread attachments. If no induced path in the set is an
`EdgeJump`, then one of them is a `TriangleJump` or a `RungJump`, the latter perhaps for the prism
with all rungs turned round. -/
theorem Prism.jump_of_no_edgeJump (hG : IsBerge G) (h : Prism G d w) {F : Set V}
    (conn : (G.induce F).Preconnected) (off : ∀ x ∈ F, ∀ i, ∀ s ≤ d i, x ≠ w i s)
    (minor : ∀ x ∈ F, ¬PrismMajor G d w x)
    (sp : ∃ i j s t, Spread d (fun i s => ∃ x ∈ F, G.Adj x (w i s)) i j s t)
    (no : ∀ f n, InducedSeq G f n → (∀ l ≤ n, f l ∈ F) → ¬EdgeJump G d w f n) :
    ∃ f n, InducedSeq G f n ∧ (∀ l ≤ n, f l ∈ F) ∧ (TriangleJump G d w f n ∨
      ∃ k, RungJump G d w k f n ∨ RungJump G d (fun i s => w i (d i - s)) k f n) := by
  obtain ⟨f, n, line, inF, e | e | e | e⟩ := h.jump hG conn off minor sp
  · exact (no f n line inF e).elim
  · exact ⟨f, n, line, inF, .inl e⟩
  · obtain ⟨k, q⟩ := e.rung
    exact ⟨f, n, line, inF, .inr ⟨k, .inl q⟩⟩
  · obtain ⟨k, q⟩ := e.rung
    exact ⟨f, n, line, inF, .inr ⟨k, .inr q⟩⟩

/- **Jumps without tetrahedron line graphs.** In a Berge graph with `¬HasTetraLine G`, a connected
set outside a prism with spread attachments and no major vertex contains a triangle jump or a jump
onto a rung, possibly with the rungs reversed. -/
theorem Prism.jump' (hG : IsBerge G) (nt : ¬HasTetraLine G) (h : Prism G d w) {F : Set V}
    (conn : (G.induce F).Preconnected) (off : ∀ x ∈ F, ∀ i, ∀ s ≤ d i, x ≠ w i s)
    (minor : ∀ x ∈ F, ¬PrismMajor G d w x)
    (sp : ∃ i j s t, Spread d (fun i s => ∃ x ∈ F, G.Adj x (w i s)) i j s t) :
    ∃ f n, InducedSeq G f n ∧ (∀ l ≤ n, f l ∈ F) ∧ (TriangleJump G d w f n ∨
      ∃ k, RungJump G d w k f n ∨ RungJump G d (fun i s => w i (d i - s)) k f n) :=
  h.jump_of_no_edgeJump hG conn off minor sp fun _ n line inF e =>
    nt (h.tetra_of_edgeJump hG line (fun l ln => off _ (inF l ln)) e
      (minor _ (inF 0 (Nat.zero_le n)))).1

/- **Jumps at a prism with long rungs.** Let every rung of a prism have at least two edges, in a
Berge graph that contains no nondegenerate line graph of a subdivided tetrahedron. Let a connected
set outside the prism contain no major vertex and have two spread attachments. Then the conclusion
of `Prism.jump'` holds. -/
theorem Prism.jump_of_long (hG : IsBerge G) (np : ¬HasProperTetraLine G) (h : Prism G d w)
    (long : ∀ i, 2 ≤ d i) {F : Set V} (conn : (G.induce F).Preconnected)
    (off : ∀ x ∈ F, ∀ i, ∀ s ≤ d i, x ≠ w i s) (minor : ∀ x ∈ F, ¬PrismMajor G d w x)
    (sp : ∃ i j s t, Spread d (fun i s => ∃ x ∈ F, G.Adj x (w i s)) i j s t) :
    ∃ f n, InducedSeq G f n ∧ (∀ l ≤ n, f l ∈ F) ∧ (TriangleJump G d w f n ∨
      ∃ k, RungJump G d w k f n ∨ RungJump G d (fun i s => w i (d i - s)) k f n) :=
  h.jump_of_no_edgeJump hG conn off minor sp fun _ n line inF e => by
    rcases (h.tetra_of_edgeJump hG line (fun l ln => off _ (inF l ln)) e
      (minor _ (inF 0 (Nat.zero_le n)))).2 with k | ⟨i, _, -, i1, -⟩
    · exact np k
    · have := long i
      omega

/-- In a Berge graph, let a single vertex `v` form a jump onto rung `k` of a prism. Let `J` be a
connected set outside the prism that has neighbours on it only on another rung `i`, and one of them
other than the first end of `i`. Then `v` has no neighbour in `J`. -/
private theorem Prism.wrong_rung (hG : IsBerge G) (h : Prism G d w) {i k : Fin 3} (ik : k ≠ i)
    {v : V} {J : Set V} (conn : (G.induce J).Preconnected)
    (offJ : ∀ x ∈ J, ∀ r, ∀ s ≤ d r, x ≠ w r s)
    (noJ : ∀ x ∈ J, ∀ r, r ≠ i → ∀ s ≤ d r, ¬G.Adj x (w r s)) {s : ℕ} (s0 : 0 < s) (si : s ≤ d i)
    (hs : ∃ x ∈ J, G.Adj x (w i s)) (vJ : ∃ x ∈ J, G.Adj v x)
    (jump : RungJump G d w k (fun _ => v) 0) : False := by
  obtain ⟨j, kj, ij⟩ := Prism.other_index k i ik
  obtain ⟨z, zk, z0, vz⟩ := jump.reach
  obtain ⟨x, hx, xs⟩ := hs
  have ends (r : Fin 3) (rk : r ≠ k) : ¬G.Adj v (w r (d r)) := fun e => by
    rcases jump.only 0 le_rfl r _ le_rfl e with a | a
    · exact rk a.1
    · have := h.pos r
      omega
  have r := h.flip.link hG ik kj ij (a := d k - z) (b := d i - s) (c := d k + 1) (J := J) (v := v)
    (by omega) (by omega) (by omega)
    (preconnected_union conn ((h.flip.seq i).segment_preconnected (Nat.zero_le _) (by omega)) hx
      ⟨d i - s, by omega, le_rfl, rfl⟩ (by
        change G.Adj x (w i (d i - (d i - s)))
        rw [Nat.sub_sub_self si]; exact xs))
    (fun x hx t tk _ => ⟨offJ x hx k _ (by omega), noJ x hx k ik _ (by omega)⟩)
    (fun x hx t tj => ⟨offJ x hx j _ (by omega), noJ x hx j ij.symm _ (by omega)⟩)
    ⟨d k - z, le_rfl, by rw [Nat.sub_sub_self zk]; exact vz⟩ (Or.inl vJ)
    (Or.inl ⟨d j, le_rfl, by rw [Nat.sub_self]; exact jump.start j kj.symm⟩)
  rcases r with r | r | r
  exacts [ends i ik.symm r.2, ends j kj.symm r.2, ends i ik.symm r.1]

/-- **Contact inside a rung** (10.3 of the reference). Assume a Berge graph contains no
nondegenerate line graph of a subdivided tetrahedron. A connected set outside a prism containing no
major vertex, with a neighbour inside rung `i` and another on a different rung, contains an induced
path jumping onto `i`, possibly after reversing the rungs.

Source: [M. Chudnovsky, N. Robertson, P. Seymour and R. Thomas, *The strong perfect graph theorem*
(10.3)][chudnovsky2006strong]. -/
theorem Prism.inner_jump (hG : IsBerge G) (np : ¬HasProperTetraLine G) (h : Prism G d w) {F : Set V}
    (conn : (G.induce F).Preconnected) (off : ∀ x ∈ F, ∀ i, ∀ s ≤ d i, x ≠ w i s)
    (minor : ∀ x ∈ F, ¬PrismMajor G d w x) {i : Fin 3} {s : ℕ} (s0 : 0 < s) (si : s < d i)
    (x₁ : ∃ x ∈ F, G.Adj x (w i s)) (x₂ : ∃ x ∈ F, ∃ j, j ≠ i ∧ ∃ t ≤ d j, G.Adj x (w j t)) :
    ∃ f n, InducedSeq G f n ∧ (∀ l ≤ n, f l ∈ F) ∧
      (RungJump G d w i f n ∨ RungJump G d (fun i s => w i (d i - s)) i f n) := by
  -- a shortest path in `F` from the other rungs to the inner vertex
  let other (x : V) : Prop := ∃ j, j ≠ i ∧ ∃ t ≤ d j, G.Adj x (w j t)
  have start : ∃ m g, InducedSeq G g m ∧ (∀ l ≤ m, g l ∈ F) ∧ other (g 0) ∧
      G.Adj (g m) (w i s) := by
    obtain ⟨x, hx, ex⟩ := x₁
    obtain ⟨y, hy, ey⟩ := x₂
    obtain ⟨g, m, line, g0, gm, inF⟩ := exists_inducedSeq_within conn hy hx
    exact ⟨m, g, line, fun l _ => inF l, by rw [g0]; exact ey, by rw [gm]; exact ex⟩
  obtain ⟨m, ⟨g, line, inF, oth, inn⟩, low⟩ := exists_least_index start
  have first (l : ℕ) (lm : l ≤ m) (o : other (g l)) : l = 0 := by
    by_contra l0
    exact low (m - l) (by omega) ⟨_, line.segment lm le_rfl, fun a al => inF _ (by omega), o, by
      rw [Nat.add_sub_cancel' lm]; exact inn⟩
  obtain ⟨j, ji, t, tj, et⟩ := oth
  have offg : ∀ x ∈ segSet g 0 m, ∀ i, ∀ s ≤ d i, x ≠ w i s := by
    rintro _ ⟨l, -, lm, rfl⟩
    exact off _ (inF l lm)
  have ming : ∀ x ∈ segSet g 0 m, ¬PrismMajor G d w x := by
    rintro _ ⟨l, -, lm, rfl⟩
    exact minor _ (inF l lm)
  have start : ∀ x ∈ segSet g 0 m, other x → x = g 0 := by
    rintro _ ⟨l, -, lm, rfl⟩ o
    rw [first l lm o]
  -- an edge jump would have to be a single vertex next to two short rungs, which is major
  have noEdge : ∀ f n, InducedSeq G f n → (∀ l ≤ n, f l ∈ segSet g 0 m) →
      ¬EdgeJump G d w f n := by
    intro f n linef ing e
    rcases (h.tetra_of_edgeJump hG linef (fun l ln => offg _ (ing l ln)) e
      (ming _ (ing 0 (Nat.zero_le n)))).2 with k | ⟨a, b, ab, a1, b1, see⟩
    · exact np k
    have ai : a ≠ i := by
      rintro rfl
      omega
    have bi : b ≠ i := by
      rintro rfl
      omega
    have e₀ := start _ (ing 0 (Nat.zero_le n)) ⟨a, ai, 0, Nat.zero_le _, (see 0 (Nat.zero_le _)).1⟩
    have e₁ := start _ (ing n le_rfl) ⟨b, bi, 0, Nat.zero_le _, (see 0 (Nat.zero_le _)).2⟩
    have n0 : n = 0 := (linef.inj (Nat.zero_le n) le_rfl (e₀.trans e₁.symm)).symm
    rw [n0] at see
    refine ming _ (ing 0 (Nat.zero_le n)) ⟨⟨a, b, ab, (see 0 (Nat.zero_le _)).1,
      (see 0 (Nat.zero_le _)).2⟩, ⟨a, b, ab, ?_, ?_⟩⟩
    · rw [a1]
      exact (see 1 le_rfl).1
    · rw [b1]
      exact (see 1 le_rfl).2
  obtain ⟨f, n, linef, ing, q⟩ := h.jump_of_no_edgeJump hG
    (line.segment_preconnected (Nat.zero_le m) le_rfl) offg ming
    ⟨i, j, s, t, ji.symm, si.le, tj, ⟨_, ⟨m, Nat.zero_le m, le_rfl, rfl⟩, inn⟩,
      ⟨_, ⟨0, le_rfl, Nat.zero_le m, rfl⟩, et⟩, by omega, by omega⟩ noEdge
  have inF' : ∀ l ≤ n, f l ∈ F := fun l ln => by
    obtain ⟨a, -, am, e⟩ := ing l ln
    rw [← e]; exact inF a am
  have zero (l : ℕ) (ln : l ≤ n) (o : other (f l)) : f l = g 0 := by
    obtain ⟨a, -, am, e⟩ := ing l ln
    rw [← e] at o ⊢
    rw [first a am o]
  have meet (o : other (f 0)) (o' : other (f n)) : n = 0 := by
    by_contra n0
    exact (linef 0 n (by omega) le_rfl).1 ((zero 0 (Nat.zero_le n) o).trans (zero n le_rfl o').symm)
  -- a jump onto another rung starts and ends at the first vertex of the path
  have wrong {w' : Fin 3 → ℕ → V} (h' : Prism G d w') {s' : ℕ} (s1 : 0 < s') (s2 : s' < d i)
      (inn' : G.Adj (g m) (w' i s')) (offw : ∀ x ∈ segSet g 0 m, ∀ i, ∀ s ≤ d i, x ≠ w' i s)
      (out : ∀ x, ∀ j, j ≠ i → ∀ t ≤ d j, G.Adj x (w' j t) → other x) {k : Fin 3} (ki : k ≠ i)
      (jump : RungJump G d w' k f n) : False := by
    obtain ⟨r, kr, ir⟩ := Prism.other_index k i ki
    obtain ⟨z, zk, z0, ez⟩ := jump.reach
    have n0 := meet (out _ r ir.symm 0 (Nat.zero_le _) (jump.start r kr.symm)) (out _ k ki z zk ez)
    subst n0
    have f0 := zero 0 le_rfl (out _ r ir.symm 0 (Nat.zero_le _) (jump.start r kr.symm))
    have m0 : 0 < m := by
      by_contra q
      obtain rfl : m = 0 := by omega
      rcases jump.only 0 le_rfl i s' s2.le (by rw [f0]; exact inn') with a | a
      exacts [ki a.1.symm, by omega]
    refine h'.wrong_rung hG ki (v := f 0) (J := segSet g 1 m)
      (line.segment_preconnected m0 le_rfl) ?_ ?_ s1 s2.le ⟨_, ⟨m, m0, le_rfl, rfl⟩, inn'⟩
      ⟨_, ⟨1, le_rfl, m0, rfl⟩, by rw [f0]; exact line.adj_succ m0⟩ ⟨jump.start, jump.reach,
        fun l l0 r z zr e => jump.only l l0 r z zr (by
          obtain rfl : l = 0 := by omega
          exact e)⟩
    · rintro _ ⟨l, l1, lm, rfl⟩
      exact offw _ ⟨l, by omega, lm, rfl⟩
    · rintro _ ⟨l, l1, lm, rfl⟩ r ri t tr e
      have := first l lm (out _ r ri t tr e)
      omega
  rcases q with ⟨n0, P, ⟨a, b, ab, pa, pb⟩, see⟩ | ⟨k, q | q⟩
  · exfalso
    obtain ⟨r, ri, pr⟩ : ∃ r, r ≠ i ∧ P r := by
      by_cases ai : a = i
      · exact ⟨b, fun bi => ab (ai.trans bi.symm), pb⟩
      · exact ⟨a, ai, pa⟩
    have := meet ⟨r, ri, 0, Nat.zero_le _,
      (see 0 (Nat.zero_le n) r 0 (Nat.zero_le _)).mpr ⟨pr, .inl ⟨rfl, rfl⟩⟩⟩
      ⟨r, ri, d r, le_rfl, (see n le_rfl r _ le_rfl).mpr ⟨pr, .inr ⟨rfl, rfl⟩⟩⟩
    omega
  · by_cases ki : k = i
    · subst ki
      exact ⟨f, n, linef, inF', .inl q⟩
    · exact (wrong h s0 si inn offg (fun x j ji t tj e => ⟨j, ji, t, tj, e⟩) ki q).elim
  · by_cases ki : k = i
    · subst ki
      exact ⟨f, n, linef, inF', .inr q⟩
    · exact (wrong h.flip (s' := d i - s) (by omega) (by omega)
        (by rw [Nat.sub_sub_self si.le]; exact inn) (fun x hx r t tr => offg x hx r _ (by omega))
        (fun x j ji t tj e => ⟨j, ji, _, Nat.sub_le _ _, e⟩) ki q).elim

/-- In a Berge graph, a vertex without neighbours on a rung of odd length is not major: it would
close this rung to an odd hole. -/
private theorem Prism.not_major_of_avoid (hG : IsBerge G) (h : Prism G d w) {k : Fin 3}
    (odd : Odd (d k)) {x : V} (off : ∀ s ≤ d k, x ≠ w k s) (none : ∀ s ≤ d k, ¬G.Adj x (w k s)) :
    ¬PrismMajor G d w x := by
  rintro ⟨⟨i, -, -, ei, -⟩, i', j', ij', ei', ej'⟩
  have ik : i ≠ k := fun e => none 0 (Nat.zero_le _) (e ▸ ei)
  have ik' : i' ≠ k := fun e => none (d k) le_rfl (e ▸ ei')
  have jk' : j' ≠ k := fun e => none (d k) le_rfl (e ▸ ej')
  obtain ⟨l, li, lk, el⟩ : ∃ l, i ≠ l ∧ l ≠ k ∧ G.Adj x (w l (d l)) := by
    by_cases e : i = i'
    · exact ⟨j', e ▸ ij', jk', ej'⟩
    · exact ⟨i', e, ik', ei'⟩
  have pi := h.pos i
  have pl := h.pos l
  have pk := h.pos k
  have il := h.apart i l li 0 (Nat.zero_le _) (d l) le_rfl
  refine Nat.not_even_iff_odd.mpr odd (hG.chain_three (h.seq k) (p := w i 0) (r := w l (d l))
    (q := x) (fun s hs => ?_) (fun s hs => ⟨(off s hs).symm, fun e => none s hs e.symm⟩)
    (fun s hs => ?_) ei.symm el ⟨il.1, fun e => ?_⟩)
  · have := h.apart k i ik.symm s hs 0 (Nat.zero_le _)
    exact ⟨this.1, this.2.trans (by omega)⟩
  · have := h.apart k l lk.symm s hs (d l) le_rfl
    exact ⟨this.1, this.2.trans (by omega)⟩
  · have := il.2.mp e
    omega

/-- In a Berge graph without nondegenerate line graphs of bipartite subdivisions of `K₄`, let a
connected set `F` outside a prism contain no major vertex and have neighbours on the prism that are
not local, but none on the rung `k`. Two outcomes of 10.1 remain. Either `F` has a vertex adjacent
to the first ends of the other two rungs and a second one adjacent to their last ends, or both of
these rungs are single edges and for each of them `F` contains a common neighbour of its two ends.
In the second case the graph contains the line graph of some bipartite subdivision of `K₄`. -/
private theorem Prism.avoid_cases (hG : IsBerge G) (np : ¬HasProperTetraLine G) (h : Prism G d w)
    {F : Set V} (conn : (G.induce F).Preconnected) (off : ∀ x ∈ F, ∀ i, ∀ s ≤ d i, x ≠ w i s)
    (minor : ∀ x ∈ F, ¬PrismMajor G d w x) {k : Fin 3}
    (none : ∀ x ∈ F, ∀ s ≤ d k, ¬G.Adj x (w k s))
    (sp : ∃ i j s t, Spread d (fun i s => ∃ x ∈ F, G.Adj x (w i s)) i j s t) :
    (∃ x ∈ F, ∃ y ∈ F, x ≠ y ∧ ∀ r, r ≠ k → G.Adj x (w r 0) ∧ G.Adj y (w r (d r))) ∨
      HasTetraLine G ∧ ∀ r, r ≠ k → d r = 1 ∧ ∃ x ∈ F, G.Adj x (w r 0) ∧ G.Adj x (w r 1) := by
  by_cases edge : ∃ f n, InducedSeq G f n ∧ (∀ l ≤ n, f l ∈ F) ∧ EdgeJump G d w f n
  · obtain ⟨f, n, line, inF, e⟩ := edge
    have f0 := inF 0 (Nat.zero_le n)
    have fn := inF n le_rfl
    obtain ⟨tetra, proper⟩ := h.tetra_of_edgeJump hG line (fun l ln => off _ (inF l ln)) e
      (minor _ f0)
    obtain ⟨i, j, ij, di, dj, see⟩ := proper.resolve_left np
    have zero := see 0 zero_le_one
    have one := see 1 le_rfl
    have ik : i ≠ k := fun e => none _ f0 0 (Nat.zero_le _) (e ▸ zero.1)
    have jk : j ≠ k := fun e => none _ fn 0 (Nat.zero_le _) (e ▸ zero.2)
    refine .inr ⟨tetra, fun r rk => ?_⟩
    rcases Prism.index_cases i j k ij ik jk r with rfl | rfl | rfl
    exacts [⟨di, _, f0, zero.1, one.1⟩, ⟨dj, _, fn, zero.2, one.2⟩, (rk rfl).elim]
  · obtain ⟨f, n, line, inF, q⟩ := h.jump_of_no_edgeJump hG conn off minor sp
      fun f n line inF e => edge ⟨f, n, line, inF, e⟩
    have f0 := inF 0 (Nat.zero_le n)
    have fn := inF n le_rfl
    rcases q with ⟨n0, P, ⟨i, j, ij, pi, pj⟩, see⟩ | ⟨l, q | q⟩
    · have no (r : Fin 3) (pr : P r) : r ≠ k := by
        rintro rfl
        exact none _ f0 0 (Nat.zero_le _)
          ((see 0 (Nat.zero_le n) r 0 (Nat.zero_le _)).mpr ⟨pr, Or.inl ⟨rfl, rfl⟩⟩)
      refine .inl ⟨f 0, f0, f n, fn, (line 0 n n0 le_rfl).1, fun r rk => ?_⟩
      have pr : P r := by
        rcases Prism.index_cases i j k ij (no i pi) (no j pj) r with rfl | rfl | rfl
        exacts [pi, pj, (rk rfl).elim]
      exact ⟨(see 0 (Nat.zero_le n) r 0 (Nat.zero_le _)).mpr ⟨pr, Or.inl ⟨rfl, rfl⟩⟩,
        (see n le_rfl r _ le_rfl).mpr ⟨pr, Or.inr ⟨rfl, rfl⟩⟩⟩
    · exfalso
      by_cases lk : l = k
      · subst lk
        obtain ⟨z, zk, -, e⟩ := q.reach
        exact none _ fn z zk e
      · exact none _ f0 0 (Nat.zero_le _) (q.start k (Ne.symm lk))
    · exfalso
      by_cases lk : l = k
      · subst lk
        obtain ⟨z, zk, -, e⟩ := q.reach
        exact none _ fn _ (Nat.sub_le _ z) e
      · exact none _ f0 _ (Nat.sub_le _ 0) (q.start k (Ne.symm lk))

/-- **Avoiding one rung of a prism** (10.4 in the reference). Assume that a Berge graph contains no
nondegenerate line graph of a subdivided tetrahedron. Let a connected set `F` lie outside a prism,
and let it contain no major vertex if the rungs have even length. Suppose that the attachments of
`F` lie neither on one rung nor in one triangle (`Spread`), and that none of them lies on the rung
`k`. Then `F` has at least two vertices, and its attachments are the four ends of the other two
rungs.

Source: [M. Chudnovsky, N. Robertson, P. Seymour and R. Thomas, *The strong perfect graph theorem*
(10.4)][chudnovsky2006strong]. -/
theorem Prism.attachments_of_avoid (hG : IsBerge G) (np : ¬HasProperTetraLine G) (h : Prism G d w)
    {F : Set V} (conn : (G.induce F).Preconnected) (off : ∀ x ∈ F, ∀ i, ∀ s ≤ d i, x ≠ w i s)
    {k : Fin 3} (minor : Even (d k) → ∀ x ∈ F, ¬PrismMajor G d w x)
    (none : ∀ x ∈ F, ∀ s ≤ d k, ¬G.Adj x (w k s))
    (sp : ∃ i j s t, Spread d (fun i s => ∃ x ∈ F, G.Adj x (w i s)) i j s t) :
    F.Nontrivial ∧ ∀ r, ∀ s ≤ d r, (∃ x ∈ F, G.Adj x (w r s)) ↔ r ≠ k ∧ (s = 0 ∨ s = d r) := by
  have minor : ∀ x ∈ F, ¬PrismMajor G d w x := by
    rcases Nat.even_or_odd (d k) with even | odd
    · exact minor even
    · exact fun x hx => h.not_major_of_avoid hG odd (off x hx k) (none x hx)
  have ends (r : Fin 3) (rk : r ≠ k) :
      (∃ x ∈ F, G.Adj x (w r 0)) ∧ ∃ x ∈ F, G.Adj x (w r (d r)) := by
    rcases h.avoid_cases hG np conn off minor none sp with ⟨x, hx, y, hy, -, see⟩ | ⟨-, see⟩
    · exact ⟨⟨x, hx, (see r rk).1⟩, y, hy, (see r rk).2⟩
    · obtain ⟨one, x, hx, e₀, e₁⟩ := see r rk
      exact ⟨⟨x, hx, e₀⟩, x, hx, by rw [one]; exact e₁⟩
  obtain ⟨i, j, s, t, ij, si, tj, ei, ej, -, -⟩ := sp
  refine ⟨?_, fun r z zr => ⟨fun e => ⟨?_, ?_⟩, ?_⟩⟩
  · -- a single vertex would be major
    by_contra one
    rw [Set.not_nontrivial_iff] at one
    obtain ⟨x, hx, ei⟩ := ei
    obtain ⟨y, hy, ej⟩ := ej
    have ik : i ≠ k := fun e => none x hx s (e ▸ si) (e ▸ ei)
    have jk : j ≠ k := fun e => none y hy t (e ▸ tj) (e ▸ ej)
    have all (r : Fin 3) (rk : r ≠ k) : G.Adj x (w r 0) ∧ G.Adj x (w r (d r)) := by
      obtain ⟨⟨y, hy, e⟩, z, hz, e'⟩ := ends r rk
      exact ⟨one hy hx ▸ e, one hz hx ▸ e'⟩
    exact minor x hx ⟨⟨i, j, ij, (all i ik).1, (all j jk).1⟩, i, j, ij, (all i ik).2, (all j jk).2⟩
  · rintro rfl
    obtain ⟨x, hx, e⟩ := e
    exact none x hx z zr e
  · -- an inner attachment gives a path that reaches an end of the avoided rung
    by_contra! inner
    have other : ∃ x ∈ F, ∃ l, l ≠ r ∧ ∃ t ≤ d l, G.Adj x (w l t) := by
      by_cases ir : i = r
      · obtain ⟨y, hy, ej⟩ := ej
        exact ⟨y, hy, j, fun e => ij (ir.trans e.symm), t, tj, ej⟩
      · obtain ⟨x, hx, ei⟩ := ei
        exact ⟨x, hx, i, ir, s, si, ei⟩
    have kr : k ≠ r := by
      rintro rfl
      obtain ⟨x, hx, e⟩ := e
      exact none x hx z zr e
    obtain ⟨f, n, -, inF, q | q⟩ := h.inner_jump hG np conn off minor (Nat.pos_of_ne_zero inner.1)
      (lt_of_le_of_ne zr inner.2) e other
    · exact none _ (inF 0 (Nat.zero_le n)) 0 (Nat.zero_le _) (q.start k kr)
    · exact none _ (inF 0 (Nat.zero_le n)) _ (Nat.sub_le _ 0) (q.start k kr)
  · rintro ⟨rk, rfl | rfl⟩
    exacts [(ends r rk).1, (ends r rk).2]

/- **Avoiding one rung of a prism, without line graphs of subdivided tetrahedra.** Under this
stronger hypothesis a connected set as in `Prism.attachments_of_avoid` contains two different
vertices, one adjacent to the first ends and the other to the last ends of the two other rungs. The
avoided rung has odd length here. -/
theorem Prism.ends_of_avoid (hG : IsBerge G) (nt : ¬HasTetraLine G) (h : Prism G d w)
    {k : Fin 3} (odd : Odd (d k)) {F : Set V} (conn : (G.induce F).Preconnected)
    (off : ∀ x ∈ F, ∀ i, ∀ s ≤ d i, x ≠ w i s) (none : ∀ x ∈ F, ∀ s ≤ d k, ¬G.Adj x (w k s))
    (sp : ∃ i j s t, Spread d (fun i s => ∃ x ∈ F, G.Adj x (w i s)) i j s t) :
    ∃ x ∈ F, ∃ y ∈ F, x ≠ y ∧ ∀ r, r ≠ k → G.Adj x (w r 0) ∧ G.Adj y (w r (d r)) :=
  (h.avoid_cases hG (fun p => nt p.tetraLine) conn off
    (fun x hx => h.not_major_of_avoid hG odd (off x hx k) (none x hx)) none sp).resolve_right
      fun q => nt q.1

end SimpleGraph.Berge
