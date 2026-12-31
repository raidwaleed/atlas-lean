/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.Berge.Configurations
public import MathlibExt.Combinatorics.SimpleGraph.Berge.InducedSeqLemmas
import Mathlib.Data.Fin.VecNotation

/-! # Triangles, odd paths and holes with few complete vertices in Berge graphs

This file proves the following results on a Berge graph. All but the first use the lemma of Roussel
and Rubio. The numbers are those of the reference.

* Let three disjoint connected sets have exactly three edges between them, which form a triangle. If
  a vertex has neighbours in all three sets, two corners of the triangle are adjacent to it (2.4,
  where the sets are paths).
* Let a finite set, connected in the complement, lie off a hole with at least five vertices, and let
  exactly two vertices of the hole be complete to it, two consecutive ones. Then one vertex of the
  set is adjacent to no further vertex of the hole (a hat), or two nonadjacent ones are adjacent to
  one further vertex each, namely the next one on either side (a leap; 2.10).
* If the graph contains no long prism, the lemma of Roussel and Rubio has no leap among its cases
  (13.6).
* Let two finite sets, each connected in the complement, be complete to each other. Take an induced
  path of positive even length outside them on which only the first vertex is complete to the one
  set and only the last vertex to the other. It has two edges, or one of the sets contains a leap
  (2.9). If the graph contains no long prism, it has two edges (13.7). The printed statements also
  describe antipaths for a path with two edges, and 2.9 draws a conclusion on balanced pairs; both
  are left out here.

## References

* [M. Chudnovsky, N. Robertson, P. Seymour and R. Thomas, *The strong perfect graph
  theorem*][chudnovsky2006strong]
-/

public section

namespace SimpleGraph

open Berge Berge.Internal

variable {V : Type*} {G : SimpleGraph V}

/-- **Three sets joined at a triangle.** In a Berge graph let three disjoint connected sets have
just three edges between them, forming a triangle. If a vertex has a neighbour in each set, then at
least two triangle vertices are neighbours of it.

This is 2.4 of the reference, with connected sets in place of paths.

Source: [M. Chudnovsky, N. Robertson, P. Seymour and R. Thomas, *The strong perfect graph theorem*
(2.4)][chudnovsky2006strong]. -/
theorem IsBerge.linked_triangle (hG : IsBerge G) {a : Fin 3 → V} {K : Fin 3 → Set V} {v : V}
    (mem : ∀ i, a i ∈ K i) (conn : ∀ i, (G.induce (K i)).Preconnected)
    (apart : ∀ i j, i ≠ j → ∀ x ∈ K i, ∀ y ∈ K j, x ≠ y ∧ (G.Adj x y ↔ x = a i ∧ y = a j))
    (sees : ∀ i, ∃ x ∈ K i, G.Adj v x) : ∃ i j, i ≠ j ∧ G.Adj v (a i) ∧ G.Adj v (a j) := by
  by_cases inside : ∃ i, v ∈ K i
  · -- a vertex of one of the sets is the triangle vertex of that set
    obtain ⟨i, vi⟩ := inside
    have other (j : Fin 3) (ij : i ≠ j) : G.Adj v (a j) := by
      obtain ⟨x, hx, e⟩ := sees j
      exact ((apart i j ij v vi x hx).2.mp e).2 ▸ e
    obtain ⟨j, k, ij, ik, jk⟩ : ∃ j k : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k := by
      clear other vi
      revert i
      decide
    exact ⟨j, k, jk, other j ij, other k ik⟩
  push Not at inside
  -- in each set, an induced path from the triangle, stopped at its first neighbour of `v`
  have short (i : Fin 3) : ∃ (w : ℕ → V) (L : ℕ), InducedSeq G w L ∧ w 0 = a i ∧ G.Adj v (w L) ∧
      (∀ s < L, ¬G.Adj v (w s)) ∧ ∀ s, w s ∈ K i :=
    exists_inducedSeq_first (conn i) (mem i) (sees i)
  choose w L line w0 wL before inK using short
  obtain ⟨i, j, ij, par⟩ : ∃ i j : Fin 3, i ≠ j ∧ L i % 2 = L j % 2 := by
    by_cases h₁ : L 0 % 2 = L 1 % 2
    · exact ⟨0, 1, by decide, h₁⟩
    by_cases h₂ : L 0 % 2 = L 2 % 2
    · exact ⟨0, 2, by decide, h₂⟩
    exact ⟨1, 2, by decide, by omega⟩
  -- the two paths of the same parity form one path, which `v` closes
  have both := (line i).reverse.join (line j) fun s hs t ht => by
    have := apart i j ij _ (inK i (L i - s)) _ (inK j t)
    refine ⟨this.1, this.2.trans ⟨fun e => ⟨?_, ?_⟩, fun e => ⟨?_, ?_⟩⟩⟩
    · have := (line i).inj (by omega) (Nat.zero_le _) (e.1.trans (w0 i).symm)
      omega
    · exact (line j).inj ht (Nat.zero_le _) (e.2.trans (w0 j).symm)
    · rw [e.1, Nat.sub_self, w0]
    · rw [e.2, w0]
  by_cases zero : L i = 0 ∧ L j = 0
  · refine ⟨i, j, ij, ?_, ?_⟩
    · have := wL i
      rwa [zero.1, w0] at this
    · have := wL j
      rwa [zero.2, w0] at this
  exfalso
  have := hG.even_of_close both (by omega) (z := v)
    (fun s hs => by
      by_cases h : s ≤ L i
      · rw [joinSeq_left h]
        exact fun e => inside i (e ▸ inK i _)
      · rw [joinSeq_right (by omega)]
        exact fun e => inside j (e ▸ inK j _))
    (fun s hs => by
      by_cases h : s ≤ L i
      · rw [joinSeq_left h, G.adj_comm]
        by_cases s0 : s = 0
        · subst s0
          exact iff_of_true (wL i) (Or.inl rfl)
        · exact iff_of_false (before i _ (by omega)) (by omega)
      · rw [joinSeq_right (by omega), G.adj_comm]
        by_cases e : s - (L i + 1) = L j
        · rw [e]
          exact iff_of_true (wL j) (Or.inr (by omega))
        · exact iff_of_false (before j _ (by omega)) (by omega))
  obtain ⟨k, hk⟩ := this
  omega

/- **Three named sets joined at a triangle.** This is `IsBerge.linked_triangle`, a statement on
Berge graphs, for connected sets `K`, `L` and `M` that contain the triangle vertices `a`, `b` and
`c`. -/
theorem IsBerge.linked_triangle_sets (hG : IsBerge G) {a b c v : V} {K L M : Set V} (aK : a ∈ K)
    (bL : b ∈ L) (cM : c ∈ M) (connK : (G.induce K).Preconnected)
    (connL : (G.induce L).Preconnected) (connM : (G.induce M).Preconnected)
    (KL : ∀ x ∈ K, ∀ y ∈ L, x ≠ y ∧ (G.Adj x y ↔ x = a ∧ y = b))
    (KM : ∀ x ∈ K, ∀ y ∈ M, x ≠ y ∧ (G.Adj x y ↔ x = a ∧ y = c))
    (LM : ∀ x ∈ L, ∀ y ∈ M, x ≠ y ∧ (G.Adj x y ↔ x = b ∧ y = c))
    (vK : ∃ x ∈ K, G.Adj v x) (vL : ∃ x ∈ L, G.Adj v x) (vM : ∃ x ∈ M, G.Adj v x) :
    G.Adj v a ∧ G.Adj v b ∨ G.Adj v a ∧ G.Adj v c ∨ G.Adj v b ∧ G.Adj v c := by
  have flip {S T : Set V} {p q : V} (h : ∀ x ∈ S, ∀ y ∈ T, x ≠ y ∧ (G.Adj x y ↔ x = p ∧ y = q)) :
      ∀ x ∈ T, ∀ y ∈ S, x ≠ y ∧ (G.Adj x y ↔ x = q ∧ y = p) := fun x hx y hy =>
    ⟨(h y hy x hx).1.symm, by rw [G.adj_comm, (h y hy x hx).2]; exact and_comm⟩
  obtain ⟨i, j, ij, e₁, e₂⟩ := hG.linked_triangle (a := ![a, b, c]) (K := ![K, L, M]) (v := v)
    (fun i => match i with
      | 0 => aK
      | 1 => bL
      | 2 => cM)
    (fun i => match i with
      | 0 => connK
      | 1 => connL
      | 2 => connM)
    (fun i j ij => match i, j with
      | 0, 0 | 1, 1 | 2, 2 => (ij rfl).elim
      | 0, 1 => KL
      | 0, 2 => KM
      | 1, 2 => LM
      | 1, 0 => flip KL
      | 2, 0 => flip KM
      | 2, 1 => flip LM)
    (fun i => match i with
      | 0 => vK
      | 1 => vL
      | 2 => vM)
  match i, j with
  | 0, 0 | 1, 1 | 2, 2 => exact (ij rfl).elim
  | 0, 1 => exact Or.inl ⟨e₁, e₂⟩
  | 1, 0 => exact Or.inl ⟨e₂, e₁⟩
  | 0, 2 => exact Or.inr (Or.inl ⟨e₁, e₂⟩)
  | 2, 0 => exact Or.inr (Or.inl ⟨e₂, e₁⟩)
  | 1, 2 => exact Or.inr (Or.inr ⟨e₁, e₂⟩)
  | 2, 1 => exact Or.inr (Or.inr ⟨e₂, e₁⟩)

/- Take an induced path with at least two edges and a disjoint induced square with the vertices
`a`, `b`, `b'` and `a'` in this order. If `a` and `b` are adjacent only to the first vertex of the
path, and `a'` and `b'` only to the last one, then the graph contains a long prism. -/
theorem Berge.Internal.hasLongPrism_of_path {p : ℕ → V} {A : ℕ} (hp : InducedSeq G p A)
    (two : 2 ≤ A)
    {a a' b b' : V} (ab : G.Adj a b) (ab' : G.Adj a' b') (aa : G.Adj a a') (bb : G.Adj b b')
    (nab : ¬G.Adj a b') (nba : ¬G.Adj b a')
    (sa : ∀ s ≤ A, p s ≠ a ∧ (G.Adj (p s) a ↔ s = 0))
    (sb : ∀ s ≤ A, p s ≠ b ∧ (G.Adj (p s) b ↔ s = 0))
    (sa' : ∀ s ≤ A, p s ≠ a' ∧ (G.Adj (p s) a' ↔ s = A))
    (sb' : ∀ s ≤ A, p s ≠ b' ∧ (G.Adj (p s) b' ↔ s = A)) : HasLongPrism G := by
  let pair (x y : V) (s : ℕ) : V := if s = 0 then x else y
  have line {x y : V} (e : G.Adj x y) : InducedSeq G (pair x y) 1 := by
    intro i j ij j1
    obtain rfl : i = 0 := by omega
    obtain rfl : j = 1 := by omega
    exact ⟨e.ne, iff_of_true e rfl⟩
  have long {x y : V} (hx : ∀ s ≤ A, p s ≠ x ∧ (G.Adj (p s) x ↔ s = 0))
      (hy : ∀ s ≤ A, p s ≠ y ∧ (G.Adj (p s) y ↔ s = A)) : ∀ s ≤ A, ∀ t ≤ 1, p s ≠ pair x y t ∧
        (G.Adj (p s) (pair x y t) ↔ s = 0 ∧ t = 0 ∨ s = A ∧ t = 1) := by
    intro s hs t ht
    by_cases t0 : t = 0
    · subst t0
      exact ⟨(hx s hs).1, (hx s hs).2.trans (by omega)⟩
    · obtain rfl : t = 1 := by omega
      exact ⟨(hy s hs).1, (hy s hs).2.trans (by omega)⟩
  have ne₁ : a ≠ b' := fun e => by
    have h := (sa A le_rfl).2.mp (by rw [e]; exact (sb' A le_rfl).2.mpr rfl)
    omega
  have ne₂ : a' ≠ b := fun e => by
    have h := (sa' 0 (Nat.zero_le _)).2.mp (by rw [e]; exact (sb 0 (Nat.zero_le _)).2.mpr rfl)
    omega
  have short : ∀ s ≤ 1, ∀ t ≤ 1, pair a a' s ≠ pair b b' t ∧
      (G.Adj (pair a a' s) (pair b b' t) ↔ s = 0 ∧ t = 0 ∨ s = 1 ∧ t = 1) := by
    intro s hs t ht
    by_cases s0 : s = 0 <;> by_cases t0 : t = 0
    · subst s0 t0
      exact ⟨ab.ne, iff_of_true ab (by omega)⟩
    · obtain rfl : t = 1 := by omega
      subst s0
      exact ⟨ne₁, iff_of_false nab (by omega)⟩
    · obtain rfl : s = 1 := by omega
      subst t0
      exact ⟨ne₂, iff_of_false (fun e => nba e.symm) (by omega)⟩
    · obtain rfl : s = 1 := by omega
      obtain rfl : t = 1 := by omega
      exact ⟨ab'.ne, iff_of_true ab' (by omega)⟩
  have flip {u v : ℕ → V} {M N : ℕ} (h : ∀ s ≤ M, ∀ t ≤ N, u s ≠ v t ∧
      (G.Adj (u s) (v t) ↔ s = 0 ∧ t = 0 ∨ s = M ∧ t = N)) : ∀ s ≤ N, ∀ t ≤ M, v s ≠ u t ∧
        (G.Adj (v s) (u t) ↔ s = 0 ∧ t = 0 ∨ s = N ∧ t = M) := fun s hs t ht =>
    ⟨(h t ht s hs).1.symm, by rw [G.adj_comm, (h t ht s hs).2]; omega⟩
  refine ⟨![A, 1, 1], ![p, pair a a', pair b b'], fun k => ?_, ⟨0, two⟩, fun k => ?_,
    fun i j ij => ?_⟩
  · match k with
    | 0 => exact Nat.lt_of_lt_of_le Nat.two_pos two
    | 1 => exact Nat.one_pos
    | 2 => exact Nat.one_pos
  · match k with
    | 0 => exact hp
    | 1 => exact line aa
    | 2 => exact line bb
  · match i, j with
    | 0, 0 => exact (ij rfl).elim
    | 1, 1 => exact (ij rfl).elim
    | 2, 2 => exact (ij rfl).elim
    | 0, 1 => exact long sa sa'
    | 0, 2 => exact long sb sb'
    | 1, 2 => exact short
    | 1, 0 => exact flip (long sa sa')
    | 2, 0 => exact flip (long sb sb')
    | 2, 1 => exact flip short

/-- **Odd paths without long prisms** (a form of 13.6 in the reference). In a Berge graph without
long prisms, let a finite set `X` be connected in the complement, and let an induced path of odd
length avoid `X` and have two ends that are adjacent to all of `X`. Then two successive vertices of
the path are adjacent to all of `X`, or the path has three edges, and its inner vertices are joined
by an antipath of odd length with inner vertices in `X`. The third case of the lemma of Roussel and
Rubio, a leap, would give a long prism.

Source: [M. Chudnovsky, N. Robertson, P. Seymour and R. Thomas, *The strong perfect graph theorem*
(13.6)][chudnovsky2006strong]. -/
theorem IsBerge.short_odd_seq (hG : IsBerge G) (np : ¬HasLongPrism G) {X : Set V} (fin : X.Finite)
    (conn : ((Gᶜ).induce X).Preconnected) {w : ℕ → V} {L : ℕ} (h : InducedSeq G w L) (odd : Odd L)
    (off : ∀ i ≤ L, w i ∉ X) (first : CompleteTo G X (w 0)) (last : CompleteTo G X (w L)) :
    (∃ i < L, CompleteTo G X (w i) ∧ CompleteTo G X (w (i + 1))) ∨
    (L = 3 ∧ ∃ (q : ℕ → V) (m : ℕ), InducedSeq Gᶜ q m ∧ Odd m ∧ q 0 = w 1 ∧ q m = w 2 ∧
      ∀ k, 0 < k → k < m → q k ∈ X) := by
  rcases hG.odd_seq_attachment fin conn h odd off first last with e | e | ⟨five, a, ha, b, hb, ab,
    sa, sb⟩
  · exact Or.inl e
  · exact Or.inr e
  -- the leap `a`, `b` completes the inner part of the path to a long prism
  have aw (i : ℕ) (hi : i ≤ L) : w i ≠ a := fun e => off i hi (by rw [e]; exact ha)
  have bw (i : ℕ) (hi : i ≤ L) : w i ≠ b := fun e => off i hi (by rw [e]; exact hb)
  refine (np (hasLongPrism_of_path (p := fun i => w (1 + i)) (A := L - 2) (a := a) (a' := w L)
    (b := w 0) (b' := b) (h.segment (s := 1) (t := L - 1) (by omega) (by omega)) (by omega)
    (first a ha) (last b hb).symm (last a ha) (first b hb).symm ab.2 (fun e => ?_)
    (fun s hs => ⟨aw _ (by omega), ?_⟩) (fun s hs => ⟨fun e => ?_, ?_⟩)
    (fun s hs => ⟨fun e => ?_, ?_⟩) fun s hs => ⟨bw _ (by omega), ?_⟩)).elim
  · have := (h.adj_iff (Nat.zero_le _) le_rfl).mp e
    omega
  · rw [G.adj_comm, sa _ (by omega)]
    omega
  · have := h.inj (by omega) (Nat.zero_le _) e
    omega
  · rw [h.adj_iff (by omega) (Nat.zero_le _)]
    omega
  · have := h.inj (by omega) le_rfl e
    omega
  · rw [h.adj_iff (by omega) le_rfl]
    omega
  · rw [G.adj_comm, sb _ (by omega)]
    omega

/-- A sequence of natural numbers that falls by at most one from each term to the next takes every
value from its first term down to a smaller last one. -/
private theorem exists_value {g : ℕ → ℕ} {M t : ℕ} (step : ∀ i < M, g i ≤ g (i + 1) + 1)
    (first : t ≤ g 0) (last : g M ≤ t) : ∃ i ≤ M, g i = t := by
  induction M with
  | zero => exact ⟨0, le_rfl, by omega⟩
  | succ M ih =>
    by_cases h : g M ≤ t
    · obtain ⟨i, hi, e⟩ := ih (fun i hi => step i (by omega)) h
      exact ⟨i, by omega, e⟩
    · exact ⟨M + 1, le_rfl, by have := step M (by omega); omega⟩

/-- The graph on the vertices of `S` without the edge from `x` to `y`. -/
private def cutEdge (G : SimpleGraph V) (S : Set V) (x y : V) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ u ∈ S ∧ v ∈ S ∧ ¬(u = x ∧ v = y) ∧ ¬(u = y ∧ v = x)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2.1, h.2.1, fun e => h.2.2.2.2 ⟨e.2, e.1⟩,
    fun e => h.2.2.2.1 ⟨e.2, e.1⟩⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

/-- **A single complete edge on a hole.** Let `X` be a finite set, connected in the complement, off
a hole with at least five vertices in a Berge graph. If `X` is complete to the two vertices `c 0`
and `c 1` of the hole and to no other, then some vertex of `X` is adjacent only to these two (a
hat), or `X` contains two nonadjacent vertices, one adjacent besides them only to `c 2`, and the
other only to the last vertex of the hole (a leap).

This is 2.10 of the reference.

Source: [M. Chudnovsky, N. Robertson, P. Seymour and R. Thomas, *The strong perfect graph theorem*
(2.10)][chudnovsky2006strong]. -/
theorem IsBerge.hat_or_leap (hG : IsBerge G) {X : Set V} (fin : X.Finite)
    (conn : ((Gᶜ).induce X).Preconnected) {c : ℕ → V} {n : ℕ} (h : InducedHole G c n) (five : 5 ≤ n)
    (off : ∀ i, c i ∉ X) (c0 : CompleteTo G X (c 0)) (c1 : CompleteTo G X (c 1))
    (only : ∀ i, 2 ≤ i → i < n → ¬CompleteTo G X (c i)) :
    (∃ x ∈ X, ∀ i, 2 ≤ i → i < n → ¬G.Adj x (c i)) ∨
    ∃ a ∈ X, ∃ b ∈ X, Gᶜ.Adj a b ∧ (∀ i, 2 ≤ i → i < n → (G.Adj a (c i) ↔ i = 2)) ∧
      ∀ i, 2 ≤ i → i < n → (G.Adj b (c i) ↔ i + 1 = n) := by
  by_cases hat : ∃ x ∈ X, ∀ i, 2 ≤ i → i < n → ¬G.Adj x (c i)
  · exact Or.inl hat
  right
  push Not at hat
  obtain ⟨k₀, hk₀⟩ := hG.even_hole h
  -- without the edge from `c 0` to `c 1`, the hole is a path with ends complete to `X`
  let S : Set V := X ∪ {v | ∃ i, c i = v}
  let H := cutEdge G S (c 0) (c 1)
  have inC (i : ℕ) : c i ∈ S := Or.inr ⟨i, rfl⟩
  have xc (x : V) (hx : x ∈ X) (i : ℕ) : x ≠ c i := fun e => off i (by rw [← e]; exact hx)
  have GH {u v : V} (e : G.Adj u v) (hu : u ∈ S) (hv : v ∈ S) (n1 : ¬(u = c 0 ∧ v = c 1))
      (n2 : ¬(u = c 1 ∧ v = c 0)) : H.Adj u v := ⟨e, hu, hv, n1, n2⟩
  have HG {u v : V} (e : H.Adj u v) : G.Adj u v := e.1
  have XH {x v : V} (hx : x ∈ X) (e : G.Adj x v) (hv : v ∈ S) : H.Adj x v :=
    GH e (Or.inl hx) hv (fun p => xc x hx 0 p.1) fun p => xc x hx 1 p.1
  have x0 (x : V) (hx : x ∈ X) : H.Adj x (c 0) := XH hx (c0 x hx) (inC 0)
  have x1 (x : V) (hx : x ∈ X) : H.Adj x (c 1) := XH hx (c1 x hx) (inC 1)
  have n01 : ¬H.Adj (c 0) (c 1) := fun e => e.2.2.2.1 ⟨rfl, rfl⟩
  have ne01 : c 0 ≠ c 1 := h.ne 0 1 Nat.one_pos (by omega)
  have low (i : ℕ) : ∃ p < n, c p = c i := ⟨i % n, Nat.mod_lt _ h.pos, h.mod i⟩
  -- on the path, neighbours have consecutive positions between `1` and `n`
  have pos (a b : ℕ) (an : a ≤ n) (b1 : 1 ≤ b) (e : H.Adj (c a) (c b)) : a ≤ b + 1 := by
    by_contra far
    have g : G.Adj (c b) (c a) := (HG e).symm
    by_cases an' : a = n
    · have ca : c a = c 0 := by rw [an', ← h.mod n, Nat.mod_self]
      rw [ca, h.adj_lt (by omega) (by omega)] at g
      obtain rfl : b = 1 := by omega
      exact e.2.2.2.1 ⟨ca, rfl⟩
    · have := (h.adj_lt (by omega) (by omega)).mp g
      omega
  have berge : IsBerge H := by
    intro k k5 ko
    constructor
    · refine ⟨fun f => ?_⟩
      obtain ⟨d, hd, -⟩ := exists_inducedHole (by omega) f
      have inS (i : ℕ) : d i ∈ S := (hd.adj_succ i).2.1
      by_cases both : (∃ i, d i = c 0) ∧ ∃ j, d j = c 1
      swap
      · exact Nat.not_even_iff_odd.mpr ko (hG.even_hole (hd.transfer fun i j => ⟨HG, fun e =>
          GH e (inS i) (inS j) (fun p => both ⟨⟨i, p.1⟩, j, p.2⟩)
            fun p => both ⟨⟨j, p.2⟩, i, p.1⟩⟩))
      obtain ⟨⟨i, hi⟩, j, hj⟩ := both
      obtain ⟨t, tk, dt⟩ := hd.exists_add i j
      rw [hj] at dt
      have hd' := hd.shift i
      have apart : t ≠ 0 ∧ t ≠ 1 ∧ t + 1 ≠ k := by
        have t0 : t ≠ 0 := by
          rintro rfl
          exact ne01 (hi.symm.trans dt)
        have := mt (hd'.adj 0 t (by omega) tk).mpr
          (show ¬H.Adj (d (i + 0)) (d (i + t)) by rw [dt]; exact fun e => n01 (by rwa [← hi]))
        omega
      -- of the two arcs between `c 0` and `c 1`, the odd one `u` misses `X`
      have main (u v : ℕ → V) (M N : ℕ) (hu : InducedSeq H u M) (hv : InducedSeq H v N)
          (Mo : Odd M) (M2 : 2 ≤ M) (N2 : 2 ≤ N) (u0 : u 0 = c 0) (v0 : v 0 = c 0) (uM : u M = c 1)
          (vN : v N = c 1) (ap : ∀ s t, 0 < s → s < M → 0 < t → t < N →
            u s ≠ v t ∧ ¬H.Adj (u s) (v t)) : False := by
        have uS (s : ℕ) (hs : s ≤ M) : u s ∈ S := by
          by_cases sM : s < M
          · exact (hu.adj_succ sM).2.1
          · have := (hu.adj_succ (i := s - 1) (by omega)).2.2.1
            rwa [show s - 1 + 1 = s by omega] at this
        have index (s : ℕ) (hs : s ≤ M) : ∃ g, 1 ≤ g ∧ g ≤ n ∧ c g = u s := by
          rcases uS s hs with hx | ⟨i, hi⟩
          · exfalso
            have e0 := x0 _ hx
            have e1 := x1 _ hx
            rw [← u0, hu.adj_iff hs (Nat.zero_le _)] at e0
            rw [← uM, hu.adj_iff hs le_rfl] at e1
            obtain ⟨z, hz⟩ := Mo
            omega
          · obtain ⟨p, pn, hp⟩ := low i
            by_cases p0 : p = 0
            · exact ⟨n, by omega, le_rfl, by rw [← h.mod n, Nat.mod_self, ← p0, hp, hi]⟩
            · exact ⟨p, by omega, pn.le, hp.trans hi⟩
        choose! g g1 gn cg using index
        have g0 : g 0 = n := by
          by_contra lt
          have a := g1 0 (Nat.zero_le _)
          have b := gn 0 (Nat.zero_le _)
          exact h.ne 0 (g 0) (by omega) (by omega) ((cg 0 (Nat.zero_le _)).trans u0).symm
        have gM : g M = 1 := by
          by_contra lt
          have a := g1 M le_rfl
          have b := gn M le_rfl
          have e := (cg M le_rfl).trans uM
          by_cases eq : g M = n
          · rw [eq, ← h.mod n, Nat.mod_self] at e
            exact ne01 e
          · exact h.ne 1 (g M) (by omega) (by omega) e.symm
        have cover (r : ℕ) (r2 : 2 ≤ r) (rn : r < n) : ∃ s, 0 < s ∧ s < M ∧ u s = c r := by
          obtain ⟨s, sM, e⟩ := exists_value (g := g) (M := M) (t := r) (fun s hs =>
            pos _ _ (gn s hs.le) (g1 (s + 1) hs) (by
              rw [cg s hs.le, cg (s + 1) hs]
              exact hu.adj_succ hs)) (by omega) (by omega)
          refine ⟨s, Nat.pos_of_ne_zero ?_, lt_of_le_of_ne sM ?_, by rw [← e, cg s sM]⟩
          · rintro rfl
            omega
          · rintro rfl
            omega
        rcases (hv.adj_succ (i := 0) (by omega)).2.2.1 with hx | ⟨i, hi⟩
        · obtain ⟨r, r2, rn, e⟩ := hat _ hx
          obtain ⟨s, s0, sM, us⟩ := cover r r2 rn
          exact (ap s 1 s0 sM Nat.one_pos (by omega)).2 (by rw [us]; exact (XH hx e (inC r)).symm)
        · obtain ⟨p, pn, hp⟩ := low i
          have e : c p = v 1 := hp.trans hi
          by_cases p0 : p = 0
          · have e0 : v 0 = v 1 := by rw [v0, ← e, p0]
            have := hv.inj (Nat.zero_le _) (by omega) e0
            omega
          by_cases p1 : p = 1
          · have e1 : v N = v 1 := by rw [vN, ← e, p1]
            have := hv.inj le_rfl (by omega) e1
            omega
          obtain ⟨s, s0, sM, us⟩ := cover p (by omega) pn
          exact (ap s 1 s0 sM Nat.one_pos (by omega)).1 (us.trans e)
      obtain ⟨a1, a2, ap⟩ := hd'.arcs (j := t) (by omega) (by omega)
      have ends : d (i + k) = c 0 := by rw [hd.periodic, hi]
      have endt : d (i + (k - (k - t))) = c 1 := by rw [show k - (k - t) = t by omega, dt]
      rcases Nat.even_or_odd t with te | ot
      · exact main _ _ _ _ a2 a1 (Nat.Odd.sub_even tk.le ko te) (by omega) (by omega) ends hi endt
          dt fun s r s0 sM r0 rN =>
            ⟨(ap r s r0 rN s0 sM).1.symm, fun e => (ap r s r0 rN s0 sM).2 e.symm⟩
      · exact main _ _ _ _ a1 a2 ot (by omega) (by omega) hi ends dt endt ap
    · refine ⟨fun f => ?_⟩
      obtain ⟨d, hd, -⟩ := exists_inducedHole (by omega) f
      have far (e : ℕ → V) (he : InducedHole Hᶜ e k) (i j : ℕ) (ij : i + 2 ≤ j) (jk : j < k)
          (n2 : ¬(i = 0 ∧ j + 1 = k)) : H.Adj (e i) (e j) := by
        by_contra no
        have := (he.adj i j (by omega) jk).mp ⟨he.ne i j (by omega) jk, no⟩
        omega
      have inS (i : ℕ) : d i ∈ S := (far _ (hd.shift i) 0 2 le_rfl (by omega) (by omega)).2.1
      by_cases both : (∃ i, d i = c 0) ∧ ∃ j, d j = c 1
      swap
      · refine Nat.not_even_iff_odd.mpr ko (hG.compl.even_hole (hd.transfer fun i j => ?_))
        rw [compl_adj, compl_adj]
        exact and_congr_right fun _ => not_congr ⟨HG, fun e =>
          GH e (inS i) (inS j) (fun p => both ⟨⟨i, p.1⟩, j, p.2⟩) fun p => both ⟨⟨j, p.2⟩, i, p.1⟩⟩
      obtain ⟨⟨i, hi⟩, j, hj⟩ := both
      obtain ⟨t, tk, dt⟩ := hd.exists_add i j
      rw [hj] at dt
      have hd' := hd.shift i
      have t1 : t = 1 ∨ t + 1 = k := by
        have t0 : t ≠ 0 := by
          rintro rfl
          exact ne01 (hi.symm.trans dt)
        have := (hd'.adj 0 t (by omega) tk).mp
          (show Hᶜ.Adj (d (i + 0)) (d (i + t)) by rw [dt]; exact hi ▸ ⟨ne01, n01⟩)
        omega
      -- the vertices next to `c 0` and `c 1` in the antihole would close a four-cycle on `c`
      have main (e : ℕ → V) (he : InducedHole Hᶜ e k) (e0 : e 0 = c 0) (e1 : e 1 = c 1) :
          False := by
        have a02 := far e he 0 2 le_rfl (by omega) (by omega)
        have a13 := far e he 1 (k - 1) (by omega) (by omega) (by omega)
        have a23 := far e he 2 (k - 1) (by omega) (by omega) (by omega)
        have b1 := ((he.adj 1 2 (by omega) (by omega)).mpr (Or.inl rfl)).2
        have b0 := ((he.adj 0 (k - 1) (by omega) (by omega)).mpr (Or.inr ⟨rfl, by omega⟩)).2
        rw [e0] at a02 b0
        rw [e1] at a13 b1
        rcases a02.2.2.1 with hx | ⟨p, hp⟩
        · exact b1 (x1 _ hx).symm
        rcases a13.2.2.1 with hx | ⟨r, hr⟩
        · exact b0 (x0 _ hx).symm
        obtain ⟨p, pn, hp'⟩ := low p
        obtain ⟨r, rn, hr'⟩ := low r
        rw [← hp, ← hp'] at a02 a23
        rw [← hr, ← hr'] at a13 a23
        have p1 : p ≠ 1 := by
          rintro rfl
          exact n01 a02
        have r0 : r ≠ 0 := by
          rintro rfl
          exact n01 a13.symm
        have q1 := (h.adj_lt (by omega) pn).mp (HG a02)
        have q2 := (h.adj_lt (by omega) rn).mp (HG a13)
        have q3 := (h.adj_lt pn rn).mp (HG a23)
        omega
      rcases t1 with rfl | t1
      · exact main _ hd' hi dt
      · refine main _ hd'.reverse ?_ ?_
        · rw [Nat.zero_mod, Nat.sub_zero, hd.periodic, hi]
        · rw [Nat.mod_eq_of_lt (show 1 < k by omega), show k - 1 = t by omega, dt]
  have conn' : ((Hᶜ).induce X).Preconnected := by
    have e : (Hᶜ).induce X = (Gᶜ).induce X := by
      ext ⟨x, hx⟩ ⟨y, hy⟩
      simp only [comap_adj, Function.Embedding.subtype_apply, compl_adj]
      exact and_congr_right fun _ => not_congr ⟨HG, fun e => XH hx e (Or.inl hy)⟩
    rw [e]
    exact conn
  have path : InducedSeq H (fun i => c (1 + i)) (n - 1) := by
    intro i j ij jn
    refine ⟨(h.shift 1).ne i j ij (by omega), fun e => ?_, fun e => ?_⟩
    · rcases ((h.shift 1).adj i j ij (by omega)).mp (HG e) with this | ⟨i0, j1⟩
      · exact this
      · exfalso
        subst i0
        have cj : c (1 + j) = c 0 := by rw [show 1 + j = 0 + n by omega, h.periodic]
        exact e.2.2.2.2 ⟨rfl, cj⟩
    · refine GH (((h.shift 1).adj i j ij (by omega)).mpr (Or.inl e)) (inC _) (inC _)
        (fun p => h.ne 0 (1 + i) (by omega) (by omega) p.1.symm) fun p => ?_
      by_cases i0 : i = 0
      · exact h.ne 0 (1 + j) (by omega) (by omega) p.2.symm
      · exact h.ne 1 (1 + i) (by omega) (by omega) p.1.symm
  have cn : c (1 + (n - 1)) = c 0 := by rw [show 1 + (n - 1) = 0 + n by omega, h.periodic]
  rcases berge.odd_seq_attachment fin conn' path ⟨k₀ - 1, by omega⟩ (fun i _ => off _) x1
    (show CompleteTo H X (c (1 + (n - 1))) by rw [cn]; exact x0) with
    ⟨i, hi, e1, e2⟩ | ⟨L3, -⟩ | ⟨-, a, ha, b, hb, ab, sa, sb⟩
  · exfalso
    by_cases i0 : i = 0
    · subst i0
      exact only 2 le_rfl (by omega) fun x hx => HG (e2 x hx)
    · exact only (1 + i) (by omega) (by omega) fun x hx => HG (e1 x hx)
  · omega
  · refine ⟨a, ha, b, hb, ⟨ab.1, fun e => ab.2 (XH ha e (Or.inl hb))⟩, fun i i2 iN => ?_,
      fun i i2 iN => ?_⟩
    · have := sa (i - 1) (by omega)
      rw [show 1 + (i - 1) = i by omega] at this
      refine ⟨fun e => ?_, fun e => HG (this.mpr (by omega))⟩
      have := this.mp (XH ha e (inC i))
      omega
    · have := sb (i - 1) (by omega)
      rw [show 1 + (i - 1) = i by omega] at this
      refine ⟨fun e => ?_, fun e => HG (this.mpr (by omega))⟩
      have := this.mp (XH hb e (inC i))
      omega

/-- The graph on the vertices of `S` with one more vertex `y`, whose neighbours are those of `N`. -/
private def addVertex (G : SimpleGraph V) (S N : Set V) (y : V) (out : y ∉ S) : SimpleGraph V where
  Adj u v := u ∈ S ∧ v ∈ S ∧ G.Adj u v ∨ u = y ∧ v ∈ S ∧ v ∈ N ∨ v = y ∧ u ∈ S ∧ u ∈ N
  symm := ⟨fun _ _ h => by
    rcases h with h | h | h
    · exact Or.inl ⟨h.2.1, h.1, h.2.2.symm⟩
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)⟩
  loopless := ⟨fun u h => by
    rcases h with h | h | h
    · exact h.2.2.ne rfl
    · exact out (h.1 ▸ h.2.1)
    · exact out (h.1 ▸ h.2.1)⟩

/-- An induced path that stays on another one runs along it, forwards or backwards. -/
private theorem Berge.InducedSeq.run {u w : ℕ → V} {M L : ℕ} (hu : InducedSeq G u M)
    (hw : InducedSeq G w L) {g : ℕ → ℕ} (gL : ∀ t ≤ M, g t ≤ L) (e : ∀ t ≤ M, w (g t) = u t) :
    (∀ t ≤ M, g t = g 0 + t) ∨ ∀ t ≤ M, g t + t = g 0 := by
  have step (t : ℕ) (ht : t < M) : g (t + 1) = g t + 1 ∨ g t = g (t + 1) + 1 := by
    have := hu.adj_succ ht
    rw [← e t (by omega), ← e (t + 1) ht, hw.adj_iff (gL _ (by omega)) (gL _ ht)] at this
    exact this
  have back (t : ℕ) (ht : t + 1 < M) : g (t + 1 + 1) ≠ g t := fun r => by
    have := hu.inj (i := t + 1 + 1) (j := t) (by omega) (by omega)
      (by rw [← e _ (by omega), ← e _ (by omega), r])
    omega
  by_cases M0 : M = 0
  · exact Or.inl fun t ht => by rw [show t = 0 by omega, Nat.add_zero]
  rcases step 0 (by omega) with up | down
  · left
    have all (t : ℕ) : t + 1 ≤ M → g t = g 0 + t ∧ g (t + 1) = g 0 + (t + 1) := by
      induction t with
      | zero => exact fun _ => ⟨rfl, up⟩
      | succ t ih =>
        intro ht
        have h := ih (by omega)
        have s := step (t + 1) (by omega)
        have b := back t (by omega)
        omega
    intro t ht
    by_cases t0 : t = 0
    · rw [t0, Nat.add_zero]
    · have := (all (t - 1) (by omega)).2
      rwa [show t - 1 + 1 = t by omega] at this
  · right
    have all (t : ℕ) : t + 1 ≤ M → g t + t = g 0 ∧ g (t + 1) + (t + 1) = g 0 := by
      induction t with
      | zero => exact fun _ => ⟨rfl, down.symm⟩
      | succ t ih =>
        intro ht
        have h := ih (by omega)
        have s := step (t + 1) (by omega)
        have b := back t (by omega)
        omega
    intro t ht
    by_cases t0 : t = 0
    · rw [t0, Nat.add_zero]
    · have := (all (t - 1) (by omega)).2
      rwa [show t - 1 + 1 = t by omega] at this

/-- **Even paths between two joined sets.** Let `X` and `Y` be finite sets in a Berge graph, each of
them connected in the complement, with every edge between them present. Take an induced path off
both with an even, positive number of edges, whose first vertex is the only one with all of `X` as
neighbours and whose last vertex is the only one with all of `Y` as neighbours. If the path has more
than two edges, then `X` or `Y` contains a leap: two nonadjacent vertices, both adjacent to the end
of the path that is adjacent to their whole set, one of which is adjacent besides only to the next
vertex, and the other only to the opposite end.

This is 2.9 of the reference, without what it adds on paths with two edges and on balanced pairs.

Source: [M. Chudnovsky, N. Robertson, P. Seymour and R. Thomas, *The strong perfect graph theorem*
(2.9)][chudnovsky2006strong]. -/
theorem IsBerge.even_seq_leap (hG : IsBerge G) {X Y : Set V} (finX : X.Finite) (finY : Y.Finite)
    (connX : ((Gᶜ).induce X).Preconnected) (connY : ((Gᶜ).induce Y).Preconnected)
    (join : ∀ x ∈ X, ∀ y ∈ Y, G.Adj x y) {w : ℕ → V} {L : ℕ} (h : InducedSeq G w L)
    (even : Even L) (pos : 0 < L) (offX : ∀ i ≤ L, w i ∉ X) (offY : ∀ i ≤ L, w i ∉ Y)
    (onlyX : ∀ i ≤ L, (CompleteTo G X (w i) ↔ i = 0))
    (onlyY : ∀ i ≤ L, (CompleteTo G Y (w i) ↔ i = L)) :
    L = 2 ∨
    (∃ a ∈ X, ∃ b ∈ X, Gᶜ.Adj a b ∧ (∀ i ≤ L, (G.Adj a (w i) ↔ i = 0 ∨ i = 1)) ∧
      ∀ i ≤ L, (G.Adj b (w i) ↔ i = 0 ∨ i = L)) ∨
    ∃ a ∈ Y, ∃ b ∈ Y, Gᶜ.Adj a b ∧ (∀ i ≤ L, (G.Adj a (w i) ↔ i = 0 ∨ i = L)) ∧
      ∀ i ≤ L, (G.Adj b (w i) ↔ i + 1 = L ∨ i = L) := by
  by_cases two : L = 2
  · exact Or.inl two
  right
  by_cases leapY : ∃ a ∈ Y, ∃ b ∈ Y, Gᶜ.Adj a b ∧ (∀ i ≤ L, (G.Adj a (w i) ↔ i = 0 ∨ i = L)) ∧
      ∀ i ≤ L, (G.Adj b (w i) ↔ i + 1 = L ∨ i = L)
  · exact Or.inr leapY
  left
  obtain ⟨k₀, hk₀⟩ := even
  have four : 4 ≤ L := by omega
  have missX (i : ℕ) (i0 : 0 < i) (iL : i ≤ L) : ∃ x ∈ X, Gᶜ.Adj (w i) x := by
    have := mt (onlyX i iL).mp (by omega)
    unfold CompleteTo at this
    push Not at this
    obtain ⟨x, hx, e⟩ := this
    exact ⟨x, hx, fun e' => offX i iL (by rw [e']; exact hx), fun e' => e e'.symm⟩
  have missY (i : ℕ) (iL : i < L) : ∃ z ∈ Y, Gᶜ.Adj (w i) z := by
    have := mt (onlyY i iL.le).mp (by omega)
    unfold CompleteTo at this
    push Not at this
    obtain ⟨z, hz, e⟩ := this
    exact ⟨z, hz, fun e' => offY i iL.le (by rw [e']; exact hz), fun e' => e e'.symm⟩
  obtain ⟨y, hy, -⟩ := missY 0 pos
  have sX (x : V) (hx : x ∈ X) : ∀ z ∈ Y, G.Adj z x := fun z hz => (join x hx z hz).symm
  have sL : ∀ z ∈ Y, G.Adj z (w L) := (onlyY L le_rfl).mpr rfl
  have s0 : ∀ x ∈ X, G.Adj x (w 0) := (onlyX 0 (Nat.zero_le _)).mpr rfl
  -- a path of two edges in the complement, closed by an odd antipath, is impossible
  have short (p : ℕ → V) (m : ℕ) (hp : InducedSeq Gᶜ p m) (odd : Odd m) (m2 : 2 ≤ m) (z : V)
      (za : Gᶜ.Adj (p 0) z) (zb : Gᶜ.Adj (p m) z) (nz : ∀ s, 0 < s → s < m → G.Adj (p s) z) :
      False := by
    obtain ⟨s, s0, sm, no⟩ := hG.exists_inner_not_adj hp odd m2 za zb
    exact no (nz s s0 sm)
  -- no odd antipath joins two successive vertices before `w L` through `X` and `w L`
  have noanti (q : ℕ → V) (M i : ℕ) (hq : InducedSeq Gᶜ q M) (Mo : Odd M) (M2 : 2 ≤ M)
      (iL : i + 1 < L) (q0 : q 0 = w i) (qM : q M = w (i + 1))
      (mid : ∀ s, 0 < s → s < M → q s ∈ X ∨ q s = w L) : False := by
    have e01 : G.Adj (w i) (w (i + 1)) := h.adj_succ (by omega)
    -- an antipath with the same ends through `Y`
    obtain ⟨r, m, hr, m2, r0, rm, inY⟩ := exists_inducedSeq_through connY e01.ne
      (fun e => e.2 e01) (missY i (by omega)) (missY (i + 1) iL)
    have rodd : Odd m := by
      have := hG.compl.even_add hq hr M2 m2 (r0.trans q0.symm) (rm.trans qM.symm)
        fun s t s0 sM t0 tm => by
          have hz := inY t t0 tm
          have e : G.Adj (q s) (r t) := by
            rcases mid s s0 sM with hx | hx
            · exact join _ hx _ hz
            · rw [hx]
              exact (sL _ hz).symm
          exact ⟨e.ne, fun e' => e'.2 e⟩
      obtain ⟨a, ha⟩ := this
      obtain ⟨b, hb⟩ := Mo
      exact ⟨a - b - 1, by omega⟩
    -- so `w L` is next to one of the two
    have last : i + 2 = L := by
      by_contra far
      refine short r m hr rodd m2 (w L) ?_ ?_ fun s s0 sm => sL _ (inY s s0 sm)
      · rw [r0]
        exact ⟨(h i L (by omega) le_rfl).1, fun e => by
          have := (h i L (by omega) le_rfl).2.mp e; omega⟩
      · rw [rm]
        exact ⟨(h (i + 1) L (by omega) le_rfl).1, fun e => by
          have := (h (i + 1) L (by omega) le_rfl).2.mp e; omega⟩
    -- an antipath with the same ends through `X`, which is odd and is closed by `w 0`
    obtain ⟨p, l, hp, l2, p0, pl, inX⟩ := exists_inducedSeq_through connX e01.ne
      (fun e => e.2 e01) (missX i (by omega) (by omega)) (missX (i + 1) (by omega) (by omega))
    have podd : Odd l := by
      have := hG.compl.even_add hp hr l2 m2 (r0.trans p0.symm) (rm.trans pl.symm)
        fun s t s0 sl t0 tm => ⟨(join _ (inX s s0 sl) _ (inY t t0 tm)).ne, fun e =>
          e.2 (join _ (inX s s0 sl) _ (inY t t0 tm))⟩
      obtain ⟨a, ha⟩ := this
      obtain ⟨b, hb⟩ := rodd
      exact ⟨a - b - 1, by omega⟩
    refine short p l hp podd l2 (w 0) ?_ ?_ fun s s0' sl => s0 _ (inX s s0' sl)
    · rw [p0]
      exact ⟨(h 0 i (by omega) (by omega)).1.symm, fun e => by
        have := (h 0 i (by omega) (by omega)).2.mp e.symm; omega⟩
    · rw [pl]
      exact ⟨(h 0 (i + 1) (by omega) (by omega)).1.symm, fun e => by
        have := (h 0 (i + 1) (by omega) (by omega)).2.mp e.symm; omega⟩
  -- the same in either direction
  have noanti' (q : ℕ → V) (M i j : ℕ) (hq : InducedSeq Gᶜ q M) (Mo : Odd M) (M2 : 2 ≤ M)
      (iL : i < L) (jL : j < L) (ij : G.Adj (w i) (w j)) (q0 : q 0 = w i) (qM : q M = w j)
      (mid : ∀ s, 0 < s → s < M → q s ∈ X ∨ q s = w L) : False := by
    rcases (h.adj_iff iL.le jL.le).mp ij with rfl | rfl
    · exact noanti q M i hq Mo M2 jL q0 qM mid
    · exact noanti _ M j hq.reverse Mo M2 iL (by rw [Nat.sub_zero, qM]) (by rw [Nat.sub_self, q0])
        fun s s0 sM => mid (M - s) (by omega) (by omega)
  -- replace `Y` by the single vertex `y`, adjacent to `X` and to `w L`
  let S : Set V := X ∪ {v | ∃ i ≤ L, w i = v}
  let N : Set V := X ∪ {w L}
  have out : y ∉ S := by
    rintro (hx | ⟨i, hi, e⟩)
    · exact (join y hx y hy).ne rfl
    · exact offY i hi (by rw [e]; exact hy)
  let H := addVertex G S N y out
  have inP (i : ℕ) (hi : i ≤ L) : w i ∈ S := Or.inr ⟨i, hi, rfl⟩
  have HG {u v : V} (hu : u ∈ S) (hv : v ∈ S) : H.Adj u v ↔ G.Adj u v := by
    refine ⟨fun e => ?_, fun e => Or.inl ⟨hu, hv, e⟩⟩
    rcases e with e | e | e
    · exact e.2.2
    · exact (out (e.1 ▸ hu)).elim
    · exact (out (e.1 ▸ hv)).elim
  have Hy {v : V} (hv : v ∈ S) : H.Adj y v ↔ v ∈ N := by
    refine ⟨fun e => ?_, fun e => Or.inr (Or.inl ⟨rfl, hv, e⟩)⟩
    rcases e with e | e | e
    · exact (out e.1).elim
    · exact e.2.2
    · exact (out (e.1 ▸ hv)).elim
  have HS {u v : V} (e : H.Adj u v) : u ∈ S ∨ u = y := by
    rcases e with e | e | e
    · exact Or.inl e.1
    · exact Or.inr e.1
    · exact Or.inl e.2.1
  have NY {v : V} (hv : v ∈ N) : CompleteTo G Y v := by
    rcases hv with hv | hv
    · exact sX v hv
    · have hv : v = w L := hv
      rw [hv]
      exact sL
  have nN {v : V} (hv : v ∈ S) (no : v ∉ N) : ∃ i < L, w i = v := by
    rcases hv with hv | ⟨i, hi, e⟩
    · exact (no (Or.inl hv)).elim
    · refine ⟨i, lt_of_le_of_ne hi ?_, e⟩
      rintro rfl
      exact no (Or.inr e.symm)
  have SY (v : V) (hv : v ∈ S) : v ∉ Y := by
    rcases hv with hv | ⟨i, hi, e⟩
    · exact fun hz => (join v hv v hz).ne rfl
    · exact fun hz => offY i hi (by rw [e]; exact hz)
  have noY (v : V) (hv : v ∈ S) (no : v ∉ N) : ¬CompleteTo G Y v := by
    obtain ⟨i, hi, e⟩ := nN hv no
    exact fun c => hi.ne ((onlyY i hi.le).mp (by rw [e]; exact c))
  have berge : IsBerge H := by
    intro k k5 ko
    constructor
    · refine ⟨fun f => ?_⟩
      obtain ⟨d, hd, -⟩ := exists_inducedHole (by omega) f
      by_cases ex : ∃ i, d i = y
      swap
      · push Not at ex
        have inS (i : ℕ) : d i ∈ S := (HS (hd.adj_succ i)).resolve_right (ex i)
        exact Nat.not_even_iff_odd.mpr ko (hG.even_hole (hd.transfer fun i j => HG (inS i) (inS j)))
      obtain ⟨e, he, e0⟩ : ∃ e, InducedHole H e k ∧ e 0 = y := by
        obtain ⟨i, hi⟩ := ex
        exact ⟨_, hd.shift i, hi⟩
      have inS (s : ℕ) (s0 : s % k ≠ 0) : e s ∈ S :=
        (HS (he.adj_succ s)).resolve_right fun q => s0 (by
          rw [he.eq_iff.mp (q.trans e0.symm), Nat.zero_mod])
      have lt (s : ℕ) (s0 : 0 < s) (sk : s < k) : s % k ≠ 0 := by
        rw [Nat.mod_eq_of_lt sk]
        omega
      have isN (s : ℕ) (s0 : 0 < s) (sk : s < k) : e s ∈ N ↔ s = 1 ∨ s + 1 = k := by
        rw [← Hy (inS s (lt s s0 sk)), ← e0, he.adj 0 s s0 sk]
        omega
      -- the hole without `y` is an odd path, and its ends see all of `Y`
      have path : InducedSeq G (fun s => e (1 + s)) (k - 2) := by
        intro s t st tk
        refine ⟨he.ne _ _ (by omega) (by omega), ?_⟩
        rw [← HG (inS _ (lt _ (by omega) (by omega))) (inS _ (lt _ (by omega) (by omega))),
          he.adj _ _ (by omega) (by omega)]
        omega
      have inner (s : ℕ) (s1 : 1 < s) (sk : s + 1 < k) : ¬CompleteTo G Y (e s) :=
        noY _ (inS s (lt s (by omega) (by omega))) fun q => by
          have := (isN s (by omega) (by omega)).mp q
          omega
      rcases hG.odd_seq_attachment finY connY path
        (by obtain ⟨z, hz⟩ := ko; exact ⟨z - 1, by omega⟩)
        (fun s hs => SY _ (inS _ (lt _ (by omega) (by omega))))
        (NY ((isN 1 (by omega) (by omega)).mpr (Or.inl rfl)))
        (NY ((isN (1 + (k - 2)) (by omega) (by omega)).mpr (Or.inr (by omega)))) with
        ⟨s, hs, c1, c2⟩ | ⟨k3, -⟩ | ⟨five, a, ha, b, hb, ab, sa, sb⟩
      · by_cases s0 : s = 0
        · exact inner (1 + (s + 1)) (by omega) (by omega) c2
        · exact inner (1 + s) (by omega) (by omega) c1
      swap
      · -- a leap in `Y`: the rest of the hole runs along the path from one end to the other
        obtain ⟨z₀, hz₀⟩ := id ko
        have idx (s : ℕ) (hs : s ≤ k - 4) : ∃ g < L, w g = e (2 + s) :=
          nN (inS _ (lt _ (by omega) (by omega))) fun q => by
            have := (isN (2 + s) (by omega) (by omega)).mp q
            omega
        choose! g gL eg using idx
        have line : InducedSeq G (fun s => e (2 + s)) (k - 4) := by
          intro s t st tk
          have := path (1 + s) (1 + t) (by omega) (by omega)
          dsimp only at this
          rw [show 1 + (1 + s) = 2 + s by omega, show 1 + (1 + t) = 2 + t by omega] at this
          exact ⟨this.1, this.2.trans (by omega)⟩
        have dir := line.run h (g := g) (fun s hs => (gL s hs).le) fun s hs => eg s hs
        have yw (y : V) (hy : y ∈ Y) (i : ℕ) (hi : i ≤ L) : y ≠ w i := fun e =>
          offY i hi (by rw [← e]; exact hy)
        have rest (s : ℕ) (s0 : 0 < s) (sk : s < k - 2) : e (1 + s) = w (g (s - 1)) := by
          rw [eg _ (by omega), show 2 + (s - 1) = 1 + s by omega]
        obtain ⟨r, leap, r0, rk, rm'⟩ := path.replace_ends (by omega) ab
          (fun s s0 sk => ⟨fun q => yw a ha _ (gL _ (by omega)).le (q.trans (rest s s0 sk)),
            (sa s sk.le).trans (by omega)⟩)
          fun s s0 sk => ⟨fun q => yw b hb _ (gL _ (by omega)).le (q.trans (rest s s0 sk)),
            (sb s sk.le).trans (by omega)⟩
        have rm (s : ℕ) (s0 : 0 < s) (sk : s < k - 2) : r s = w (g (s - 1)) :=
          (rm' s s0 sk).trans (rest s s0 sk)
        have odd : Odd (k - 2) := ⟨z₀ - 1, by omega⟩
        -- it comes next to `w L`, and it contains `w 0` or comes next to it
        obtain ⟨t₁, h₁, e₁⟩ : ∃ t ≤ k - 4, g t + 1 = L := by
          by_contra! none
          refine Nat.not_even_iff_odd.mpr odd (hG.even_of_close leap (by omega) (z := w L)
            (fun s hs => ?_) fun s hs => ?_)
          · by_cases s0 : s = 0
            · rw [s0, r0]; exact yw a ha _ le_rfl
            by_cases sk : s = k - 2
            · rw [sk, rk]; exact yw b hb _ le_rfl
            · rw [rm s (by omega) (by omega)]
              exact (h _ L (gL _ (by omega)) le_rfl).1
          · by_cases s0 : s = 0
            · rw [s0, r0]; exact iff_of_true (sL a ha) (Or.inl rfl)
            by_cases sk : s = k - 2
            · rw [sk, rk]; exact iff_of_true (sL b hb) (Or.inr rfl)
            · rw [rm s (by omega) (by omega), (h _ L (gL _ (by omega)) le_rfl).2]
              have := none (s - 1) (by omega)
              omega
        have low : (∃ t ≤ k - 4, g t = 0) ∨ ∃ t ≤ k - 4, g t = 1 := by
          by_contra! no
          have nc (s : ℕ) (s0 : 0 < s) (sk : s < k - 2) : ¬CompleteTo G X (r s) := fun c => by
            rw [rm s s0 sk] at c
            exact no.1 (s - 1) (by omega) ((onlyX _ (gL _ (by omega)).le).mp c)
          obtain ⟨s, s0', sk, q⟩ := hG.sees_interior finX connX leap odd (fun s hs => by
              by_cases s0 : s = 0
              · rw [s0, r0]; exact fun hx => (join a hx a ha).ne rfl
              by_cases sk : s = k - 2
              · rw [sk, rk]; exact fun hx => (join b hx b hb).ne rfl
              · rw [rm s (by omega) (by omega)]; exact offX _ (gL _ (by omega)).le)
            (by rw [r0]; exact fun x hx => join x hx a ha)
            (by rw [rk]; exact fun x hx => join x hx b hb)
            (fun s sk c => by
              by_cases s0 : s = 0
              · exact nc (s + 1) (by omega) (by omega) c.2
              · exact nc s (by omega) sk c.1) s0
          rw [rm s s0' sk, h.adj_iff (Nat.zero_le _) (gL _ (by omega)).le] at q
          have := no.2 (s - 1) (by omega)
          omega
        have g0 := gL 0 (Nat.zero_le _)
        have gM := gL (k - 4) le_rfl
        rcases dir with dir | dir
        · have d1 := dir t₁ h₁
          have dM := dir (k - 4) le_rfl
          have first : g 0 = 0 := by
            rcases low with ⟨t, ht, q⟩ | ⟨t, ht, q⟩ <;> have := dir t ht <;> omega
          clear low
          have kL : k - 2 = L + 1 := by omega
          have on (i : ℕ) (hi : i < L) : w i = e (1 + (i + 1)) := by
            have := eg i (by omega)
            rwa [dir i (by omega), first, Nat.zero_add, show 2 + i = 1 + (i + 1) by omega] at this
          refine leapY ⟨a, ha, b, hb, ab, fun i hi => ?_, fun i hi => ?_⟩
          · by_cases iL : i = L
            · rw [iL]; exact iff_of_true (sL a ha) (Or.inr rfl)
            · rw [on i (by omega), sa (i + 1) (by omega), kL]
              clear * - hi iL
              omega
          · by_cases iL : i = L
            · rw [iL]; exact iff_of_true (sL b hb) (Or.inr rfl)
            · rw [on i (by omega), sb (i + 1) (by omega), kL]
              clear * - hi iL
              omega
        · have d1 := dir t₁ h₁
          have dM := dir (k - 4) le_rfl
          have last : g (k - 4) = 0 := by
            rcases low with ⟨t, ht, q⟩ | ⟨t, ht, q⟩ <;> have := dir t ht <;> omega
          clear low
          have kL : k - 2 = L + 1 := by omega
          have on (i : ℕ) (hi : i < L) : w i = e (1 + (L - i)) := by
            have q := eg (L - 1 - i) (by omega)
            have d := dir (L - 1 - i) (by omega)
            rwa [show g (L - 1 - i) = i by omega, show 2 + (L - 1 - i) = 1 + (L - i) by omega] at q
          refine leapY ⟨b, hb, a, ha, ab.symm, fun i hi => ?_, fun i hi => ?_⟩
          · by_cases iL : i = L
            · rw [iL]; exact iff_of_true (sL b hb) (Or.inr rfl)
            · rw [on i (by omega), sb (L - i) (by omega), kL]
              clear * - hi iL
              omega
          · by_cases iL : i = L
            · rw [iL]; exact iff_of_true (sL a ha) (Or.inr rfl)
            · rw [on i (by omega), sa (L - i) (by omega), kL]
              clear * - hi iL
              omega
      -- a hole with five vertices is also an antihole
      obtain rfl : k = 5 := by omega
      obtain ⟨a, aL, ea⟩ := nN (inS 2 (by omega)) fun q => by
        have := (isN 2 (by omega) (by omega)).mp q
        omega
      obtain ⟨b, bL, eb⟩ := nN (inS 3 (by omega)) fun q => by
        have := (isN 3 (by omega) (by omega)).mp q
        omega
      have anti : InducedSeq Gᶜ (fun s => e (2 + 2 * s)) 3 := by
        intro s t st t3
        have p := he.eq_iff (i := 2 + 2 * s) (j := 2 + 2 * t)
        have q := he.adj_iff (i := 2 + 2 * s) (j := 2 + 2 * t)
        rw [HG (inS _ (by omega)) (inS _ (by omega))] at q
        have ne : e (2 + 2 * s) ≠ e (2 + 2 * t) := fun r => by
          have := p.mp r
          omega
        refine ⟨ne, fun r => ?_, fun r => ⟨ne, fun g => ?_⟩⟩
        · have no := mt q.mpr r.2
          by_contra ts
          obtain rfl | rfl : t = s + 2 ∨ t = s + 3 := by omega
          · omega
          · omega
        · have := q.mp g
          omega
      refine noanti' _ 3 a b anti ⟨1, rfl⟩ (by omega) aL bL ?_ ea.symm ?_ fun s s0 s3 => ?_
      · rw [ea, eb, ← HG (inS 2 (by omega)) (inS 3 (by omega))]
        exact he.adj_succ 2
      · exact ((he.eq_iff (i := 2 + 2 * 3) (j := 3)).mpr rfl).trans eb.symm
      · have : e (2 + 2 * s) ∈ N := by
          by_cases s1 : s = 1
          · rw [s1]
            exact (isN 4 (by omega) (by omega)).mpr (Or.inr rfl)
          · obtain rfl : s = 2 := by omega
            rw [show e (2 + 2 * 2) = e 1 from he.eq_iff.mpr rfl]
            exact (isN 1 (by omega) (by omega)).mpr (Or.inl rfl)
        exact this
    · refine ⟨fun f => ?_⟩
      obtain ⟨d, hd, -⟩ := exists_inducedHole (by omega) f
      have far (e : ℕ → V) (he : InducedHole Hᶜ e k) (i j : ℕ) (ij : i + 2 ≤ j) (jk : j < k)
          (n2 : ¬(i = 0 ∧ j + 1 = k)) : H.Adj (e i) (e j) := by
        by_contra no
        have := (he.adj i j (by omega) jk).mp ⟨he.ne i j (by omega) jk, no⟩
        omega
      have near (e : ℕ → V) (he : InducedHole Hᶜ e k) (i : ℕ) : e i ∈ S ∨ e i = y :=
        HS (far _ (he.shift i) 0 2 le_rfl (by omega) (by omega))
      by_cases ex : ∃ i, d i = y
      swap
      · push Not at ex
        have inS (i : ℕ) : d i ∈ S := (near d hd i).resolve_right (ex i)
        refine Nat.not_even_iff_odd.mpr ko (hG.compl.even_hole (hd.transfer fun i j => ?_))
        rw [compl_adj, compl_adj, HG (inS i) (inS j)]
      obtain ⟨e, he, e0⟩ : ∃ e, InducedHole Hᶜ e k ∧ e 0 = y := by
        obtain ⟨i, hi⟩ := ex
        exact ⟨_, hd.shift i, hi⟩
      have inS (s : ℕ) (s0 : 0 < s) (sk : s < k) : e s ∈ S :=
        (near e he s).resolve_right fun q => he.ne 0 s s0 sk (e0.trans q.symm)
      have isN (s : ℕ) (s0 : 0 < s) (sk : s < k) : e s ∈ N ↔ ¬(s = 1 ∨ s + 1 = k) := by
        have := he.adj 0 s s0 sk
        rw [compl_adj, e0, Hy (inS s s0 sk)] at this
        have ne : y ≠ e s := fun q => he.ne 0 s s0 sk (e0.trans q)
        constructor
        · intro q r
          exact (this.mpr (by omega)).2 q
        · intro q
          by_contra r
          have := this.mp ⟨ne, r⟩
          omega
      obtain ⟨a, aL, ea⟩ := nN (inS 1 (by omega) (by omega)) fun q =>
        (isN 1 (by omega) (by omega)).mp q (Or.inl rfl)
      obtain ⟨b, bL, eb⟩ := nN (inS (k - 1) (by omega) (by omega)) fun q =>
        (isN (k - 1) (by omega) (by omega)).mp q (Or.inr (by omega))
      have anti : InducedSeq Gᶜ (fun s => e (1 + s)) (k - 2) := by
        intro s t st tk
        have := he.adj (1 + s) (1 + t) (by omega) (by omega)
        rw [compl_adj, HG (inS _ (by omega) (by omega)) (inS _ (by omega) (by omega)),
          ← compl_adj] at this
        exact ⟨he.ne _ _ (by omega) (by omega), this.trans (by omega)⟩
      refine noanti' _ (k - 2) a b anti (by obtain ⟨z, hz⟩ := ko; exact ⟨z - 1, by omega⟩)
        (by omega) aL bL ?_ ea.symm ?_
        fun s s0 sk => (isN (1 + s) (by omega) (by omega)).mpr (by omega)
      · rw [ea, eb, ← HG (inS 1 (by omega) (by omega)) (inS (k - 1) (by omega) (by omega))]
        exact far e he 1 (k - 1) (by omega) (by omega) (by omega)
      · rw [show 1 + (k - 2) = k - 1 by omega, eb]
  -- in the new graph, the path followed by `y` is odd, and only its ends are complete to `X`
  have conn' : ((Hᶜ).induce X).Preconnected := by
    have e : (Hᶜ).induce X = (Gᶜ).induce X := by
      ext ⟨x, hx⟩ ⟨z, hz⟩
      simp only [comap_adj, Function.Embedding.subtype_apply, compl_adj]
      rw [HG (Or.inl hx) (Or.inl hz)]
    rw [e]
    exact connX
  have wy (i : ℕ) (hi : i ≤ L) : w i ≠ y := fun e => out (by rw [← e]; exact inP i hi)
  have path : InducedSeq H (joinSeq w L fun _ => y) (L + 1) := by
    refine InducedSeq.snoc (fun i j ij jL => ⟨(h i j ij jL).1, ?_⟩) wy fun i hi => ?_
    · rw [HG (inP i (by omega)) (inP j jL)]
      exact (h i j ij jL).2
    · rw [H.adj_comm, Hy (inP i hi)]
      refine ⟨fun q => ?_, fun q => Or.inr (by rw [q]; rfl)⟩
      rcases q with q | q
      · exact (offX i hi q).elim
      · exact h.inj hi le_rfl q
  have yX : y ∉ X := fun hx => (join y hx y hy).ne rfl
  have offJ (i : ℕ) (hi : i ≤ L + 1) : joinSeq w L (fun _ => y) i ∉ X := by
    by_cases iL : i ≤ L
    · rw [joinSeq_left iL]
      exact offX i iL
    · rw [joinSeq_right (by omega)]
      exact yX
  have firstJ : CompleteTo H X (joinSeq w L (fun _ => y) 0) := fun x hx => by
    rw [joinSeq_left (Nat.zero_le _), HG (Or.inl hx) (inP 0 (Nat.zero_le _))]
    exact s0 x hx
  have lastJ : CompleteTo H X (joinSeq w L (fun _ => y) (L + 1)) := fun x hx => by
    rw [joinSeq_right (Nat.lt_succ_self L), H.adj_comm, Hy (Or.inl hx)]
    exact Or.inl hx
  rcases berge.odd_seq_attachment finX conn' path ⟨k₀, by omega⟩ offJ firstJ lastJ with
    ⟨i, hi, e1, e2⟩ | ⟨L3, -⟩ | ⟨-, a, ha, b, hb, ab, sa, sb⟩
  · by_cases i0 : i = 0
    · subst i0
      rw [joinSeq_left (by omega)] at e2
      have := (onlyX (0 + 1) (by omega)).mp fun x hx =>
        (HG (Or.inl hx) (inP _ (by omega))).mp (e2 x hx)
      omega
    · rw [joinSeq_left (by omega)] at e1
      exact (i0 ((onlyX i (by omega)).mp fun x hx =>
        (HG (Or.inl hx) (inP _ (by omega))).mp (e1 x hx))).elim
  · omega
  · -- a leap in the new graph is one in `G`
    refine ⟨a, ha, b, hb, ⟨ab.1, fun e => ab.2 ((HG (Or.inl ha) (Or.inl hb)).mpr e)⟩,
      fun i hi => ?_, fun i hi => ?_⟩
    · have := sa i (by omega)
      rw [joinSeq_left hi, HG (Or.inl ha) (inP i hi)] at this
      rw [this]
      omega
    · have := sb i (by omega)
      rw [joinSeq_left hi, HG (Or.inl hb) (inP i hi)] at this
      rw [this]
      omega

/-- In a Berge graph let all edges between `X` and `Y` be present, let `Y` be finite and connected
in the complement, and let an induced path of even length at least four avoid both sets. Suppose
that its first vertex is complete to `X` and that only its last one is complete to `Y`. If the graph
contains no long prism, then `X` contains no leap for this path. -/
private theorem no_leap (hG : IsBerge G) (np : ¬HasLongPrism G) {X Y : Set V} (finY : Y.Finite)
    (connY : ((Gᶜ).induce Y).Preconnected) (join : ∀ x ∈ X, ∀ y ∈ Y, G.Adj x y) {w : ℕ → V} {L : ℕ}
    (h : InducedSeq G w L) (even : Even L) (four : 4 ≤ L) (offX : ∀ i ≤ L, w i ∉ X)
    (offY : ∀ i ≤ L, w i ∉ Y) (s0 : CompleteTo G X (w 0))
    (onlyY : ∀ i ≤ L, (CompleteTo G Y (w i) ↔ i = L)) {a b : V} (ha : a ∈ X) (hb : b ∈ X)
    (ab : Gᶜ.Adj a b) (ga : ∀ i ≤ L, (G.Adj a (w i) ↔ i = 0 ∨ i = 1))
    (gb : ∀ i ≤ L, (G.Adj b (w i) ↔ i = 0 ∨ i = L)) : False := by
  obtain ⟨k₀, hk₀⟩ := even
  have missY : ∃ z ∈ Y, Gᶜ.Adj (w 0) z := by
    have := mt (onlyY 0 (Nat.zero_le _)).mp (by omega)
    unfold CompleteTo at this
    push Not at this
    obtain ⟨z, hz, e⟩ := this
    exact ⟨z, hz, fun e' => offY 0 (Nat.zero_le _) (by rw [e']; exact hz), fun e' => e e'.symm⟩
  have sX (x : V) (hx : x ∈ X) : ∀ z ∈ Y, G.Adj z x := fun z hz => (join x hx z hz).symm
  have nab : ¬G.Adj a b := ab.2
  obtain ⟨u, line, u0, uw⟩ := h.replace_first (z := a) fun i i0 hi =>
    ⟨fun e => offX i hi (by rw [← e]; exact ha), (ga i hi).trans (by omega)⟩
  obtain ⟨v, full, vu, vL⟩ := line.exists_snoc (z := b) (fun i hi e => by
      by_cases i0 : i = 0
      · rw [i0, u0] at e
        exact ab.1 e
      · rw [uw i (by omega)] at e
        exact offX i hi (by rw [e]; exact hb)) fun i hi => by
      by_cases i0 : i = 0
      · rw [i0, u0]
        exact iff_of_false nab (by omega)
      · rw [uw i (by omega), G.adj_comm, gb i hi]
        omega
  have v0 : v 0 = a := (vu 0 (Nat.zero_le _)).trans u0
  have vw (i : ℕ) (i0 : 0 < i) (hi : i ≤ L) : v i = w i := (vu i hi).trans (uw i i0)
  -- the set `Y` with `w 0` is connected in the complement
  have connZ : ((Gᶜ).induce (insert (w 0) Y)).Preconnected := by
    obtain ⟨z, hz, e⟩ := missY
    exact preconnected_insert connY hz e
  have offZ (i : ℕ) (hi : i ≤ L + 1) : v i ∉ insert (w 0) Y := by
    have notXZ (x : V) (hx : x ∈ X) : x ∉ insert (w 0) Y := by
      rintro (e | hz)
      · exact offX 0 (Nat.zero_le _) (by rw [← e]; exact hx)
      · exact (join x hx x hz).ne rfl
    by_cases i0 : i = 0
    · rw [i0, v0]
      exact notXZ a ha
    by_cases iL : i ≤ L
    · rw [vw i (by omega) iL]
      rintro (e | hz)
      · exact i0 (h.inj iL (Nat.zero_le _) e)
      · exact offY i iL hz
    · obtain rfl : i = L + 1 := by omega
      rw [vL]
      exact notXZ b hb
  have full0 (x : V) (hx : x ∈ X) : CompleteTo G (insert (w 0) Y) x := by
    rintro z (rfl | hz)
    · exact (s0 x hx).symm
    · exact sX x hx z hz
  have no (i : ℕ) (i0 : 0 < i) (iL : i ≤ L) : ¬CompleteTo G (insert (w 0) Y) (v i) := by
    intro c
    rw [vw i i0 iL] at c
    have e1 := (onlyY i iL).mp fun z hz => c z (Or.inr hz)
    have e2 := (h 0 i i0 iL).2.mp (c _ (Or.inl rfl))
    omega
  rcases hG.short_odd_seq np (finY.insert _) connZ (w := v) full ⟨k₀, by omega⟩ offZ
    (by rw [v0]; exact full0 a ha) (by rw [vL]; exact full0 b hb) with ⟨i, hi, e1, e2⟩ | ⟨L3, -⟩
  · by_cases i0 : i = 0
    · exact no (i + 1) (by omega) (by omega) e2
    · exact no i (by omega) (by omega) e1
  · omega

/-- **Even paths between two joined sets.** Let `X` and `Y` be finite sets in a Berge graph without
a long prism, each of them connected in the complement, with every edge between them present. Take
an induced path off both with an even, positive number of edges, whose first vertex is the only one
with all of `X` as neighbours and whose last vertex is the only one with all of `Y` as neighbours.
Then the path has two edges.

This is part of 13.7 of the reference; it follows from 2.9 there.

Source: [M. Chudnovsky, N. Robertson, P. Seymour and R. Thomas, *The strong perfect graph theorem*
(13.7 and 2.9)][chudnovsky2006strong]. -/
theorem IsBerge.even_seq_short (hG : IsBerge G) (np : ¬HasLongPrism G) {X Y : Set V}
    (finX : X.Finite) (finY : Y.Finite)
    (connX : ((Gᶜ).induce X).Preconnected) (connY : ((Gᶜ).induce Y).Preconnected)
    (join : ∀ x ∈ X, ∀ y ∈ Y, G.Adj x y) {w : ℕ → V} {L : ℕ} (h : InducedSeq G w L)
    (even : Even L) (pos : 0 < L) (offX : ∀ i ≤ L, w i ∉ X) (offY : ∀ i ≤ L, w i ∉ Y)
    (onlyX : ∀ i ≤ L, (CompleteTo G X (w i) ↔ i = 0))
    (onlyY : ∀ i ≤ L, (CompleteTo G Y (w i) ↔ i = L)) : L = 2 := by
  by_contra two
  obtain ⟨k₀, hk₀⟩ := id even
  rcases hG.even_seq_leap finX finY connX connY join h even pos offX offY onlyX onlyY with e |
    ⟨a, ha, b, hb, ab, ga, gb⟩ | ⟨a, ha, b, hb, ab, ga, gb⟩
  · exact two e
  · exact no_leap hG np finY connY join h even (by omega) offX offY
      ((onlyX 0 (Nat.zero_le _)).mpr rfl) onlyY ha hb ab ga gb
  · -- read the path backwards and exchange the two sets
    refine no_leap hG np finX connX (fun y hy x hx => (join x hx y hy).symm) h.reverse even
      (by omega) (fun i _ => offY _ (by omega)) (fun i _ => offX _ (by omega))
      ((onlyY _ (by omega)).mpr (by omega)) (fun i hi => ?_) hb ha ab.symm (fun i hi => ?_)
      fun i hi => ?_
    · rw [onlyX _ (by omega)]; omega
    · rw [gb _ (by omega)]; omega
    · rw [ga _ (by omega)]; omega

end SimpleGraph
