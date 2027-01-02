/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.Berge.PrismJumps

/-! # Attachments of a connected set to a prism

A vertex outside a prism is major if at least two corners of each of the two triangles are adjacent
to it. In a Berge graph, let a connected set outside a prism contain no major vertex. If its
attachments lie neither all on one rung nor all in one triangle, the set contains an induced path of
one of three kinds. The two ends of the path are adjacent to the two ends of an edge each, on two
different rungs; or they are adjacent to the first ends and to the last ends of the same two or
three rungs; or one end is adjacent to two corners of a triangle and the other one to a vertex of
the third rung outside this triangle. Apart from edges to the third rung in the last case, there are
no further edges between the path and the prism.

This is 10.1 of the reference. There the first kind is already turned into a line graph. Here this
is done separately, in `Prism.tetra_of_edgeJump`.

## References

* [M. Chudnovsky, N. Robertson, P. Seymour and R. Thomas, *The strong perfect graph theorem*
  (Section 10)][chudnovsky2006strong]
-/

@[expose] public section

namespace SimpleGraph.Berge

open SimpleGraph.Berge.Internal

variable {V : Type*} {G : SimpleGraph V} {d : Fin 3 → ℕ} {w : Fin 3 → ℕ → V} {f : ℕ → V} {n : ℕ}

/-- A vertex is major for the prism if it is adjacent to two or more corners of each triangle. -/
def PrismMajor (G : SimpleGraph V) (d : Fin 3 → ℕ) (w : Fin 3 → ℕ → V) (v : V) : Prop :=
  (∃ i j, i ≠ j ∧ G.Adj v (w i 0) ∧ G.Adj v (w j 0)) ∧
    ∃ i j, i ≠ j ∧ G.Adj v (w i (d i)) ∧ G.Adj v (w j (d j))

/-- The edges between the path and the prism are exactly the following: from the first vertex of the
path to two consecutive vertices of one rung, and from the last vertex of the path to two
consecutive vertices of another rung. -/
def EdgeJump (G : SimpleGraph V) (d : Fin 3 → ℕ) (w : Fin 3 → ℕ → V) (f : ℕ → V) (n : ℕ) : Prop :=
  ∃ i j p q, i ≠ j ∧ p < d i ∧ q < d j ∧ ∀ l ≤ n, ∀ r, ∀ z ≤ d r, (G.Adj (f l) (w r z) ↔
    l = 0 ∧ r = i ∧ (z = p ∨ z = p + 1) ∨ l = n ∧ r = j ∧ (z = q ∨ z = q + 1))

/-- The path has at least one edge, and its edges to the prism are exactly the following: from its
first vertex to the first ends of two or three rungs, and from its last vertex to the last ends of
the same rungs. -/
def TriangleJump (G : SimpleGraph V) (d : Fin 3 → ℕ) (w : Fin 3 → ℕ → V) (f : ℕ → V) (n : ℕ) :
    Prop :=
  0 < n ∧ ∃ P : Fin 3 → Prop, (∃ i j, i ≠ j ∧ P i ∧ P j) ∧ ∀ l ≤ n, ∀ r, ∀ z ≤ d r,
    (G.Adj (f l) (w r z) ↔ P r ∧ (l = 0 ∧ z = 0 ∨ l = n ∧ z = d r))

/-- The first vertex of the path is adjacent to the first ends of two rungs, and the last vertex has
a neighbour on the third rung other than its first end. All other edges between path and prism lead
to the first end of the third rung, or from the last vertex of the path to the third rung. -/
def CornerJump (G : SimpleGraph V) (d : Fin 3 → ℕ) (w : Fin 3 → ℕ → V) (f : ℕ → V) (n : ℕ) :
    Prop :=
  ∃ i j k, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ G.Adj (f 0) (w i 0) ∧ G.Adj (f 0) (w j 0) ∧
    (∃ z ≤ d k, 0 < z ∧ G.Adj (f n) (w k z)) ∧ ∀ l ≤ n, ∀ r, ∀ z ≤ d r, G.Adj (f l) (w r z) →
      r = k ∧ (z = 0 ∨ l = n) ∨ l = 0 ∧ z = 0

/-- Only the vertices of the rungs up to their last ends matter for a `CornerJump`. -/
private theorem CornerJump.congr {w' : Fin 3 → ℕ → V} (same : ∀ r, ∀ z ≤ d r, w' r z = w r z)
    (h : CornerJump G d w' f n) : CornerJump G d w f n := by
  obtain ⟨i, j, k, ij, ik, jk, e₁, e₂, ⟨z, zk, z0, e₃⟩, only⟩ := h
  rw [same _ _ (Nat.zero_le _)] at e₁
  rw [same _ _ (Nat.zero_le _)] at e₂
  rw [same _ _ zk] at e₃
  exact ⟨i, j, k, ij, ik, jk, e₁, e₂, ⟨z, zk, z0, e₃⟩, fun l ln r z zr e =>
    only l ln r z zr (by rw [same r z zr]; exact e)⟩

/-- In a Berge graph take an induced path with at least one edge outside a prism, and let its
attachments be spread. Suppose that its vertices before the last one have neighbours on the prism
only among the first ends, and its vertices after the first one only among the last ends. Then the
path is a `TriangleJump`, or it is a `CornerJump` in one of its two directions. -/
private theorem Prism.jump_first_last (hG : IsBerge G) (h : Prism G d w) (line : InducedSeq G f n)
    (n0 : 0 < n) (off : ∀ l ≤ n, ∀ p, ∀ s ≤ d p, f l ≠ w p s)
    (first : ∀ l < n, ∀ p, ∀ s ≤ d p, G.Adj (f l) (w p s) → s = 0)
    (last : ∀ l, 0 < l → l ≤ n → ∀ p, ∀ s ≤ d p, G.Adj (f l) (w p s) → s = d p)
    (sp : ∃ i j s t, Spread d (fun i s => ∃ l ≤ n, G.Adj (f l) (w i s)) i j s t) :
    TriangleJump G d w f n ∨ CornerJump G d w f n ∨
      CornerJump G d (fun i s => w i (d i - s)) (fun l => f (n - l)) n := by
  obtain ⟨i, j, s, t, ij, si, tj, ⟨l, ln, e⟩, ⟨m, mn, e'⟩, n₁, n₂⟩ := sp
  have place (l : ℕ) (r : Fin 3) (z : ℕ) (ln : l ≤ n) (zr : z ≤ d r) (e : G.Adj (f l) (w r z)) :
      l = 0 ∧ z = 0 ∨ l = n ∧ z = d r := by
    by_cases a : l < n
    · by_cases b : 0 < l
      · have := first l a r z zr e
        have := last l b ln r z zr e
        have := h.pos r
        omega
      · exact Or.inl ⟨by omega, first l a r z zr e⟩
    · exact Or.inr ⟨by omega, last l (by omega) ln r z zr e⟩
  obtain ⟨i, j, ij, e₀, e₁⟩ : ∃ i j, i ≠ j ∧ G.Adj (f 0) (w i 0) ∧ G.Adj (f n) (w j (d j)) := by
    rcases place l i s ln si e with ⟨a, b⟩ | ⟨a, b⟩ <;>
      rcases place m j t mn tj e' with ⟨a', b'⟩ | ⟨a', b'⟩ <;> rw [a, b] at e <;> rw [a', b'] at e'
    · exact (n₁ ⟨b, b'⟩).elim
    · exact ⟨i, j, ij, e, e'⟩
    · exact ⟨j, i, ij.symm, e', e⟩
    · exact (n₂ ⟨b, b'⟩).elim
  obtain ⟨k, ik, jk⟩ := Prism.other_index i j ij
  have cover := Prism.index_cases i j k ij ik jk
  rcases h.triangles line off first last hG n0 ij ik jk e₀ e₁ with ⟨aj, bi, kk⟩ | ⟨aj, bi, kk⟩
  · refine Or.inl ⟨n0, fun r => G.Adj (f 0) (w r 0), ⟨i, j, ij, e₀, aj⟩, fun l ln r z zr =>
      ⟨fun e => ?_, ?_⟩⟩
    · rcases place l r z ln zr e with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b] at e
      · exact ⟨e, Or.inl ⟨a, b⟩⟩
      · refine ⟨?_, Or.inr ⟨a, b⟩⟩
        rcases cover r with rfl | rfl | rfl
        exacts [e₀, aj, kk.mpr e]
    · rintro ⟨pr, ⟨a, b⟩ | ⟨a, b⟩⟩ <;> rw [a, b]
      · exact pr
      · rcases cover r with rfl | rfl | rfl
        exacts [bi, e₁, kk.mp pr]
  · by_cases ak : G.Adj (f 0) (w k 0)
    · refine Or.inr (Or.inl ⟨i, k, j, ik, ij, jk.symm, e₀, ak, ⟨d j, le_rfl, h.pos j, e₁⟩,
        fun l ln r z zr e => ?_⟩)
      rcases place l r z ln zr e with ⟨a, b⟩ | ⟨a, b⟩
      · exact Or.inr ⟨a, b⟩
      · rw [a, b] at e
        rcases cover r with rfl | rfl | rfl
        · exact (bi e).elim
        · exact Or.inl ⟨rfl, Or.inr a⟩
        · exact (kk.mp ak e).elim
    · have bk : G.Adj (f n) (w k (d k)) := by
        by_contra q
        exact ak (kk.mpr q)
      refine Or.inr (Or.inr ⟨j, k, i, jk, ij.symm, ik.symm, e₁, bk, ⟨d i, le_rfl, h.pos i, ?_⟩,
        fun l ln r z zr e => ?_⟩)
      · change G.Adj (f (n - n)) (w i (d i - d i))
        rw [Nat.sub_self, Nat.sub_self]
        exact e₀
      · change G.Adj (f (n - l)) (w r (d r - z)) at e
        rcases place _ r _ (Nat.sub_le n l) (Nat.sub_le _ z) e with ⟨a, b⟩ | ⟨a, b⟩
        · rw [a, b] at e
          rcases cover r with rfl | rfl | rfl
          · exact Or.inl ⟨rfl, Or.inr (by omega)⟩
          · exact (aj e).elim
          · exact (ak e).elim
        · exact Or.inr ⟨by omega, by omega⟩

/-- In a Berge graph take an induced path with at least one edge outside a prism, and let its
attachments be spread. Suppose that its vertices before the last one have neighbours on the prism
only on rung `i`, and its vertices after the first one only among the first ends. Then the path read
backwards is a `CornerJump`. -/
private theorem Prism.jump_rung_first (hG : IsBerge G) (h : Prism G d w) (line : InducedSeq G f n)
    (n0 : 0 < n) (off : ∀ l ≤ n, ∀ p, ∀ s ≤ d p, f l ≠ w p s) {i : Fin 3}
    (before : ∀ l < n, ∀ p, ∀ s ≤ d p, G.Adj (f l) (w p s) → p = i)
    (after : ∀ l, 0 < l → l ≤ n → ∀ p, ∀ s ≤ d p, G.Adj (f l) (w p s) → s = 0)
    (sp : ∃ i j s t, Spread d (fun i s => ∃ l ≤ n, G.Adj (f l) (w i s)) i j s t) :
    CornerJump G d w (fun l => f (n - l)) n := by
  obtain ⟨i₁, j, s, t, ij, si, tj, ⟨l, ln, e⟩, ⟨m, mn, e'⟩, n₁, -⟩ := sp
  have out (l : ℕ) (r : Fin 3) (z : ℕ) (ln : l ≤ n) (zr : z ≤ d r) (e : G.Adj (f l) (w r z))
      (ri : r ≠ i) : l = n ∧ z = 0 := by
    have a : ¬l < n := fun a => ri (before l a r z zr e)
    exact ⟨by omega, after l (by omega) ln r z zr e⟩
  have pos (l : ℕ) (r : Fin 3) (z : ℕ) (ln : l ≤ n) (zr : z ≤ d r) (e : G.Adj (f l) (w r z))
      (z0 : 0 < z) : l = 0 ∧ r = i := by
    have a : ¬0 < l := fun a => by
      have := after l a ln r z zr e
      omega
    exact ⟨by omega, before l (by omega) r z zr e⟩
  obtain ⟨j, s, ij, si, s0, e₀, e₁⟩ : ∃ j s, i ≠ j ∧ s ≤ d i ∧ 0 < s ∧ G.Adj (f 0) (w i s) ∧
      G.Adj (f n) (w j 0) := by
    by_cases a : i₁ = i
    · subst a
      obtain ⟨b, c⟩ := out m j t mn tj e' ij.symm
      have s0 : 0 < s := by
        by_contra q
        exact n₁ ⟨by omega, c⟩
      rw [(pos l _ s ln si e s0).1] at e
      rw [b, c] at e'
      exact ⟨j, s, ij, si, s0, e, e'⟩
    · obtain ⟨b, c⟩ := out l i₁ s ln si e a
      have t0 : 0 < t := by
        by_contra q
        exact n₁ ⟨c, by omega⟩
      obtain ⟨b', rfl⟩ := pos m j t mn tj e' t0
      rw [b, c] at e
      rw [b'] at e'
      exact ⟨i₁, t, ij.symm, tj, t0, e', e⟩
  obtain ⟨k, ik, jk⟩ := Prism.other_index i j ij
  have e₂ := h.rung_and_triangle hG ij ik jk line n0 off before after s0 si e₀ e₁
  refine ⟨j, k, i, jk, ij.symm, ik.symm, e₁, e₂, ⟨s, si, s0, ?_⟩, fun l ln r z zr e => ?_⟩
  · change G.Adj (f (n - n)) (w i s)
    rw [Nat.sub_self]
    exact e₀
  · by_cases l0 : l = 0
    · exact Or.inr ⟨l0, after (n - l) (by omega) (by omega) r z zr e⟩
    · refine Or.inl ⟨before (n - l) (by omega) r z zr e, ?_⟩
      by_cases l1 : l = n
      · exact Or.inr l1
      · exact Or.inl (after (n - l) (by omega) (by omega) r z zr e)

/-- In a Berge graph take an induced path with at least one edge outside a prism, and let its
attachments be spread. Suppose that its vertices before the last one have neighbours on the prism
only on rung `i`, and its vertices after the first one only on rung `j`. Then the path is an
`EdgeJump`. -/
private theorem Prism.jump_rungs (hG : IsBerge G) (h : Prism G d w) (line : InducedSeq G f n)
    (n0 : 0 < n) (off : ∀ l ≤ n, ∀ p, ∀ s ≤ d p, f l ≠ w p s) {i j : Fin 3}
    (before : ∀ l < n, ∀ p, ∀ s ≤ d p, G.Adj (f l) (w p s) → p = i)
    (after : ∀ l, 0 < l → l ≤ n → ∀ p, ∀ s ≤ d p, G.Adj (f l) (w p s) → p = j)
    (sp : ∃ i j s t, Spread d (fun i s => ∃ l ≤ n, G.Adj (f l) (w i s)) i j s t) :
    EdgeJump G d w f n := by
  obtain ⟨i₁, j₁, s, t, ij₁, si, tj, ⟨l, ln, e⟩, ⟨m, mn, e'⟩, n₁, n₂⟩ := sp
  have ij : i ≠ j := by
    rintro rfl
    have a : i₁ = i := by
      by_cases q : l < n
      exacts [before l q i₁ s si e, after l (by omega) ln i₁ s si e]
    have b : j₁ = i := by
      by_cases q : m < n
      exacts [before m q j₁ t tj e', after m (by omega) mn j₁ t tj e']
    exact ij₁ (a.trans b.symm)
  -- an attachment sits at the first vertex on rung `i`, or at the last one on rung `j`
  have place (l : ℕ) (r : Fin 3) (z : ℕ) (ln : l ≤ n) (zr : z ≤ d r) (e : G.Adj (f l) (w r z)) :
      l = 0 ∧ r = i ∨ l = n ∧ r = j := by
    by_cases a : l < n
    · have ri := before l a r z zr e
      by_cases b : 0 < l
      · exact (ij (ri.symm.trans (after l b ln r z zr e))).elim
      · exact Or.inl ⟨by omega, ri⟩
    · exact Or.inr ⟨by omega, after l (by omega) ln r z zr e⟩
  obtain ⟨s, t, si, tj, e₀, e₁, n₁, n₂⟩ : ∃ s t, s ≤ d i ∧ t ≤ d j ∧ G.Adj (f 0) (w i s) ∧
      G.Adj (f n) (w j t) ∧ ¬(s = 0 ∧ t = 0) ∧ ¬(s = d i ∧ t = d j) := by
    rcases place l i₁ s ln si e with ⟨a, b⟩ | ⟨a, b⟩ <;>
      rcases place m j₁ t mn tj e' with ⟨a', b'⟩ | ⟨a', b'⟩
    · exact (ij₁ (b.trans b'.symm)).elim
    · rw [a, b] at e
      rw [a', b'] at e'
      rw [b] at si n₂
      rw [b'] at tj n₂
      exact ⟨s, t, si, tj, e, e', n₁, n₂⟩
    · rw [a, b] at e
      rw [a', b'] at e'
      rw [b] at si n₂
      rw [b'] at tj n₂
      exact ⟨t, s, tj, si, e', e, fun q => n₁ ⟨q.2, q.1⟩, fun q => n₂ ⟨q.2, q.1⟩⟩
    · exact (ij₁ (b.trans b'.symm)).elim
  obtain ⟨k, ik, jk⟩ := Prism.other_index i j ij
  obtain ⟨⟨p, pi, hp⟩, ⟨q, qj, hq⟩⟩ :=
    h.between_rungs hG ij ik jk line n0 off before after si tj e₀ e₁ n₁ n₂
  refine ⟨i, j, p, q, ij, pi, qj, fun l ln r z zr => ⟨fun e => ?_, ?_⟩⟩
  · rcases place l r z ln zr e with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;> rw [a] at e
    · exact Or.inl ⟨a, rfl, (hp z zr).mp e⟩
    · exact Or.inr ⟨a, rfl, (hq z zr).mp e⟩
  · rintro (⟨a, rfl, b⟩ | ⟨a, rfl, b⟩) <;> rw [a]
    exacts [(hp z zr).mpr b, (hq z zr).mpr b]

/-- In a Berge graph let the neighbours on a prism of a vertex outside it be spread, and let this
vertex not be major. Then it is an `EdgeJump` or a `CornerJump`, the latter perhaps for the prism
with all rungs turned round. -/
private theorem Prism.jump_vertex (hG : IsBerge G) (h : Prism G d w) {v : V}
    (off : ∀ i, ∀ s ≤ d i, v ≠ w i s) (minor : ¬PrismMajor G d w v)
    (sp : ∃ i j s t, Spread d (fun i s => G.Adj v (w i s)) i j s t) :
    EdgeJump G d w (fun _ => v) 0 ∨ CornerJump G d w (fun _ => v) 0 ∨
      CornerJump G d (fun i s => w i (d i - s)) (fun _ => v) 0 := by
  by_cases all : ∀ i, ∃ s ≤ d i, G.Adj v (w i s)
  · have corner {w' : Fin 3 → ℕ → V} (h' : Prism G d w')
        (few : ¬∃ i j, i ≠ j ∧ G.Adj v (w' i 0) ∧ G.Adj v (w' j 0))
        (all' : ∀ i, ∃ s ≤ d i, G.Adj v (w' i s))
        (sp' : ∃ i j s t, Spread d (fun i s => G.Adj v (w' i s)) i j s t) :
        CornerJump G d (fun i s => w' i (d i - s)) (fun _ => v) 0 := by
      obtain ⟨i, j, k, ij, ik, jk, hi, hj⟩ := h'.vertex_three_rungs hG few all'
      have cover := Prism.index_cases i j k ij ik jk
      obtain ⟨s, si, es⟩ := all' i
      obtain ⟨t, tj, et⟩ := all' j
      obtain ⟨z, zk, ez, zl⟩ : ∃ z ≤ d k, G.Adj v (w' k z) ∧ z ≠ d k := by
        by_contra! no
        obtain ⟨a, b, x, y, ab, xa, yb, ex, ey, -, n₂⟩ := sp'
        have last (r : Fin 3) (x : ℕ) (xr : x ≤ d r) (e : G.Adj v (w' r x)) : x = d r := by
          rcases cover r with rfl | rfl | rfl
          exacts [hi x xr e, hj x xr e, no x xr e]
        exact n₂ ⟨last a x xa ex, last b y yb ey⟩
      refine ⟨i, j, k, ij, ik, jk, ?_, ?_, ⟨d k - z, by omega, by omega, ?_⟩,
        fun l l0 r y yr e => ?_⟩
      · rw [hi s si es] at es
        exact es
      · rw [hj t tj et] at et
        exact et
      · change G.Adj v (w' k (d k - (d k - z)))
        rw [Nat.sub_sub_self zk]
        exact ez
      · rcases cover r with rfl | rfl | rfl
        · have := hi _ (by omega) e
          exact Or.inr ⟨by omega, by omega⟩
        · have := hj _ (by omega) e
          exact Or.inr ⟨by omega, by omega⟩
        · exact Or.inl ⟨rfl, Or.inr (by omega)⟩
    by_cases few : ∃ i j, i ≠ j ∧ G.Adj v (w i 0) ∧ G.Adj v (w j 0)
    · refine Or.inr (Or.inl (CornerJump.congr (w' := fun i s => w i (d i - (d i - s)))
        (fun r z zr => by rw [Nat.sub_sub_self zr]) (corner h.flip (fun q => minor ⟨few, q⟩)
        (fun i => ?_) ?_)))
      · obtain ⟨s, si, e⟩ := all i
        exact ⟨d i - s, by omega, by rw [Nat.sub_sub_self si]; exact e⟩
      · obtain ⟨i, j, s, t, ij, si, tj, e, e', n₁, n₂⟩ := sp
        have := h.pos i
        have := h.pos j
        exact ⟨i, j, d i - s, d j - t, ij, by omega, by omega,
          by change G.Adj v (w i (d i - (d i - s))); rw [Nat.sub_sub_self si]; exact e,
          by change G.Adj v (w j (d j - (d j - t))); rw [Nat.sub_sub_self tj]; exact e',
          by omega, by omega⟩
    · exact Or.inr (Or.inr (corner h few all sp))
  · push Not at all
    obtain ⟨k, none⟩ := all
    obtain ⟨i, j, s, t, sp⟩ := sp
    have ik : i ≠ k := by
      rintro rfl
      exact none s sp.2.1 sp.2.2.2.1
    have jk : j ≠ k := by
      rintro rfl
      exact none t sp.2.2.1 sp.2.2.2.2.1
    rcases h.vertex_two_rungs hG sp.1 ik jk off none sp with q | ⟨p, q, pi, qj, see⟩
    · exact (minor q).elim
    · refine Or.inl ⟨i, j, p, q, sp.1, pi, qj, fun l l0 r z zr => (see r z zr).trans ?_⟩
      obtain rfl : l = 0 := by omega
      constructor
      · rintro (a | a)
        exacts [Or.inl ⟨rfl, a⟩, Or.inr ⟨rfl, a⟩]
      · rintro (a | a)
        exacts [Or.inl a.2, Or.inr a.2]

/-- **A connected set next to a prism** (10.1 of the reference). In a Berge graph let a connected
set `F` outside a prism contain no major vertex. Suppose that two attachments of `F` are spread;
this holds if its attachments lie neither all on one rung nor all in one triangle
(`Prism.local_or_spread`). Then `F` contains an induced path that is an `EdgeJump`, a
`TriangleJump`, or a `CornerJump`, the latter perhaps for the prism with all rungs turned round. The
line graph that the reference finds for an `EdgeJump` is given by `Prism.tetra_of_edgeJump`.

Source: [M. Chudnovsky, N. Robertson, P. Seymour and R. Thomas, *The strong perfect graph theorem*
(10.1)][chudnovsky2006strong]. -/
theorem Prism.jump (hG : IsBerge G) (h : Prism G d w) {F : Set V} (conn : (G.induce F).Preconnected)
    (off : ∀ x ∈ F, ∀ i, ∀ s ≤ d i, x ≠ w i s) (minor : ∀ x ∈ F, ¬PrismMajor G d w x)
    (sp : ∃ i j s t, Spread d (fun i s => ∃ x ∈ F, G.Adj x (w i s)) i j s t) :
    ∃ f n, InducedSeq G f n ∧ (∀ l ≤ n, f l ∈ F) ∧ (EdgeJump G d w f n ∨ TriangleJump G d w f n ∨
      CornerJump G d w f n ∨ CornerJump G d (fun i s => w i (d i - s)) f n) := by
  obtain ⟨i, j, s, t, sp⟩ := sp
  obtain ⟨f, n, line, inF, spf, low⟩ := Prism.exists_shortest conn sp
  have offf : ∀ l ≤ n, ∀ p, ∀ s ≤ d p, f l ≠ w p s := fun l ln => off _ (inF l ln)
  rcases Nat.eq_zero_or_pos n with n0 | n0
  · subst n0
    obtain ⟨i, j, s, t, ij, si, tj, ⟨l, l0, e⟩, ⟨m, m0, e'⟩, n₁, n₂⟩ := spf
    obtain rfl : l = 0 := by omega
    obtain rfl : m = 0 := by omega
    refine ⟨fun _ => f 0, 0, inducedSeq_zero G _, fun _ _ => inF 0 le_rfl, ?_⟩
    rcases h.jump_vertex hG (offf 0 le_rfl) (minor _ (inF 0 le_rfl))
      ⟨i, j, s, t, ij, si, tj, e, e', n₁, n₂⟩ with q | q | q
    exacts [Or.inl q, Or.inr (Or.inr (Or.inl q)), Or.inr (Or.inr (Or.inr q))]
  have revF : ∀ l ≤ n, f (n - l) ∈ F := fun l ln => inF _ (by omega)
  have offr : ∀ l ≤ n, ∀ p, ∀ s ≤ d p, f (n - l) ≠ w p s := fun l ln => offf _ (by omega)
  have spr : ∃ i j s t, Spread d (fun i s => ∃ l ≤ n, G.Adj (f (n - l)) (w i s)) i j s t := by
    obtain ⟨i, j, s, t, ij, si, tj, ⟨l, l0, e⟩, ⟨m, m0, e'⟩, n₁, n₂⟩ := spf
    exact ⟨i, j, s, t, ij, si, tj, ⟨n - l, by omega, by rw [Nat.sub_sub_self l0]; exact e⟩,
      ⟨n - m, by omega, by rw [Nat.sub_sub_self m0]; exact e'⟩, n₁, n₂⟩
  have turn {g : ℕ → V}
      (q : ∃ i j s t, Spread d (fun i s => ∃ l ≤ n, G.Adj (g l) (w i s)) i j s t) :
      ∃ i j s t, Spread d (fun i s => ∃ l ≤ n, G.Adj (g l) (w i (d i - s))) i j s t := by
    obtain ⟨i, j, s, t, ij, si, tj, ⟨l, l0, e⟩, ⟨m, m0, e'⟩, n₁, n₂⟩ := q
    have := h.pos i
    have := h.pos j
    exact ⟨i, j, d i - s, d j - t, ij, by omega, by omega,
      ⟨l, l0, by rw [Nat.sub_sub_self si]; exact e⟩,
      ⟨m, m0, by rw [Nat.sub_sub_self tj]; exact e'⟩, by omega, by omega⟩
  have part (a b : ℕ) (ab : a ≤ b) (bn : b ≤ n) (short : b - a < n) :
      (∃ i, ∀ l, a ≤ l → l ≤ b → ∀ p, ∀ s ≤ d p, G.Adj (f l) (w p s) → p = i) ∨
        (∀ l, a ≤ l → l ≤ b → ∀ p, ∀ s ≤ d p, G.Adj (f l) (w p s) → s = 0) ∨
        ∀ l, a ≤ l → l ≤ b → ∀ p, ∀ s ≤ d p, G.Adj (f l) (w p s) → s = d p := by
    rcases h.local_or_spread (fun i s => ∃ l, a ≤ l ∧ l ≤ b ∧ G.Adj (f l) (w i s)) with
      ⟨i, q⟩ | q | q | q
    · exact Or.inl ⟨i, fun l al lb p s sp e => q p s sp ⟨l, al, lb, e⟩⟩
    · exact Or.inr (Or.inl fun l al lb p s sp e => q p s sp ⟨l, al, lb, e⟩)
    · exact Or.inr (Or.inr fun l al lb p s sp e => q p s sp ⟨l, al, lb, e⟩)
    · exact (low a b ab bn short q).elim
  have P := part 0 (n - 1) (by omega) (by omega) (by omega)
  have Q := part 1 n n0 le_rfl (by omega)
  rcases P with ⟨i, a⟩ | a | a <;> rcases Q with ⟨j, b⟩ | b | b
  · exact ⟨f, n, line, inF, Or.inl (h.jump_rungs hG line n0 offf
      (fun l ln => a l (Nat.zero_le l) (by omega)) (fun l l0 ln => b l l0 ln) spf)⟩
  · exact ⟨_, n, line.reverse, revF, Or.inr (Or.inr (Or.inl (h.jump_rung_first hG line n0 offf
      (fun l ln => a l (Nat.zero_le l) (by omega)) (fun l l0 ln => b l l0 ln) spf)))⟩
  · exact ⟨_, n, line.reverse, revF, Or.inr (Or.inr (Or.inr (h.flip.jump_rung_first hG line n0
      (fun l ln p s sp => offf l ln p _ (by omega))
      (fun l ln p s sp e => a l (Nat.zero_le l) (by omega) p _ (by omega) e)
      (fun l l0 ln p s sp e => by
        have := b l l0 ln p _ (by omega) e
        omega) (turn spf))))⟩
  · exact ⟨_, n, line.reverse.reverse, fun l ln => revF _ (by omega), Or.inr (Or.inr (Or.inl
      (h.jump_rung_first hG line.reverse n0 offr
        (fun l ln p s sp e => b (n - l) (by omega) (by omega) p s sp e)
        (fun l l0 ln p s sp e => a (n - l) (by omega) (by omega) p s sp e) spr)))⟩
  · obtain ⟨i, j, s, t, ij, si, tj, ⟨l, l0, e⟩, ⟨m, m0, e'⟩, n₁, n₂⟩ := spf
    have z (l : ℕ) (p : Fin 3) (s : ℕ) (ln : l ≤ n) (sp : s ≤ d p) (e : G.Adj (f l) (w p s)) :
        s = 0 := by
      by_cases l1 : 1 ≤ l
      · exact b l l1 ln p s sp e
      · exact a l (by omega) (by omega) p s sp e
    exact (n₁ ⟨z l i s l0 si e, z m j t m0 tj e'⟩).elim
  · rcases h.jump_first_last hG line n0 offf (fun l ln => a l (Nat.zero_le l) (by omega))
      (fun l l0 ln => b l l0 ln) spf with q | q | q
    · exact ⟨f, n, line, inF, Or.inr (Or.inl q)⟩
    · exact ⟨f, n, line, inF, Or.inr (Or.inr (Or.inl q))⟩
    · exact ⟨_, n, line.reverse, revF, Or.inr (Or.inr (Or.inr q))⟩
  · exact ⟨_, n, line.reverse.reverse, fun l ln => revF _ (by omega), Or.inr (Or.inr (Or.inr
      (h.flip.jump_rung_first hG line.reverse n0 (fun l ln p s sp => offr l ln p _ (by omega))
        (fun l ln p s sp e => b (n - l) (by omega) (by omega) p _ (by omega) e)
        (fun l l0 ln p s sp e => by
          have := a (n - l) (by omega) (by omega) p _ (by omega) e
          omega) (turn spr))))⟩
  · rcases h.jump_first_last hG line.reverse n0 offr
      (fun l ln p s sp e => b (n - l) (by omega) (by omega) p s sp e)
      (fun l l0 ln p s sp e => a (n - l) (by omega) (by omega) p s sp e) spr with q | q | q
    · exact ⟨_, n, line.reverse, revF, Or.inr (Or.inl q)⟩
    · exact ⟨_, n, line.reverse, revF, Or.inr (Or.inr (Or.inl q))⟩
    · exact ⟨_, n, line.reverse.reverse, fun l ln => revF _ (by omega),
        Or.inr (Or.inr (Or.inr q))⟩
  · obtain ⟨i, j, s, t, ij, si, tj, ⟨l, l0, e⟩, ⟨m, m0, e'⟩, n₁, n₂⟩ := spf
    have z (l : ℕ) (p : Fin 3) (s : ℕ) (ln : l ≤ n) (sp : s ≤ d p) (e : G.Adj (f l) (w p s)) :
        s = d p := by
      by_cases l1 : 1 ≤ l
      · exact b l l1 ln p s sp e
      · exact a l (by omega) (by omega) p s sp e
    exact (n₂ ⟨z l i s l0 si e, z m j t m0 tj e'⟩).elim

end SimpleGraph.Berge
