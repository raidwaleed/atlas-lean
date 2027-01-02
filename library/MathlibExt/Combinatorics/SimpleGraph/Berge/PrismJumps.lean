/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.Berge.Attachments
public import MathlibExt.Combinatorics.SimpleGraph.Berge.OuterPath
public import MathlibExt.Combinatorics.SimpleGraph.Berge.Prism

/-! # Attachments of a path to a prism

A prism consists of three disjoint induced paths with at least one edge each, its rungs, whose first
ends form a triangle and whose last ends form another one, without further edges between the rungs.
This file begins the study, for Berge graphs, of a connected set outside a prism, 10.1 of the
reference. Suppose that the attachments of the set, its neighbours on the prism, lie neither all on
one rung nor all in one triangle. Then two of them lie on different rungs and not in a common
triangle. Take an induced path in the set that still has two such attachments, while no proper
subpath has.

Let such a path have at least one edge. Then the neighbours of its first and of its last vertex on
the prism lie on two different rungs, on a rung and in a triangle, or in the two triangles. In the
second case, inner vertices of the path may be adjacent to the corner that the rung and the triangle
share. Apart from this, inner vertices have no neighbours on the prism. This file restricts the
edges in each of the three cases. A single vertex is treated separately: if it has neighbours on all
three rungs, two or three corners of some triangle are among them.

## References

* [M. Chudnovsky, N. Robertson, P. Seymour and R. Thomas, *The strong perfect graph theorem*
  (Section 10)][chudnovsky2006strong]
-/

@[expose] public section

namespace SimpleGraph.Berge

open SimpleGraph.Berge.Internal

variable {V : Type*} {G : SimpleGraph V} {d : Fin 3 → ℕ} {w : Fin 3 → ℕ → V}

/- **Paths to a triangle of a prism.** Take a prism of a Berge graph and call its paths `i`, `j`
and `k`. Consider the vertices of `i` up to position `a`, the vertices of `i` from position
`c ≥ a + 2` on, and the vertices of `j` up to position `b`, where `a` and `b` are not the last
positions. Let `J` be a set that forms a connected set together with this part of `j`, and that
contains no vertex of the two parts of `i` and of `k` and has no edge to them. Suppose that a vertex
`v` has a neighbour in the first part of `i`, one in `J` or in the part of `j`, and one on `k` or in
the second part of `i`. Then at least two of the first ends are neighbours of `v`. -/
theorem Prism.link (hG : IsBerge G) (h : Prism G d w) {i j k : Fin 3} (ij : i ≠ j) (ik : i ≠ k)
    (jk : j ≠ k) {a b c : ℕ} (ac : a + 2 ≤ c) (aL : a < d i) (bL : b < d j) {J : Set V}
    (conn : (G.induce (J ∪ segSet (w j) 0 b)).Preconnected)
    (offi : ∀ x ∈ J, ∀ s ≤ d i, s ≤ a ∨ c ≤ s → x ≠ w i s ∧ ¬G.Adj x (w i s))
    (offk : ∀ x ∈ J, ∀ s ≤ d k, x ≠ w k s ∧ ¬G.Adj x (w k s)) {v : V}
    (vi : ∃ s ≤ a, G.Adj v (w i s)) (vj : (∃ x ∈ J, G.Adj v x) ∨ ∃ s ≤ b, G.Adj v (w j s))
    (vk : (∃ s ≤ d k, G.Adj v (w k s)) ∨ ∃ s, c ≤ s ∧ s ≤ d i ∧ G.Adj v (w i s)) :
    G.Adj v (w i 0) ∧ G.Adj v (w j 0) ∨ G.Adj v (w i 0) ∧ G.Adj v (w k 0) ∨
      G.Adj v (w j 0) ∧ G.Adj v (w k 0) := by
  have pi := h.pos i
  have pj := h.pos j
  have pk := h.pos k
  have eij := (h.apart i j ij 0 (Nat.zero_le _) 0 (Nat.zero_le _)).2.mpr (Or.inl ⟨rfl, rfl⟩)
  have ejk := (h.apart j k jk 0 (Nat.zero_le _) 0 (Nat.zero_le _)).2.mpr (Or.inl ⟨rfl, rfl⟩)
  have AB : ∀ x ∈ segSet (w i) 0 a, ∀ y ∈ J ∪ segSet (w j) 0 b,
      x ≠ y ∧ (G.Adj x y ↔ x = w i 0 ∧ y = w j 0) := by
    rintro _ ⟨s, -, sa, rfl⟩ y (hy | ⟨t, -, tb, rfl⟩)
    · have := offi y hy s (by omega) (Or.inl sa)
      refine ⟨this.1.symm, iff_of_false (fun e => this.2 e.symm) ?_⟩
      rintro ⟨-, rfl⟩
      exact (offi _ hy 0 (by omega) (Or.inl (by omega))).2 eij.symm
    · have := h.apart i j ij s (by omega) t (by omega)
      refine ⟨this.1, this.2.trans ⟨fun e => ?_, fun e => Or.inl ⟨?_, ?_⟩⟩⟩
      · obtain ⟨rfl, rfl⟩ : s = 0 ∧ t = 0 := by omega
        exact ⟨rfl, rfl⟩
      · exact (h.seq i).inj (by omega) (by omega) e.1
      · exact (h.seq j).inj (by omega) (by omega) e.2
  have AC : ∀ x ∈ segSet (w i) 0 a, ∀ y ∈ segSet (w k) 0 (d k) ∪ segSet (w i) c (d i),
      x ≠ y ∧ (G.Adj x y ↔ x = w i 0 ∧ y = w k 0) := by
    rintro _ ⟨s, -, sa, rfl⟩ _ (⟨t, -, tk, rfl⟩ | ⟨t, ct, ti, rfl⟩)
    · have := h.apart i k ik s (by omega) t tk
      refine ⟨this.1, this.2.trans ⟨fun e => ?_, fun e => Or.inl ⟨?_, ?_⟩⟩⟩
      · obtain ⟨rfl, rfl⟩ : s = 0 ∧ t = 0 := by omega
        exact ⟨rfl, rfl⟩
      · exact (h.seq i).inj (by omega) (by omega) e.1
      · exact (h.seq k).inj tk (by omega) e.2
    · have := (h.seq i).compl_adj (i := s) (j := t) (by omega) ti (by omega)
      exact ⟨this.1, iff_of_false this.2 fun e =>
        (h.apart i k ik t ti 0 (Nat.zero_le _)).1 e.2⟩
  have BC : ∀ x ∈ J ∪ segSet (w j) 0 b, ∀ y ∈ segSet (w k) 0 (d k) ∪ segSet (w i) c (d i),
      x ≠ y ∧ (G.Adj x y ↔ x = w j 0 ∧ y = w k 0) := by
    rintro x (hx | ⟨s, -, sb, rfl⟩) _ (⟨t, -, tk, rfl⟩ | ⟨t, ct, ti, rfl⟩)
    · have := offk x hx t tk
      refine ⟨this.1, iff_of_false this.2 ?_⟩
      rintro ⟨rfl, -⟩
      exact (offk _ hx 0 (by omega)).2 ejk
    · have := offi x hx t ti (Or.inr ct)
      exact ⟨this.1, iff_of_false this.2 fun e => (h.apart i k ik t ti 0 (Nat.zero_le _)).1 e.2⟩
    · have := h.apart j k jk s (by omega) t tk
      refine ⟨this.1, this.2.trans ⟨fun e => ?_, fun e => Or.inl ⟨?_, ?_⟩⟩⟩
      · obtain ⟨rfl, rfl⟩ : s = 0 ∧ t = 0 := by omega
        exact ⟨rfl, rfl⟩
      · exact (h.seq j).inj (by omega) (by omega) e.1
      · exact (h.seq k).inj tk (by omega) e.2
    · have := h.apart j i ij.symm s (by omega) t ti
      exact ⟨this.1, iff_of_false (fun e => by have := this.2.mp e; omega) fun e =>
        (h.apart i k ik t ti 0 (Nat.zero_le _)).1 e.2⟩
  have connk : (G.induce (segSet (w k) 0 (d k) ∪ segSet (w i) c (d i))).Preconnected := by
    have whole := (h.seq k).segment_preconnected (s := 0) (e := d k) (by omega) le_rfl
    by_cases cd : c ≤ d i
    · exact preconnected_union whole ((h.seq i).segment_preconnected cd le_rfl)
        ⟨d k, by omega, le_rfl, rfl⟩ ⟨d i, cd, le_rfl, rfl⟩
        ((h.apart k i ik.symm _ le_rfl _ le_rfl).2.mpr (Or.inr ⟨rfl, rfl⟩))
    · have none : segSet (w i) c (d i) = ∅ := by
        ext x
        constructor
        · rintro ⟨t, ct, ti, -⟩
          omega
        · exact fun q => q.elim
      rw [none, Set.union_empty]
      exact whole
  refine hG.linked_triangle_sets (K := segSet (w i) 0 a) (L := J ∪ segSet (w j) 0 b)
    (M := segSet (w k) 0 (d k) ∪ segSet (w i) c (d i)) ⟨0, le_rfl, by omega, rfl⟩
    (Or.inr ⟨0, le_rfl, by omega, rfl⟩) (Or.inl ⟨0, le_rfl, by omega, rfl⟩)
    ((h.seq i).segment_preconnected (by omega) aL.le) conn connk AB AC BC ?_ ?_ ?_
  · obtain ⟨s, sa, e⟩ := vi
    exact ⟨_, ⟨s, by omega, sa, rfl⟩, e⟩
  · rcases vj with ⟨x, hx, e⟩ | ⟨s, sb, e⟩
    · exact ⟨x, Or.inl hx, e⟩
    · exact ⟨_, Or.inr ⟨s, by omega, sb, rfl⟩, e⟩
  · rcases vk with ⟨s, sk, e⟩ | ⟨s, cs, si, e⟩
    · exact ⟨_, Or.inl ⟨s, by omega, sk, rfl⟩, e⟩
    · exact ⟨_, Or.inr ⟨s, cs, si, rfl⟩, e⟩

/-- Two attachments, on different rungs, that do not lie in a common triangle. A set of vertices of
a prism that lies neither on one rung nor in one triangle contains two such vertices. -/
def Spread (d : Fin 3 → ℕ) (X : Fin 3 → ℕ → Prop) (i j : Fin 3) (s t : ℕ) : Prop :=
  i ≠ j ∧ s ≤ d i ∧ t ≤ d j ∧ X i s ∧ X j t ∧ ¬(s = 0 ∧ t = 0) ∧ ¬(s = d i ∧ t = d j)

/- A set of positions on a prism lies on one rung or in one triangle, or it is spread. -/
theorem Prism.local_or_spread (h : Prism G d w) (X : Fin 3 → ℕ → Prop) :
    (∃ i, ∀ j, ∀ s ≤ d j, X j s → j = i) ∨ (∀ j, ∀ s ≤ d j, X j s → s = 0) ∨
      (∀ j, ∀ s ≤ d j, X j s → s = d j) ∨ ∃ i j s t, Spread d X i j s t := by
  by_contra! no
  obtain ⟨rung, first, last, none⟩ := no
  have pair (i j : Fin 3) (s t : ℕ) (ij : i ≠ j) (si : s ≤ d i) (tj : t ≤ d j) (xs : X i s)
      (xt : X j t) : s = 0 ∧ t = 0 ∨ s = d i ∧ t = d j := by
    by_contra q
    push Not at q
    exact none i j s t ⟨ij, si, tj, xs, xt, fun e => q.1 e.1 e.2, fun e => q.2 e.1 e.2⟩
  obtain ⟨i, s, si, xs, s0⟩ := first
  obtain ⟨j, t, tj, xt, ji⟩ := rung i
  have pos := h.pos j
  have base := pair i j s t ji.symm si tj xs xt
  obtain ⟨r, q, qr, xq, ql⟩ := last
  by_cases ri : r = i
  · subst ri
    have := pair r j q t ji.symm qr tj xq xt
    omega
  · have := pair r i q s ri qr si xq xs
    omega

/- **Minimal path with spread attachments.** If the attachments of a connected set `F` include a
spread pair, some induced path in `F` has such a pair but no proper subpath does. -/
theorem Prism.exists_shortest {F : Set V} (conn : (G.induce F).Preconnected) {i j : Fin 3} {s t : ℕ}
    (sp : Spread d (fun i s => ∃ x ∈ F, G.Adj x (w i s)) i j s t) :
    ∃ (f : ℕ → V) (n : ℕ), InducedSeq G f n ∧ (∀ l ≤ n, f l ∈ F) ∧
      (∃ i j s t, Spread d (fun i s => ∃ l ≤ n, G.Adj (f l) (w i s)) i j s t) ∧
      ∀ a b, a ≤ b → b ≤ n → b - a < n →
        ¬∃ i j s t, Spread d (fun i s => ∃ l, a ≤ l ∧ l ≤ b ∧ G.Adj (f l) (w i s)) i j s t := by
  obtain ⟨ij, si, tj, ⟨x, hx, ex⟩, ⟨y, hy, ey⟩, n₁, n₂⟩ := sp
  obtain ⟨f, n, line, f0, fn, inF⟩ := exists_inducedSeq_within conn hx hy
  obtain ⟨m, ⟨g, lineg, gF, spg⟩, low⟩ := exists_least_index
    (P := fun n => ∃ f, InducedSeq G f n ∧ (∀ l ≤ n, f l ∈ F) ∧
      ∃ i j s t, Spread d (fun i s => ∃ l ≤ n, G.Adj (f l) (w i s)) i j s t)
    ⟨n, f, line, fun l _ => inF l, i, j, s, t, ij, si, tj, ⟨0, Nat.zero_le n, by rw [f0]; exact ex⟩,
      ⟨n, le_rfl, by rw [fn]; exact ey⟩, n₁, n₂⟩
  refine ⟨g, m, lineg, gF, spg, fun a b ab bm short => ?_⟩
  rintro ⟨i, j, s, t, ij, si, tj, ⟨l, al, lb, e⟩, ⟨l', al', lb', e'⟩, n₁, n₂⟩
  refine low (b - a) short ⟨fun l => g (a + l), lineg.segment ab bm, fun l hl => gF _ (by omega),
    i, j, s, t, ij, si, tj, ⟨l - a, by omega, ?_⟩, ⟨l' - a, by omega, ?_⟩, n₁, n₂⟩
  · change G.Adj (g (a + (l - a))) _
    rw [Nat.add_sub_cancel' al]
    exact e
  · change G.Adj (g (a + (l' - a))) _
    rw [Nat.add_sub_cancel' al']
    exact e'

/- The neighbours of `v` on the prism are the two ends of an edge of rung `i` and the two ends of
an edge of rung `j`. -/
def Internal.SeesTwoEdges (G : SimpleGraph V) (d : Fin 3 → ℕ) (w : Fin 3 → ℕ → V) (v : V)
    (i j : Fin 3) :
    Prop :=
  ∃ s t, s < d i ∧ t < d j ∧ ∀ p, ∀ q ≤ d p, (G.Adj v (w p q) ↔
    p = i ∧ (q = s ∨ q = s + 1) ∨ p = j ∧ (q = t ∨ q = t + 1))

/-- In a Berge graph, an induced path outside a prism without neighbours on rung `k` cannot have the
following properties: its only neighbour on `i` is a vertex other than the first end, and is
adjacent to the first vertex of the path; and the last vertex of the path has a neighbour on `j`
before the last end. The path may consist of a single vertex. -/
private theorem Prism.no_single (hG : IsBerge G) (h : Prism G d w) {i j k : Fin 3} (ij : i ≠ j)
    (ik : i ≠ k) (jk : j ≠ k) {f : ℕ → V} {n : ℕ} (line : InducedSeq G f n)
    (off : ∀ l ≤ n, ∀ p, ∀ s ≤ d p, f l ≠ w p s)
    (nok : ∀ l ≤ n, ∀ s ≤ d k, ¬G.Adj (f l) (w k s)) {p t : ℕ} (p0 : 0 < p) (pi : p ≤ d i)
    (tj : t < d j) (e₀ : G.Adj (f 0) (w i p)) (e₁ : G.Adj (f n) (w j t))
    (only : ∀ l ≤ n, ∀ s ≤ d i, G.Adj (f l) (w i s) → s = p) : False := by
  have pj := h.pos j
  have pk := h.pos k
  have r := h.link hG ij ik jk (a := p - 1) (b := t) (c := p + 1) (J := segSet f 0 n) (v := w i p)
    (by omega) (by omega) tj
    (preconnected_union (line.segment_preconnected (Nat.zero_le n) le_rfl)
      ((h.seq j).segment_preconnected (Nat.zero_le t) tj.le) ⟨n, Nat.zero_le n, le_rfl, rfl⟩
      ⟨t, Nat.zero_le t, le_rfl, rfl⟩ e₁)
    (by
      rintro _ ⟨l, -, ln, rfl⟩ s si sp
      exact ⟨off l ln i s si, fun e => by have := only l ln s si e; omega⟩)
    (by
      rintro _ ⟨l, -, ln, rfl⟩ s sk
      exact ⟨off l ln k s sk, nok l ln s sk⟩)
    ⟨p - 1, le_rfl, ((h.seq i).adj_iff pi (by omega)).mpr (by omega)⟩
    (Or.inl ⟨f 0, ⟨0, le_rfl, Nat.zero_le n, rfl⟩, e₀.symm⟩)
    (by
      by_cases last : p = d i
      · exact Or.inl ⟨d k, le_rfl, (h.apart i k ik p pi _ le_rfl).2.mpr (Or.inr ⟨last, rfl⟩)⟩
      · exact Or.inr ⟨p + 1, le_rfl, by omega, (h.seq i).adj_succ (by omega)⟩)
  have nj : ¬G.Adj (w i p) (w j 0) := fun e => by
    have := (h.apart i j ij p pi 0 (by omega)).2.mp e; omega
  have nk : ¬G.Adj (w i p) (w k 0) := fun e => by
    have := (h.apart i k ik p pi 0 (by omega)).2.mp e; omega
  rcases r with r | r | r
  exacts [nj r.2, nk r.2, nj r.1]

/-- In a Berge graph, let `v` have two neighbours on rung `i` of a prism that are at least two steps
apart, and a neighbour on rung `j` before its last end. Then at least two first ends of the prism
are neighbours of `v`. -/
private theorem Prism.two_first (hG : IsBerge G) (h : Prism G d w) {i j k : Fin 3} (ij : i ≠ j)
    (ik : i ≠ k) (jk : j ≠ k) {v : V} {p q t : ℕ} (pq : p + 2 ≤ q) (qi : q ≤ d i) (tj : t < d j)
    (vp : G.Adj v (w i p)) (vq : G.Adj v (w i q)) (vt : G.Adj v (w j t)) :
    ∃ i j, i ≠ j ∧ G.Adj v (w i 0) ∧ G.Adj v (w j 0) := by
  have r := h.link hG ij ik jk (a := p) (b := t) (c := q) (J := ∅) (v := v) pq (by omega) tj
    (by rw [Set.empty_union]; exact (h.seq j).segment_preconnected (by omega) tj.le)
    (fun x hx => hx.elim) (fun x hx => hx.elim) ⟨p, le_rfl, vp⟩ (Or.inr ⟨t, le_rfl, vt⟩)
    (Or.inr ⟨q, le_rfl, qi, vq⟩)
  rcases r with r | r | r
  exacts [⟨i, j, ij, r⟩, ⟨i, k, ik, r⟩, ⟨j, k, jk, r⟩]

/-- In a Berge graph, let `v` have a neighbour on every rung of a prism, and on two of them a
neighbour before the last end. Then at least two first ends are neighbours of `v`. -/
private theorem Prism.three_first (hG : IsBerge G) (h : Prism G d w) {i j k : Fin 3} (ij : i ≠ j)
    (ik : i ≠ k) (jk : j ≠ k) {v : V} {p q t : ℕ} (pi : p < d i) (qj : q < d j) (tk : t ≤ d k)
    (vp : G.Adj v (w i p)) (vq : G.Adj v (w j q)) (vt : G.Adj v (w k t)) :
    ∃ i j, i ≠ j ∧ G.Adj v (w i 0) ∧ G.Adj v (w j 0) := by
  have r := h.link hG ij ik jk (a := p) (b := q) (c := d i + 1) (J := ∅) (v := v) (by omega) pi qj
    (by rw [Set.empty_union]; exact (h.seq j).segment_preconnected (by omega) qj.le)
    (fun x hx => hx.elim) (fun x hx => hx.elim) ⟨p, le_rfl, vp⟩ (Or.inr ⟨q, le_rfl, vq⟩)
    (Or.inl ⟨t, tk, vt⟩)
  rcases r with r | r | r
  exacts [⟨i, j, ij, r⟩, ⟨i, k, ik, r⟩, ⟨j, k, jk, r⟩]

/-- In a Berge graph, take an induced path outside a prism without neighbours on rung `k`. Let its
first vertex be adjacent to a vertex of `i` and its last vertex to one of `j`, neither both first
ends nor both last ends. Then the path has a second neighbour on `i`. The path may consist of a
single vertex. -/
private theorem Prism.not_single (hG : IsBerge G) (h : Prism G d w) {i j k : Fin 3} (ij : i ≠ j)
    (ik : i ≠ k) (jk : j ≠ k) {f : ℕ → V} {n : ℕ} (line : InducedSeq G f n)
    (off : ∀ l ≤ n, ∀ p, ∀ s ≤ d p, f l ≠ w p s)
    (nok : ∀ l ≤ n, ∀ s ≤ d k, ¬G.Adj (f l) (w k s)) {p t : ℕ} (pi : p ≤ d i) (tj : t ≤ d j)
    (e₀ : G.Adj (f 0) (w i p)) (e₁ : G.Adj (f n) (w j t)) (n₁ : ¬(p = 0 ∧ t = 0))
    (n₂ : ¬(p = d i ∧ t = d j)) (only : ∀ l ≤ n, ∀ s ≤ d i, G.Adj (f l) (w i s) → s = p) :
    False := by
  by_cases c : 0 < p ∧ t < d j
  · exact h.no_single hG ij ik jk line off nok c.1 pi c.2 e₀ e₁ only
  · have dj := h.pos j
    have di := h.pos i
    refine h.flip.no_single hG ij ik jk line (fun l ln q r rq => off l ln q _ (by omega))
      (fun l ln r rk => nok l ln _ (by omega)) (p := d i - p) (t := d j - t) (by omega) (by omega)
      (by omega) ?_ ?_ fun l ln r ri e => ?_
    · rw [Nat.sub_sub_self pi]; exact e₀
    · rw [Nat.sub_sub_self tj]; exact e₁
    · have := only l ln (d i - r) (by omega) e
      omega

/- **A vertex with neighbours on two rungs** (part of the proof of 10.1 in the reference). In a
Berge graph, let `v` be a vertex outside a prism without neighbours on rung `k`. Let `v` be adjacent
to a vertex of `i` and to one of `j` that are neither both first ends nor both last ends. Then at
least two corners of each triangle are neighbours of `v`, or its neighbours on the prism are the
ends of an edge of `i` and the ends of an edge of `j`.

Source: [M. Chudnovsky, N. Robertson, P. Seymour and R. Thomas, *The strong perfect graph theorem*
(10.1)][chudnovsky2006strong]. -/
theorem Prism.vertex_two_rungs (hG : IsBerge G) (h : Prism G d w) {i j k : Fin 3} (ij : i ≠ j)
    (ik : i ≠ k) (jk : j ≠ k) {v : V} (off : ∀ i, ∀ s ≤ d i, v ≠ w i s)
    (none : ∀ s ≤ d k, ¬G.Adj v (w k s)) {s t : ℕ}
    (sp : Spread d (fun i s => G.Adj v (w i s)) i j s t) :
    ((∃ i j, i ≠ j ∧ G.Adj v (w i 0) ∧ G.Adj v (w j 0)) ∧
      ∃ i j, i ≠ j ∧ G.Adj v (w i (d i)) ∧ G.Adj v (w j (d j))) ∨ SeesTwoEdges G d w v i j := by
  obtain ⟨-, si, tj, vs, vt, n₁, n₂⟩ := sp
  -- on a rung the vertex sees a second vertex
  have second {i j : Fin 3} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) {s t : ℕ} (si : s ≤ d i)
      (tj : t ≤ d j) (vs : G.Adj v (w i s)) (vt : G.Adj v (w j t)) (n₁ : ¬(s = 0 ∧ t = 0))
      (n₂ : ¬(s = d i ∧ t = d j)) : ∃ s' ≤ d i, G.Adj v (w i s') ∧ s' ≠ s := by
    by_contra! all
    exact h.not_single hG ij ik jk (inducedSeq_zero G v) (fun _ _ => off) (fun _ _ => none) si tj
      vs vt n₁ n₂ fun _ _ q qi e => all q qi e
  obtain ⟨p, q, ps, sq, qi, vp, vq, spani⟩ := exists_span (P := fun r => G.Adj v (w i r)) si vs
  obtain ⟨x, y, xt, ty, yj, vx, vy, spanj⟩ := exists_span (P := fun r => G.Adj v (w j r)) tj vt
  obtain ⟨s', si', vs', ss'⟩ := second ij ik jk si tj vs vt n₁ n₂
  obtain ⟨t', tj', vt', tt'⟩ := second ij.symm jk ik tj si vt vs (fun e => n₁ ⟨e.2, e.1⟩)
    fun e => n₂ ⟨e.2, e.1⟩
  have i₁ := spani s si vs
  have i₂ := spani s' si' vs'
  have j₁ := spanj t tj vt
  have j₂ := spanj t' tj' vt'
  by_cases gapi : p + 2 ≤ q
  · refine Or.inl ⟨h.two_first hG ij ik jk gapi qi (t := x) (by omega) vp vq vx, ?_⟩
    obtain ⟨a, b, ab, ea, eb⟩ := h.flip.two_first hG ij ik jk (v := v) (p := d i - q)
      (q := d i - p) (t := d j - y) (by omega) (by omega) (by omega)
      (by rw [Nat.sub_sub_self qi]; exact vq) (by rw [Nat.sub_sub_self (by omega)]; exact vp)
      (by rw [Nat.sub_sub_self yj]; exact vy)
    exact ⟨a, b, ab, ea, eb⟩
  by_cases gapj : x + 2 ≤ y
  · refine Or.inl ⟨h.two_first hG ij.symm jk ik gapj yj (t := p) (by omega) vx vy vp, ?_⟩
    obtain ⟨a, b, ab, ea, eb⟩ := h.flip.two_first hG ij.symm jk ik (v := v) (p := d j - y)
      (q := d j - x) (t := d i - q) (by omega) (by omega) (by omega)
      (by rw [Nat.sub_sub_self yj]; exact vy) (by rw [Nat.sub_sub_self (by omega)]; exact vx)
      (by rw [Nat.sub_sub_self qi]; exact vq)
    exact ⟨a, b, ab, ea, eb⟩
  obtain rfl : q = p + 1 := by omega
  obtain rfl : y = x + 1 := by omega
  refine Or.inr ⟨p, x, by omega, by omega, fun r z zr => ⟨fun e => ?_, ?_⟩⟩
  · rcases Prism.index_cases i j k ij ik jk r with rfl | rfl | rfl
    · have := spani z zr e
      exact Or.inl ⟨rfl, by omega⟩
    · have := spanj z zr e
      exact Or.inr ⟨rfl, by omega⟩
    · exact (none z zr e).elim
  · rintro (⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩)
    exacts [vp, vq, vx, vy]

/- **A vertex with neighbours on three rungs** (part of the proof of 10.1 in the reference). In a
Berge graph, let a vertex have a neighbour on every rung of a prism, but be adjacent to at most one
first end. Then on at least two of the rungs its only neighbour is the last end.

Source: [M. Chudnovsky, N. Robertson, P. Seymour and R. Thomas, *The strong perfect graph theorem*
(10.1)][chudnovsky2006strong]. -/
theorem Prism.vertex_three_rungs (hG : IsBerge G) (h : Prism G d w) {v : V}
    (few : ¬∃ i j, i ≠ j ∧ G.Adj v (w i 0) ∧ G.Adj v (w j 0))
    (sees : ∀ i, ∃ s ≤ d i, G.Adj v (w i s)) :
    ∃ i j k, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ (∀ s ≤ d i, G.Adj v (w i s) → s = d i) ∧
      ∀ s ≤ d j, G.Adj v (w j s) → s = d j := by
  have two (i j : Fin 3) (ij : i ≠ j) : (∀ s ≤ d i, G.Adj v (w i s) → s = d i) ∨
      ∀ s ≤ d j, G.Adj v (w j s) → s = d j := by
    by_contra! q
    obtain ⟨⟨p, pi, vp, p'⟩, ⟨q, qj, vq, q'⟩⟩ := q
    obtain ⟨k, ik, jk⟩ := Prism.other_index i j ij
    obtain ⟨t, tk, vt⟩ := sees k
    exact few (h.three_first hG ij ik jk (by omega) (by omega) tk vp vq vt)
  rcases two 0 1 (by decide) with a | a
  · rcases two 1 2 (by decide) with b | b
    · exact ⟨0, 1, 2, by decide, by decide, by decide, a, b⟩
    · exact ⟨0, 2, 1, by decide, by decide, by decide, a, b⟩
  · rcases two 0 2 (by decide) with b | b
    · exact ⟨1, 0, 2, by decide, by decide, by decide, a, b⟩
    · exact ⟨1, 2, 0, by decide, by decide, by decide, a, b⟩

/- **From a rung to a triangle** (following step (2) in the proof of 10.1 in the reference). In a
Berge graph take an induced path with at least one edge outside a prism. Suppose that its vertices
before the last one have neighbours on the prism only on rung `i`, and its vertices after the first
one only among the first ends. If the first vertex has a neighbour on `i` other than the first end,
and the last vertex is adjacent to the first end of `j`, then the last vertex is also adjacent to
the first end of `k`.

Source: [M. Chudnovsky, N. Robertson, P. Seymour and R. Thomas, *The strong perfect graph theorem*
(10.1, proof, step (2))][chudnovsky2006strong]. -/
theorem Prism.rung_and_triangle (hG : IsBerge G) (h : Prism G d w) {i j k : Fin 3} (ij : i ≠ j)
    (ik : i ≠ k) (jk : j ≠ k) {f : ℕ → V} {n : ℕ} (line : InducedSeq G f n) (n0 : 0 < n)
    (off : ∀ l ≤ n, ∀ p, ∀ s ≤ d p, f l ≠ w p s)
    (before : ∀ l < n, ∀ p, ∀ s ≤ d p, G.Adj (f l) (w p s) → p = i)
    (after : ∀ l, 0 < l → l ≤ n → ∀ p, ∀ s ≤ d p, G.Adj (f l) (w p s) → s = 0) {s : ℕ}
    (s0 : 0 < s) (si : s ≤ d i) (e₀ : G.Adj (f 0) (w i s)) (e₁ : G.Adj (f n) (w j 0)) :
    G.Adj (f n) (w k 0) := by
  have di := h.pos i
  have dj := h.pos j
  have dk := h.pos k
  by_contra na
  obtain ⟨y, yi, vy, high⟩ := exists_greatest_index (b := d i) (P := fun r => G.Adj (f 0) (w i r))
    ⟨s, si, e₀⟩
  have sy : s ≤ y := by
    by_contra lt
    exact high s (by omega) si e₀
  have seej (l : ℕ) (ln : l ≤ n) (q : ℕ) (qj : q ≤ d j) (e : G.Adj (f l) (w j q)) : q = 0 := by
    by_cases l' : l < n
    · exact (ij (before l l' j q qj e).symm).elim
    · exact after l (by omega) ln j q qj e
  have seek (l : ℕ) (ln : l ≤ n) (q : ℕ) (qk : q ≤ d k) : ¬G.Adj (f l) (w k q) := by
    intro e
    by_cases l' : l < n
    · exact ik (before l l' k q qk e).symm
    · obtain rfl : l = n := by omega
      rw [after l n0 ln k q qk e] at e
      exact na e
  have r := h.flip.link hG ij.symm jk ik (a := d j - 1) (b := d i - y) (c := d j + 1)
    (J := segSet f 0 n) (v := w j 0) (by omega) (by omega) (by omega)
    (preconnected_union (line.segment_preconnected (Nat.zero_le n) le_rfl)
      ((h.flip.seq i).segment_preconnected (Nat.zero_le _) (by omega)) ⟨0, le_rfl, by omega, rfl⟩
      ⟨d i - y, by omega, le_rfl, rfl⟩ (by
        change G.Adj (f 0) (w i (d i - (d i - y)))
        rw [Nat.sub_sub_self yi]; exact vy))
    (by
      rintro _ ⟨l, -, ln, rfl⟩ q qj qa
      refine ⟨off l ln j _ (by omega), fun e => ?_⟩
      have := seej l ln _ (by omega) e
      omega)
    (by
      rintro _ ⟨l, -, ln, rfl⟩ q qk
      exact ⟨off l ln k _ (by omega), seek l ln _ (by omega)⟩)
    ⟨d j - 1, le_rfl, ((h.seq j).adj_iff (by omega) (by omega)).mpr (by omega)⟩
    (Or.inl ⟨f n, ⟨n, Nat.zero_le n, le_rfl, rfl⟩, e₁.symm⟩)
    (Or.inl ⟨d k, le_rfl, by
      rw [Nat.sub_self]
      exact (h.apart j k jk 0 (by omega) 0 (by omega)).2.mpr (Or.inl ⟨rfl, rfl⟩)⟩)
  have ni : ¬G.Adj (w j 0) (w i (d i - 0)) := fun e => by
    have := (h.apart j i ij.symm 0 (by omega) (d i - 0) (by omega)).2.mp e; omega
  have nk : ¬G.Adj (w j 0) (w k (d k - 0)) := fun e => by
    have := (h.apart j k jk 0 (by omega) (d k - 0) (by omega)).2.mp e; omega
  rcases r with r | r | r
  exacts [ni r.2, nk r.2, ni r.1]

section Triangles

variable {f : ℕ → V} {n : ℕ} (line : InducedSeq G f n) (off : ∀ l ≤ n, ∀ p, ∀ s ≤ d p, f l ≠ w p s)
  (first : ∀ l < n, ∀ p, ∀ s ≤ d p, G.Adj (f l) (w p s) → s = 0)
  (last : ∀ l, 0 < l → l ≤ n → ∀ p, ∀ s ≤ d p, G.Adj (f l) (w p s) → s = d p)
include line off first last

omit first in
/-- The first end of rung `i` can be put in front of a path outside the prism whose first vertex,
and no other, is adjacent to it. -/
private theorem Prism.from_first (h : Prism G d w) {i : Fin 3} (e₀ : G.Adj (f 0) (w i 0)) :
    InducedSeq G (seqCons (w i 0) f) (n + 1) :=
  line.precede fun l ln => ⟨(off l ln i 0 (Nat.zero_le _)).symm, fun e => by
    by_contra l0
    have := last l (by omega) ln i 0 (Nat.zero_le _) e.symm
    have := h.pos i
    omega, fun e => by rw [e]; exact e₀.symm⟩

/-- In a Berge graph, let a path between the two triangles of a prism start at a neighbour of the
first end of a rung and end at a neighbour of the last end of the same rung. Then the lengths of the
path and of this rung have the same parity. -/
private theorem Prism.even_same (hG : IsBerge G) (h : Prism G d w) (n0 : 0 < n) {i : Fin 3}
    (e₀ : G.Adj (f 0) (w i 0)) (e₁ : G.Adj (f n) (w i (d i))) : Even (n + d i) := by
  have di := h.pos i
  have back := (h.seq i).snoc (z := f n) (fun s si => (off n le_rfl i s si).symm) fun s si =>
    ⟨fun e => last n n0 le_rfl i s si e.symm, fun e => by rw [e]; exact e₁.symm⟩
  obtain ⟨k, hk⟩ := hG.even_add (h.from_first line off last e₀) back (by omega) (by omega)
    (by rw [joinSeq_left (Nat.zero_le _)]; rfl) (by rw [joinSeq_right (by omega)]; rfl)
    fun a b a0 an b0 bd => by
      obtain ⟨a, rfl⟩ : ∃ x, a = x + 1 := ⟨a - 1, by omega⟩
      rw [joinSeq_left (by omega)]
      refine ⟨off a (by omega) i b (by omega), fun e => ?_⟩
      have := first a (by omega) i b (by omega) e
      omega
  exact ⟨k - 1, by omega⟩

/-- In a Berge graph, let a path between the two triangles of a prism start at a neighbour of the
first end of `i` and end at a neighbour of the last end of `j`. If its first vertex is not adjacent
to the first end of `j`, then the path and rung `j` have lengths of different parities. -/
private theorem Prism.odd_other (hG : IsBerge G) (h : Prism G d w) (n0 : 0 < n) {i j : Fin 3}
    (ij : i ≠ j) (e₀ : G.Adj (f 0) (w i 0)) (e₁ : G.Adj (f n) (w j (d j)))
    (na : ¬G.Adj (f 0) (w j 0)) : Odd (n + d j) := by
  have di := h.pos i
  have dj := h.pos j
  obtain ⟨u, around, u0, us, ue⟩ := (h.seq j).exists_caps (x := w i 0) (z := f n)
    (off n le_rfl i 0 (Nat.zero_le _)).symm
    (fun e => by have := last n n0 le_rfl i 0 (Nat.zero_le _) e.symm; omega)
    (fun s sj => (h.apart j i ij.symm s sj 0 (Nat.zero_le _)).1)
    (fun s sj => by rw [(h.apart j i ij.symm s sj 0 (Nat.zero_le _)).2]; omega)
    (fun s sj => (off n le_rfl j s sj).symm) fun s sj =>
      ⟨fun e => last n n0 le_rfl j s sj e.symm, fun e => by rw [e]; exact e₁.symm⟩
  obtain ⟨k, hk⟩ := hG.even_add (h.from_first line off last e₀) around (by omega) (by omega) u0 ue
    fun a b a0 an b0 bd => by
      obtain ⟨a, rfl⟩ : ∃ x, a = x + 1 := ⟨a - 1, by omega⟩
      obtain ⟨b, rfl⟩ : ∃ x, b = x + 1 := ⟨b - 1, by omega⟩
      change f a ≠ u (b + 1) ∧ ¬G.Adj (f a) (u (b + 1))
      rw [us b (by omega)]
      refine ⟨off a (by omega) j b (by omega), fun e => ?_⟩
      obtain rfl := first a (by omega) j b (by omega) e
      by_cases a' : a = 0
      · rw [a'] at e
        exact na e
      · have := last a (by omega) (by omega) j 0 (by omega) e
        omega
  exact ⟨k - 2, by omega⟩

/-- In a Berge graph, let a path between the two triangles of a prism start at a neighbour of the
first end of `i` and end at a neighbour of the last end of `j`. If the path has no edge to the two
ends of `k`, then the lengths of the path and of rung `k` have the same parity. -/
private theorem Prism.even_third (hG : IsBerge G) (h : Prism G d w) (n0 : 0 < n) {i j k : Fin 3}
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (e₀ : G.Adj (f 0) (w i 0))
    (e₁ : G.Adj (f n) (w j (d j))) (na : ¬G.Adj (f 0) (w k 0)) (nb : ¬G.Adj (f n) (w k (d k))) :
    Even (n + d k) := by
  have di := h.pos i
  have dj := h.pos j
  have dk := h.pos k
  obtain ⟨v, back, vs, vj⟩ := (h.seq k).exists_snoc (z := w j (d j))
    (fun s sk => (h.apart k j jk.symm s sk _ le_rfl).1) fun s sk => by
      rw [(h.apart k j jk.symm s sk _ le_rfl).2]; omega
  -- a vertex of the extended rung is on `k`, or it is the last end of `j`
  have both {P : V → ℕ → Prop} (a : ∀ s ≤ d k, P (w k s) s) (b : P (w j (d j)) (d k + 1)) :
      ∀ s ≤ d k + 1, P (v s) s := fun s hs => by
    by_cases sk : s ≤ d k
    · rw [vs s sk]; exact a s sk
    · obtain rfl : s = d k + 1 := by omega
      rw [vj]; exact b
  obtain ⟨u, around, u0, us, ue⟩ := back.exists_caps (x := w i 0) (z := f n)
    (off n le_rfl i 0 (Nat.zero_le _)).symm
    (fun e => by have := last n n0 le_rfl i 0 (Nat.zero_le _) e.symm; omega)
    (both (P := fun x _ => x ≠ w i 0) (fun s sk => (h.apart k i ik.symm s sk 0 (Nat.zero_le _)).1)
      (h.apart j i ij.symm _ le_rfl 0 (Nat.zero_le _)).1)
    (both (P := fun x s => G.Adj x (w i 0) ↔ s = 0)
      (fun s sk => by rw [(h.apart k i ik.symm s sk 0 (Nat.zero_le _)).2]; omega)
      (by rw [(h.apart j i ij.symm _ le_rfl 0 (Nat.zero_le _)).2]; omega))
    (both (P := fun x _ => x ≠ f n) (fun s sk => (off n le_rfl k s sk).symm)
      (off n le_rfl j _ le_rfl).symm)
    (both (P := fun x s => G.Adj x (f n) ↔ s = d k + 1)
      (fun s sk => iff_of_false (fun e => by
        have := last n n0 le_rfl k s sk e.symm
        rw [this] at e
        exact nb e.symm) (by omega))
      (iff_of_true e₁.symm rfl))
  obtain ⟨x, hx⟩ := hG.even_add (h.from_first line off last e₀) around (by omega) (by omega) u0 ue
    fun a b a0 an b0 bd => by
      obtain ⟨a, rfl⟩ : ∃ x, a = x + 1 := ⟨a - 1, by omega⟩
      obtain ⟨b, rfl⟩ : ∃ x, b = x + 1 := ⟨b - 1, by omega⟩
      change f a ≠ u (b + 1) ∧ ¬G.Adj (f a) (u (b + 1))
      rw [us b (by omega)]
      refine both (P := fun x _ => f a ≠ x ∧ ¬G.Adj (f a) x) (fun s sk => ?_) ?_ b (by omega)
      · refine ⟨off a (by omega) k s sk, fun e => ?_⟩
        obtain rfl := first a (by omega) k s sk e
        by_cases a' : a = 0
        · rw [a'] at e
          exact na e
        · have := last a (by omega) (by omega) k 0 (by omega) e
          omega
      · refine ⟨off a (by omega) j _ le_rfl, fun e => ?_⟩
        have := first a (by omega) j _ le_rfl e
        omega
  exact ⟨x - 2, by omega⟩

/- **Between the triangles** (following step (3) in the proof of 10.1 in the reference). In a Berge
graph take an induced path with at least one edge outside a prism. Suppose that its vertices before
the last one have neighbours on the prism only among the first ends, and its vertices after the
first one only among the last ends. Let the first vertex be adjacent to the first end of `i`, and
the last vertex to the last end of `j`. Then one of two cases holds. The first vertex is adjacent to
the first end of `j` too and the last vertex to the last end of `i`, and the path has edges to both
ends of `k` or to neither of them. Or the two cross-edges, to the first end of `j` and to the last
end of `i`, are both missing, and the path has an edge to exactly one end of `k`.

Source: [M. Chudnovsky, N. Robertson, P. Seymour and R. Thomas, *The strong perfect graph theorem*
(10.1, proof, step (3))][chudnovsky2006strong]. -/
theorem Prism.triangles (hG : IsBerge G) (h : Prism G d w) (n0 : 0 < n) {i j k : Fin 3}
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (e₀ : G.Adj (f 0) (w i 0))
    (e₁ : G.Adj (f n) (w j (d j))) :
    G.Adj (f 0) (w j 0) ∧ G.Adj (f n) (w i (d i)) ∧
        (G.Adj (f 0) (w k 0) ↔ G.Adj (f n) (w k (d k))) ∨
      ¬G.Adj (f 0) (w j 0) ∧ ¬G.Adj (f n) (w i (d i)) ∧
        (G.Adj (f 0) (w k 0) ↔ ¬G.Adj (f n) (w k (d k))) := by
  have pij := h.even_iff hG i j
  have pik := h.even_iff hG i k
  -- the statement on parity read from the other end
  have other {p q : Fin 3} (pq : p ≠ q) (a : G.Adj (f 0) (w p 0)) (b : G.Adj (f n) (w q (d q)))
      (nb : ¬G.Adj (f n) (w p (d p))) : Odd (n + d p) := by
    refine h.flip.odd_other (f := fun l => f (n - l)) line.reverse
      (fun l ln p s sp => off _ (by omega) p _ (by omega)) (fun l ln p s sp e => ?_)
      (fun l l0 ln p s sp e => ?_) hG n0 (i := q) (j := p) pq.symm b ?_ nb
    · have := last (n - l) (by omega) (by omega) p (d p - s) (by omega) e
      omega
    · have := first (n - l) (by omega) p (d p - s) (by omega) e
      omega
    · rw [Nat.sub_self, Nat.sub_self]
      exact a
  rcases Nat.even_or_odd (n + d i) with ev | od
  · have evj : Even (n + d j) := by rw [Nat.even_add] at ev ⊢; rw [ev, pij]
    have evk : Even (n + d k) := by rw [Nat.even_add] at ev ⊢; rw [ev, pik]
    have aj : G.Adj (f 0) (w j 0) := by
      by_contra q
      exact Nat.not_even_iff_odd.mpr (h.odd_other line off first last hG n0 ij e₀ e₁ q) evj
    have bi : G.Adj (f n) (w i (d i)) := by
      by_contra q
      exact Nat.not_even_iff_odd.mpr (other ij e₀ e₁ q) ev
    refine Or.inl ⟨aj, bi, fun a => ?_, fun b => ?_⟩
    · by_contra q
      exact Nat.not_even_iff_odd.mpr (other jk.symm a e₁ q) evk
    · by_contra q
      exact Nat.not_even_iff_odd.mpr (h.odd_other line off first last hG n0 ik e₀ b q) evk
  · have nev : ¬Even (n + d i) := Nat.not_even_iff_odd.mpr od
    have nj : ¬Even (n + d j) := by rw [Nat.even_add] at nev ⊢; rwa [← pij]
    have nk : ¬Even (n + d k) := by rw [Nat.even_add] at nev ⊢; rwa [← pik]
    refine Or.inr ⟨fun a => nj (h.even_same line off first last hG n0 a e₁),
      fun b => nev (h.even_same line off first last hG n0 e₀ b),
      fun a b => nk (h.even_same line off first last hG n0 a b), fun b => ?_⟩
    by_contra a
    exact nk (h.even_third line off first last hG n0 ij ik jk e₀ e₁ a b)

end Triangles

section TwoRungs

variable {f : ℕ → V} {n : ℕ} {i j k : Fin 3}

/-- In a Berge graph take an induced path with at least one edge outside a prism. Suppose that its
vertices before the last one have neighbours on the prism only on rung `i`, and its vertices after
the first one only on rung `j`. Let its first vertex have a neighbour on `i` and its last vertex one
on `j`, neither both first ends nor both last ends. Then the neighbours of the first vertex on `i`
are the two ends of an edge. -/
private theorem Prism.pair_on_rung (hG : IsBerge G) (h : Prism G d w) (ij : i ≠ j) (ik : i ≠ k)
    (jk : j ≠ k) (line : InducedSeq G f n) (n0 : 0 < n)
    (off : ∀ l ≤ n, ∀ p, ∀ s ≤ d p, f l ≠ w p s)
    (before : ∀ l < n, ∀ p, ∀ s ≤ d p, G.Adj (f l) (w p s) → p = i)
    (after : ∀ l, 0 < l → l ≤ n → ∀ p, ∀ s ≤ d p, G.Adj (f l) (w p s) → p = j) {s t : ℕ}
    (si : s ≤ d i) (tj : t ≤ d j) (e₀ : G.Adj (f 0) (w i s)) (e₁ : G.Adj (f n) (w j t))
    (n₁ : ¬(s = 0 ∧ t = 0)) (n₂ : ¬(s = d i ∧ t = d j)) :
    ∃ p < d i, ∀ r ≤ d i, G.Adj (f 0) (w i r) ↔ r = p ∨ r = p + 1 := by
  have dj := h.pos j
  have nok (l : ℕ) (ln : l ≤ n) (r : ℕ) (rk : r ≤ d k) : ¬G.Adj (f l) (w k r) := fun e => by
    by_cases l' : l < n
    · exact ik (before l l' k r rk e).symm
    · exact jk (after l (by omega) ln k r rk e).symm
  have noi (l : ℕ) (l0 : 0 < l) (ln : l ≤ n) (r : ℕ) (ri : r ≤ d i) : ¬G.Adj (f l) (w i r) :=
    fun e => ij (after l l0 ln i r ri e)
  obtain ⟨p, q, ps, sq, qi, vp, vq, span⟩ :=
    exists_span (P := fun r => G.Adj (f 0) (w i r)) si e₀
  have pi : p ≤ d i := ps.trans si
  have ne : p ≠ q := fun pq =>
    h.not_single hG ij ik jk line off nok si tj e₀ e₁ n₁ n₂ fun l ln r ri e => by
      by_cases l0 : l = 0
      · rw [l0] at e
        have := span r ri e
        omega
      · exact (noi l (by omega) ln r ri e).elim
  -- with a gap the first vertex would see the corner of another rung
  have near : q = p + 1 := by
    by_contra gap
    have corner {w' : Fin 3 → ℕ → V} (h' : Prism G d w')
        (off' : ∀ l ≤ n, ∀ p, ∀ s ≤ d p, f l ≠ w' p s)
        (noi' : ∀ l, 0 < l → l ≤ n → ∀ r ≤ d i, ¬G.Adj (f l) (w' i r))
        (nok' : ∀ l ≤ n, ∀ r ≤ d k, ¬G.Adj (f l) (w' k r)) (noj' : ¬G.Adj (f 0) (w' j 0))
        {p q t : ℕ} (pq : p + 2 ≤ q) (qi : q ≤ d i) (tj : t < d j) (vp : G.Adj (f 0) (w' i p))
        (vq : G.Adj (f 0) (w' i q)) (e₁ : G.Adj (f n) (w' j t)) : False := by
      have r := h'.link hG ij ik jk (a := p) (b := t) (c := q) (J := segSet f 1 n) (v := f 0) pq
        (by omega) tj
        (preconnected_union (line.segment_preconnected n0 le_rfl)
          ((h'.seq j).segment_preconnected (Nat.zero_le t) tj.le) ⟨n, n0, le_rfl, rfl⟩
          ⟨t, Nat.zero_le t, le_rfl, rfl⟩ e₁)
        (by
          rintro _ ⟨l, l1, ln, rfl⟩ r ri -
          exact ⟨off' l ln i r ri, noi' l l1 ln r ri⟩)
        (by
          rintro _ ⟨l, l1, ln, rfl⟩ r rk
          exact ⟨off' l ln k r rk, nok' l ln r rk⟩)
        ⟨p, le_rfl, vp⟩ (Or.inl ⟨f 1, ⟨1, le_rfl, n0, rfl⟩, line.adj_succ n0⟩)
        (Or.inr ⟨q, le_rfl, qi, vq⟩)
      rcases r with r | r | r
      exacts [noj' r.2, nok' 0 (Nat.zero_le n) 0 (Nat.zero_le _) r.2, noj' r.1]
    have noj (r : ℕ) (rj : r ≤ d j) : ¬G.Adj (f 0) (w j r) := fun e =>
      ij (before 0 n0 j r rj e).symm
    by_cases t' : t < d j
    · exact corner h off noi nok (noj 0 (by omega)) (p := p) (q := q) (by omega) qi t' vp vq e₁
    · refine corner h.flip (fun l ln p r rp => off l ln p _ (by omega))
        (fun l l0 ln r ri => noi l l0 ln _ (by omega)) (fun l ln r rk => nok l ln _ (by omega))
        (noj _ (by omega)) (p := d i - q) (q := d i - p) (t := d j - t) (by omega) (by omega)
        (by omega) ?_ ?_ ?_
      · rw [Nat.sub_sub_self qi]; exact vq
      · rw [Nat.sub_sub_self pi]; exact vp
      · rw [Nat.sub_sub_self tj]; exact e₁
  refine ⟨p, by omega, fun r ri => ⟨fun e => ?_, ?_⟩⟩
  · have := span r ri e
    omega
  · rintro (rfl | rfl)
    · exact vp
    · rw [← near]; exact vq

/- **Between two rungs** (following the end of the proof of 10.1 in the reference). In a Berge
graph take an induced path with at least one edge outside a prism. Suppose that its vertices before
the last one have neighbours on the prism only on rung `i`, and its vertices after the first one
only on rung `j`. Let its first vertex have a neighbour on `i` and its last vertex one on `j`,
neither both first ends nor both last ends. Then the neighbours of the first vertex on `i` are the
two ends of an edge, and so are those of the last vertex on `j`.

Source: [M. Chudnovsky, N. Robertson, P. Seymour and R. Thomas, *The strong perfect graph theorem*
(10.1, end of the proof)][chudnovsky2006strong]. -/
theorem Prism.between_rungs (hG : IsBerge G) (h : Prism G d w) (ij : i ≠ j) (ik : i ≠ k)
    (jk : j ≠ k) (line : InducedSeq G f n) (n0 : 0 < n)
    (off : ∀ l ≤ n, ∀ p, ∀ s ≤ d p, f l ≠ w p s)
    (before : ∀ l < n, ∀ p, ∀ s ≤ d p, G.Adj (f l) (w p s) → p = i)
    (after : ∀ l, 0 < l → l ≤ n → ∀ p, ∀ s ≤ d p, G.Adj (f l) (w p s) → p = j) {s t : ℕ}
    (si : s ≤ d i) (tj : t ≤ d j) (e₀ : G.Adj (f 0) (w i s)) (e₁ : G.Adj (f n) (w j t))
    (n₁ : ¬(s = 0 ∧ t = 0)) (n₂ : ¬(s = d i ∧ t = d j)) :
    (∃ p < d i, ∀ r ≤ d i, G.Adj (f 0) (w i r) ↔ r = p ∨ r = p + 1) ∧
      ∃ q < d j, ∀ r ≤ d j, G.Adj (f n) (w j r) ↔ r = q ∨ r = q + 1 := by
  refine ⟨h.pair_on_rung hG ij ik jk line n0 off before after si tj e₀ e₁ n₁ n₂, ?_⟩
  exact h.pair_on_rung hG ij.symm jk ik line.reverse n0 (fun l ln => off _ (by omega))
    (fun l ln p r rp e => after (n - l) (by omega) (by omega) p r rp e)
    (fun l l0 ln p r rp e => before (n - l) (by omega) p r rp e) tj si e₁
    (by rw [Nat.sub_self]; exact e₀) (fun e => n₁ ⟨e.2, e.1⟩) fun e => n₂ ⟨e.2, e.1⟩

end TwoRungs

end SimpleGraph.Berge
