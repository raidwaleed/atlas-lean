/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.Berge.Slender
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.Interval.Set.Defs

/-! # Holes meeting antipaths and antiholes in Berge graphs

In a Berge graph, let an antipath with an odd number of inner vertices, at least three, join two
consecutive vertices of a hole with at least six vertices. Suppose that some vertex is adjacent to
all vertices of the antipath, but to no further vertex of the hole. Then at most one further vertex
of the hole is adjacent to all inner vertices of the antipath, or to all but the first one, or to
all but the last one, and this vertex is next to the chosen edge (3.3 of the reference).

A Berge graph is slender if neither the graph nor its complement contains a long prism, a double
diamond or the line graph of some bipartite subdivision of `K₄`. In a slender graph the same holds
without the common neighbour (15.6). It follows that a hole and an antihole with at least five
vertices each have at most two vertices in common there (15.7).

## References

* [M. Chudnovsky, N. Robertson, P. Seymour and R. Thomas, *The strong perfect graph
  theorem*][chudnovsky2006strong]
-/

public section

namespace SimpleGraph.Berge

open SimpleGraph.Berge.Internal

variable {V : Type*} {G : SimpleGraph V}

/-- A hole with at least six vertices and an antipath with an odd number `m ≥ 3` of inner vertices
that joins `c 0` to `c 1`. -/
private structure Conf (G : SimpleGraph V) (c q : ℕ → V) (n m : ℕ) : Prop where
  hole : InducedHole G c n
  six : 6 ≤ n
  anti : InducedSeq Gᶜ q (m + 1)
  start : q 0 = c 0
  stop : q (m + 1) = c 1
  odd : Odd m
  three : 3 ≤ m

/-- The vertices of `q` from position `a` to position `b` are neighbours of the vertex. -/
private def Sees (G : SimpleGraph V) (q : ℕ → V) (a b : ℕ) (v : V) : Prop :=
  ∀ k, a ≤ k → k ≤ b → G.Adj v (q k)

/-- A vertex is complete to the part of `q` from position `a` to position `b` exactly when all
vertices of this part are neighbours of it. -/
private theorem complete_iff_sees {q : ℕ → V} {a b : ℕ} (ab : a ≤ b) (v : V) :
    CompleteTo G {v | ∃ i ≤ b - a, q (a + i) = v} v ↔ Sees G q a b v := by
  constructor
  · intro e k ak kb
    exact (e (q k) ⟨k - a, by omega, by rw [show a + (k - a) = k by omega]⟩).symm
  · rintro e _ ⟨i, hi, rfl⟩
    exact (e (a + i) (by omega) (by omega)).symm

namespace Conf

variable {c q : ℕ → V} {n m : ℕ}

/-- In a slender graph, let the part of the antipath from `q a` to `q b` avoid the hole. Take two
vertices of the hole at distance `L`, where `2 ≤ L ≤ n - 2`, that are adjacent to this whole part,
while no vertex between them is. Then `L` is even. -/
private theorem gap (hG : Slender G) (h : Conf G c q n m) {a b s L : ℕ} (ab : a ≤ b)
    (bm : b ≤ m + 1) (off : ∀ i k, a ≤ k → k ≤ b → c i ≠ q k) (two : 2 ≤ L) (Ln : L + 2 ≤ n)
    (first : Sees G q a b (c s)) (last : Sees G q a b (c (s + L)))
    (none : ∀ i, s < i → i < s + L → ¬Sees G q a b (c i)) : Even L := by
  refine hG.even_gap (X := {v | ∃ i ≤ b - a, q (a + i) = v}) ((Set.finite_Iic _).image _)
    (h.anti.segment ab bm).preconnected (h.hole.shift s) ?_ two Ln
    ((complete_iff_sees ab _).mpr first) ((complete_iff_sees ab _).mpr last)
    fun i i0 iL e => none (s + i) (by omega) (by omega) ((complete_iff_sees ab _).mp e)
  rintro i ⟨k, hk, e⟩
  exact off (s + i) (a + k) (by omega) (by omega) e.symm

/-- Two vertices of the antipath that do not follow one another are adjacent. -/
private theorem qq (h : Conf G c q n m) {i j : ℕ} (ij : i + 2 ≤ j) (jm : j ≤ m + 1) :
    G.Adj (q i) (q j) := by
  by_contra e
  have := (h.anti i j (by omega) jm).2.mp ⟨(h.anti i j (by omega) jm).1, e⟩
  omega

/-- Two vertices of the hole that do not follow one another are not adjacent. -/
private theorem far (h : Conf G c q n m) {i j : ℕ} (ij : i + 2 ≤ j) (jn : j < n)
    (no : ¬(i = 0 ∧ j + 1 = n)) : Gᶜ.Adj (c i) (c j) :=
  ⟨h.hole.ne i j (by omega) jn, fun e => by
    have := (h.hole.adj i j (by omega) jn).mp e
    omega⟩

/-- In a Berge graph take a vertex of the hole other than `c 0`, `c 1` and the last one. If it is
adjacent to all inner vertices of the antipath but perhaps the last one, then it is adjacent to this
one, too. -/
private theorem stepA (hG : IsBerge G) (h : Conf G c q n m) {i : ℕ} (i2 : 2 ≤ i) (iN : i + 1 < n)
    (a : Sees G q 1 (m - 1) (c i)) : Sees G q 1 m (c i) := by
  have three := h.three
  have m0 : G.Adj (c 0) (q m) := by
    rw [← h.start]
    exact h.qq (by omega) (by omega)
  have last : G.Adj (c i) (q m) := by
    by_contra e
    obtain ⟨s, s0, sm, no⟩ :=
      hG.exists_inner_not_adj (h.anti.take (t := m) (by omega)) h.odd (by omega)
      (z := c i) (by rw [h.start]; exact h.far (by omega) (by omega) (by omega))
      ⟨fun r => (h.far (i := 0) (j := i) (by omega) (by omega) (by omega)).2
        (by rw [← r]; exact m0),
        fun r => e r.symm⟩
    exact no (a s (by omega) (by omega)).symm
  intro k k1 km
  by_cases eq : k = m
  · rw [eq]
    exact last
  · exact a k k1 (by omega)

/-- The configuration read backwards: the hole starts with `c 1` and `c 0`, and the antipath leads
from `c 1` to `c 0`. -/
private theorem reflect (h : Conf G c q n m) :
    Conf G (fun i => c (1 + (n - i % n))) (fun k => q (m + 1 - k)) n m where
  hole := (h.hole.shift 1).reverse
  six := h.six
  anti := h.anti.reverse
  start := by
    rw [Nat.zero_mod, Nat.sub_zero, Nat.sub_zero, h.stop, h.hole.periodic]
  stop := by
    have six := h.six
    rw [Nat.sub_self, h.start, Nat.mod_eq_of_lt (by omega), show 1 + (n - 1) = 0 + n by omega,
      h.hole.periodic]
  odd := h.odd
  three := h.three

/-- The position on the given hole of the vertex number `i` of the hole read backwards. -/
private theorem at_reflect {n i : ℕ} (iN : i < n) : 1 + (n - i % n) = n + 1 - i := by
  rw [Nat.mod_eq_of_lt iN]
  omega

/-- Adjacency to a part of the antipath read backwards, in terms of the given antipath. -/
private theorem sees_reflect {a b : ℕ} (am : a ≤ m + 1) (bm : b ≤ m + 1) (v : V) :
    Sees G (fun k => q (m + 1 - k)) a b v ↔ Sees G q (m + 1 - b) (m + 1 - a) v := by
  constructor
  · intro e k k1 k2
    have := e (m + 1 - k) (by omega) (by omega)
    dsimp only at this
    rwa [show m + 1 - (m + 1 - k) = k by omega] at this
  · intro e k k1 k2
    exact e (m + 1 - k) (by omega) (by omega)

/-- The mirror image of `stepA`. In a Berge graph take a vertex of the hole other than `c 0`, `c 1`
and `c 2`. If it is adjacent to all inner vertices of the antipath but perhaps the first one, then
it is adjacent to this one, too. -/
private theorem stepB (hG : IsBerge G) (h : Conf G c q n m) {i : ℕ} (i3 : 3 ≤ i) (iN : i < n)
    (b : Sees G q 2 m (c i)) : Sees G q 1 m (c i) := by
  have three := h.three
  have := h.reflect.stepA hG (i := n + 1 - i) (by omega) (by omega) (by
    rw [at_reflect (by omega), show n + 1 - (n + 1 - i) = i by omega,
      sees_reflect (by omega) (by omega), show m + 1 - (m - 1) = 2 by omega,
      show m + 1 - 1 = m by omega]
    exact b)
  rwa [at_reflect (by omega), show n + 1 - (n + 1 - i) = i by omega,
    sees_reflect (by omega) (by omega), show m + 1 - m = 1 by omega,
    show m + 1 - 1 = m by omega] at this

/-- In a Berge graph, `c 2` and the last vertex of the hole cannot both be adjacent to all inner
vertices of the antipath. -/
private theorem conflict₁ (hG : IsBerge G) (h : Conf G c q n m) (a : Sees G q 1 m (c 2))
    (b : Sees G q 1 m (c (n - 1))) : False := by
  have six := h.six
  have e0 : G.Adj (c 0) (c (n - 1)) :=
    (h.hole.adj 0 (n - 1) (by omega) (by omega)).mpr (Or.inr ⟨rfl, by omega⟩)
  have hr := inducedSeq_three (G := Gᶜ) (h.far (i := 0) (j := 2) (by omega) (by omega) (by omega))
    (h.far (i := 2) (j := n - 1) (by omega) (by omega) (by omega))
    (h.far (i := 1) (j := n - 1) (by omega) (by omega) (by omega)).symm e0.ne (h.hole.adj_succ 0).ne
    (h.hole.adj_succ 1).ne' (fun e => e.2 e0) (fun e => e.2 (h.hole.adj_succ 0))
    fun e => e.2 (h.hole.adj_succ 1).symm
  obtain ⟨x, hx⟩ := hG.compl.even_add h.anti hr (by have := h.three; omega) (by omega)
    h.start.symm h.stop.symm fun s t s0 sm t0 t3 => by
      obtain rfl | rfl : t = 1 ∨ t = 2 := by omega
      · have e : G.Adj (q s) (c 2) := (a s (by omega) (by omega)).symm
        exact ⟨e.ne, fun e' => e'.2 e⟩
      · have e : G.Adj (q s) (c (n - 1)) := (b s (by omega) (by omega)).symm
        exact ⟨e.ne, fun e' => e'.2 e⟩
  obtain ⟨y, hy⟩ := h.odd
  omega

/-- In a Berge graph it is impossible that the first inner vertex of the antipath is the only one
not adjacent to `c 2`, and the last inner vertex the only one not adjacent to the last vertex of the
hole. -/
private theorem conflict₂ (hG : IsBerge G) (h : Conf G c q n m) (b : Sees G q 2 m (c 2))
    (nb : Gᶜ.Adj (q 1) (c 2)) (a : Sees G q 1 (m - 1) (c (n - 1)))
    (na : Gᶜ.Adj (q m) (c (n - 1))) : False := by
  have six := h.six
  have three := h.three
  obtain ⟨u, line, u0, us⟩ := (h.anti.take (t := m) (by omega)).replace_first (z := c 2)
    fun s s0 sm => by
      by_cases s1 : s = 1
      · rw [s1]
        exact ⟨nb.ne', iff_of_true nb.symm rfl⟩
      · have := b s (by omega) sm
        exact ⟨this.ne, iff_of_false (fun e => e.2 this) s1⟩
  obtain ⟨s, s0, sm, no⟩ := hG.exists_inner_not_adj line h.odd (by omega) (z := c (n - 1))
    (by rw [u0]; exact h.far (by omega) (by omega) (by omega)) (by rw [us m (by omega)]; exact na)
  rw [us s s0] at no
  exact no (a s (by omega) (by omega)).symm

/-- In a slender graph let the antipath avoid the hole. If some vertex of the hole other than `c 0`,
`c 1` and the last one is adjacent to all inner vertices of the antipath but perhaps the last one,
then `c 2` is adjacent to all inner vertices. -/
private theorem low (hG : Slender G) (h : Conf G c q n m)
    (off : ∀ i k, 1 ≤ k → k ≤ m → c i ≠ q k) {i : ℕ} (i2 : 2 ≤ i) (iN : i + 1 < n)
    (a : Sees G q 1 (m - 1) (c i)) : Sees G q 1 m (c 2) := by
  have six := h.six
  have three := h.three
  obtain ⟨e₁, he₁⟩ := hG.berge.even_hole h.hole
  obtain ⟨e₂, he₂⟩ := h.odd
  classical
  -- the first vertex after `c 1` that sees all the inner vertices but the last one
  have ex : ∃ i, 2 ≤ i ∧ i + 1 < n ∧ Sees G q 1 (m - 1) (c i) := ⟨i, i2, iN, a⟩
  obtain ⟨j, hj⟩ : ∃ j, j = Nat.find ex := ⟨_, rfl⟩
  obtain ⟨j2, jN, aj⟩ := Nat.find_spec ex
  rw [← hj] at j2 jN aj
  have mini (k : ℕ) (k2 : 2 ≤ k) (kj : k < j) : ¬Sees G q 1 (m - 1) (c k) := fun e =>
    Nat.find_min ex (by omega) ⟨k2, by omega, e⟩
  have full := h.stepA hG.berge j2 jN aj
  by_cases eq : j = 2
  · rwa [← eq]
  exfalso
  have offA (i k : ℕ) (k1 : 1 ≤ k) (km : k ≤ m - 1) : c i ≠ q k := off i k k1 (by omega)
  have offB (i k : ℕ) (k2 : 2 ≤ k) (km : k ≤ m) : c i ≠ q k := off i k (by omega) km
  have sub {v : V} (e : Sees G q 1 m v) : Sees G q 1 (m - 1) v ∧ Sees G q 2 m v :=
    ⟨fun k k1 km => e k k1 (by omega), fun k k2 km => e k (by omega) km⟩
  have a1 : Sees G q 1 (m - 1) (c 1) := fun k k1 km => by
    rw [← h.stop]
    exact (h.qq (by omega) le_rfl).symm
  have b0 : Sees G q 2 m (c 0) := fun k k2 km => by
    rw [← h.start]
    exact h.qq (by omega) (by omega)
  have g1 := h.gap hG (a := 1) (b := m - 1) (s := 1) (L := j - 1) (by omega) (by omega) offA
    (by omega) (by omega) a1 (by rw [show 1 + (j - 1) = j by omega]; exact aj)
    fun k k1 kj => mini k (by omega) (by omega)
  obtain ⟨e₃, he₃⟩ := g1
  -- between `c 0` and it, exactly `c 2` sees all the inner vertices but the first one
  have b2 : Sees G q 2 m (c 2) := by
    by_contra no
    obtain ⟨x, hx⟩ := h.gap hG (a := 2) (b := m) (s := 0) (L := j) (by omega) (by omega) offB
      (by omega) (by omega) b0 (by rw [Nat.zero_add]; exact (sub full).2) fun k k0 kj e => by
        by_cases k1 : k = 1
        · have := e m (by omega) le_rfl
          rw [k1, ← h.stop] at this
          exact ((h.anti m (m + 1) (by omega) le_rfl).2.mpr rfl).2 this.symm
        by_cases k2 : k = 2
        · subst k2
          exact no e
        · exact mini k (by omega) (by omega) (sub (h.stepB hG.berge (by omega) (by omega) e)).1
    omega
  obtain rfl : j = 3 := by
    by_contra j3
    obtain ⟨x, hx⟩ := h.gap hG (a := 2) (b := m) (s := 2) (L := j - 2) (by omega) (by omega) offB
      (by omega) (by omega) b2 (by rw [show 2 + (j - 2) = j by omega]; exact (sub full).2)
      fun k k0 kj e =>
        mini k (by omega) (by omega) (sub (h.stepB hG.berge (by omega) (by omega) e)).1
    omega
  -- no vertex from `c 5` on sees all the inner vertices but the first one
  have high (k : ℕ) (k5 : 5 ≤ k) (kn : k < n) : ¬Sees G q 2 m (c k) := by
    intro e
    have e' := h.stepB hG.berge (by omega) kn e
    have := hG.antipath_across (p := fun t => c (k + t)) (q := q) (L := n + 3 - k) (s := n - k)
      (n := m) (h.hole.arc k (by omega)) (by omega) (by omega) h.anti
      (by rw [h.start, show k + (n - k) = 0 + n by omega, h.hole.periodic])
      (by rw [h.stop, show k + (n - k + 1) = 1 + n by omega, h.hole.periodic]) (by omega)
      (fun t t1 tm => e' t t1 tm) fun t t1 tm => by
        rw [show k + (n + 3 - k) = 3 + n by omega, h.hole.periodic]
        exact full t t1 tm
    obtain ⟨x, hx⟩ := this.1
    omega
  have b4 : Sees G q 2 m (c 4) := by
    by_contra no
    obtain ⟨x, hx⟩ := h.gap hG (a := 2) (b := m) (s := 3) (L := n - 3) (by omega) (by omega) offB
      (by omega) (by omega) (sub full).2
      (by rw [show 3 + (n - 3) = 0 + n by omega, h.hole.periodic]; exact b0) fun k k0 kj e => by
        by_cases k4 : k = 4
        · exact no (by rwa [← k4])
        · exact high k (by omega) (by omega) e
    omega
  have a4 := h.stepB hG.berge (by omega) (by omega) b4
  have last : Sees G q 1 (m - 1) (c (n - 1)) := by
    by_contra no
    obtain ⟨x, hx⟩ := h.gap hG (a := 1) (b := m - 1) (s := 4) (L := n - 3) (by omega) (by omega)
      offA (by omega) (by omega) (sub a4).1
      (by rw [show 4 + (n - 3) = 1 + n by omega, h.hole.periodic]; exact a1) fun k k0 kj e => by
        by_cases kn : k = n
        · have := e 1 le_rfl (by omega)
          rw [kn, ← Nat.zero_add n, h.hole.periodic, ← h.start] at this
          exact ((h.anti 0 1 (by omega) (by omega)).2.mpr rfl).2 this
        by_cases kn1 : k = n - 1
        · exact no (by rwa [← kn1])
        · exact high k (by omega) (by omega) (sub (h.stepA hG.berge (by omega) (by omega) e)).2
    omega
  refine h.conflict₂ hG.berge b2 ⟨(off 2 1 le_rfl (by omega)).symm, fun e => ?_⟩ last
    ⟨(off (n - 1) m (by omega) le_rfl).symm, fun e => ?_⟩
  · refine mini 2 le_rfl (by omega) fun k k1 km => ?_
    by_cases k1' : k = 1
    · rw [k1']
      exact e.symm
    · exact b2 k (by omega) (by omega)
  · refine high (n - 1) (by omega) (by omega) fun k k2 km => ?_
    by_cases km' : k = m
    · rw [km']
      exact e.symm
    · exact last k (by omega) (by omega)

/-- In a Berge graph, the case in which `c 2` is not adjacent to some inner vertex of the antipath.
The two facts `low` and `gap` on the vertices from `c 2` to the last one are assumed here, since 3.3
and 15.6 need different proofs of them. -/
private theorem one_side (hG : IsBerge G) (h : Conf G c q n m)
    (off : ∀ i k, 1 ≤ k → k ≤ m → c i ≠ q k) (no : ¬Sees G q 1 m (c 2))
    (low : ∀ i, 2 ≤ i → i + 1 < n → Sees G q 1 (m - 1) (c i) → Sees G q 1 m (c 2))
    (gap : Sees G q 2 m (c 2) → Sees G q 2 m (c (n - 1)) →
      ∃ k, 2 < k ∧ k + 1 < n ∧ Sees G q 2 m (c k)) :
    ∃ t, (t = 2 ∨ t + 1 = n) ∧ ∀ i, 2 ≤ i → i < n →
      (Sees G q 1 (m - 1) (c i) ∨ Sees G q 2 m (c i)) → i = t := by
  have six := h.six
  have three := h.three
  have onlyA (i : ℕ) (i2 : 2 ≤ i) (iN : i < n) (a : Sees G q 1 (m - 1) (c i)) : i + 1 = n := by
    by_contra lt
    exact no (low i i2 (by omega) a)
  have onlyB (i : ℕ) (i2 : 2 ≤ i) (iN : i < n) (b : Sees G q 2 m (c i)) : i = 2 ∨ i + 1 = n := by
    by_cases i3 : i = 2
    · exact Or.inl i3
    · exact Or.inr (onlyA i i2 iN fun k k1 km =>
        h.stepB hG (by omega) iN b k k1 (by omega))
  by_cases b2 : Sees G q 2 m (c 2)
  swap
  · refine ⟨n - 1, Or.inr (by omega), fun i i2 iN e => ?_⟩
    rcases e with e | e
    · have := onlyA i i2 iN e
      omega
    · rcases onlyB i i2 iN e with rfl | r
      · exact (b2 e).elim
      · omega
  refine ⟨2, Or.inl rfl, fun i i2 iN e => ?_⟩
  by_contra ne
  -- then the last vertex sees all inner vertices but the last one, and not that one
  have iN1 : i = n - 1 := by
    rcases e with e | e
    · have := onlyA i i2 iN e
      omega
    · have := onlyB i i2 iN e
      omega
  subst iN1
  have last : Sees G q 1 (m - 1) (c (n - 1)) := by
    rcases e with e | e
    · exact e
    · exact fun k k1 km => h.stepB hG (by omega) iN e k k1 (by omega)
  have not_last : ¬G.Adj (c (n - 1)) (q m) := by
    intro r
    obtain ⟨k, k2, kn, e⟩ := gap b2 fun k k2 km => by
      by_cases km' : k = m
      · rw [km']
        exact r
      · exact last k (by omega) (by omega)
    have := onlyB k (by omega) (by omega) e
    omega
  refine h.conflict₂ hG b2 ⟨(off 2 1 le_rfl (by omega)).symm, fun r => no fun k k1 km => ?_⟩ last
    ⟨(off (n - 1) m (by omega) le_rfl).symm, fun r => not_last r.symm⟩
  by_cases k1' : k = 1
  · rw [k1']
    exact r.symm
  · exact b2 k (by omega) km

/-- In a slender graph, two vertices that are adjacent to all inner vertices but the first one have
another one between them on the way around the hole. -/
private theorem gap_slender (hG : Slender G) (h : Conf G c q n m)
    (off : ∀ i k, 1 ≤ k → k ≤ m → c i ≠ q k) (b2 : Sees G q 2 m (c 2))
    (bn : Sees G q 2 m (c (n - 1))) : ∃ k, 2 < k ∧ k + 1 < n ∧ Sees G q 2 m (c k) := by
  have six := h.six
  have three := h.three
  obtain ⟨e₁, he₁⟩ := hG.berge.even_hole h.hole
  by_contra! none
  obtain ⟨x, hx⟩ := h.gap hG (a := 2) (b := m) (s := 2) (L := n - 3) (by omega) (by omega)
    (fun i k k2 km => off i k (by omega) km) (by omega) (by omega) b2
    (by rw [show 2 + (n - 3) = n - 1 by omega]; exact bn)
    fun k k0 kj e => none k k0 (by omega) e
  omega

/-- In a slender graph, the case in which the last inner vertex of the antipath lies on the hole. -/
private theorem on_hole (hG : Slender G) (h : Conf G c q n m) (e : q m = c (n - 1)) (i : ℕ)
    (i2 : 2 ≤ i) (iN : i < n) (s : Sees G q 1 (m - 1) (c i) ∨ Sees G q 2 m (c i)) : i + 1 = n := by
  have six := h.six
  have three := h.three
  by_contra lt
  have both : Sees G q 1 m (c i) := by
    rcases s with s | s
    · exact h.stepA hG.berge i2 (by omega) s
    · by_cases i2' : i = 2
      · exfalso
        have := s m (by omega) le_rfl
        rw [i2', e] at this
        exact (h.far (i := 2) (j := n - 1) (by omega) (by omega) (by omega)).2 this
      · exact h.stepB hG.berge (by omega) iN s
  have im := both m (by omega) le_rfl
  rw [e] at im
  have i' : i = n - 2 := by
    have := (h.hole.adj i (n - 1) (by omega) (by omega)).mp im
    omega
  subst i'
  have offA (j k : ℕ) (k1 : 1 ≤ k) (km : k ≤ m - 1) : c j ≠ q k := by
    intro r
    obtain ⟨p, pn, hp⟩ : ∃ p < n, c p = c j := ⟨j % n, Nat.mod_lt _ h.hole.pos, h.hole.mod j⟩
    have k1' : G.Adj (c p) (c 1) := by
      rw [hp, r, ← h.stop]
      exact h.qq (by omega) le_rfl
    have p1 := (h.hole.adj_lt pn (by omega)).mp k1'
    have p0 : p ≠ 0 := by
      rintro rfl
      have := (h.anti 0 k (by omega) (by omega)).1
      exact this (by rw [h.start, hp, r])
    have kk : k = 1 := by
      by_contra k2
      have : G.Adj (c 0) (c p) := by
        rw [hp, r, ← h.start]
        exact h.qq (by omega) (by omega)
      have := (h.hole.adj_lt (by omega) pn).mp this
      omega
    have : G.Adj (c p) (c (n - 1)) := by
      rw [hp, r, ← e, kk]
      exact h.qq (by omega) (by omega)
    have := (h.hole.adj_lt pn (by omega)).mp this
    omega
  obtain ⟨x, hx⟩ := h.gap hG (a := 1) (b := m - 1) (s := n - 2) (L := 3) (by omega) (by omega) offA
    (by omega) (by omega) (fun k k1 km => both k k1 (by omega))
    (by
      rw [show n - 2 + 3 = 1 + n by omega, h.hole.periodic]
      intro k k1 km
      rw [← h.stop]
      exact (h.qq (by omega) le_rfl).symm) fun k k0 kj r => by
      by_cases kn : k = n
      · have := r 1 le_rfl (by omega)
        rw [kn, ← Nat.zero_add n, h.hole.periodic, ← h.start] at this
        exact ((h.anti 0 1 (by omega) (by omega)).2.mpr rfl).2 this
      · have := r (m - 1) (by omega) le_rfl
        rw [show k = n - 1 by omega, ← e] at this
        exact ((h.anti (m - 1) m (by omega) (by omega)).2.mpr (by omega)).2 this.symm
  omega

/-- The conclusion of 15.6 for the configuration read backwards gives the one for the given
configuration. -/
private theorem unreflect (h : Conf G c q n m)
    (r : ∃ t, (t = 2 ∨ t + 1 = n) ∧ ∀ i, 2 ≤ i → i < n →
      (Sees G (fun k => q (m + 1 - k)) 1 (m - 1) (c (1 + (n - i % n))) ∨
        Sees G (fun k => q (m + 1 - k)) 2 m (c (1 + (n - i % n)))) → i = t) :
    ∃ t, (t = 2 ∨ t + 1 = n) ∧ ∀ i, 2 ≤ i → i < n →
      (Sees G q 1 (m - 1) (c i) ∨ Sees G q 2 m (c i)) → i = t := by
  have six := h.six
  have three := h.three
  obtain ⟨t, ht, all⟩ := r
  refine ⟨n + 1 - t, by omega, fun i i2 iN e => ?_⟩
  have := all (n + 1 - i) (by omega) (by omega) (by
    rw [at_reflect (by omega), show n + 1 - (n + 1 - i) = i by omega,
      sees_reflect (by omega) (by omega), sees_reflect (by omega) (by omega),
      show m + 1 - (m - 1) = 2 by omega, show m + 1 - 1 = m by omega, show m + 1 - m = 1 by omega,
      show m + 1 - 2 = m - 1 by omega]
    exact e.symm)
  omega

/-- The conclusion of 15.6 for a configuration in a slender graph. -/
private theorem main (hG : Slender G) (h : Conf G c q n m) :
    ∃ t, (t = 2 ∨ t + 1 = n) ∧ ∀ i, 2 ≤ i → i < n →
      (Sees G q 1 (m - 1) (c i) ∨ Sees G q 2 m (c i)) → i = t := by
  have six := h.six
  have three := h.three
  by_cases off : ∀ i k, 1 ≤ k → k ≤ m → c i ≠ q k
  · by_cases no : Sees G q 1 m (c 2)
    · have off' (i k : ℕ) (k1 : 1 ≤ k) (km : k ≤ m) : c (1 + (n - i % n)) ≠ q (m + 1 - k) :=
        off _ _ (by omega) (by omega)
      refine h.unreflect (h.reflect.one_side hG.berge off' (fun e => ?_)
        (fun _ i2 iN a => h.reflect.low hG off' i2 iN a) (h.reflect.gap_slender hG off'))
      rw [at_reflect (by omega), sees_reflect (by omega) (by omega),
        show n + 1 - 2 = n - 1 by omega, show m + 1 - m = 1 by omega,
        show m + 1 - 1 = m by omega] at e
      exact h.conflict₁ hG.berge no e
    · exact h.one_side hG.berge off no (fun _ i2 iN a => h.low hG off i2 iN a)
        (h.gap_slender hG off)
  push Not at off
  obtain ⟨j, k, k1, km, r⟩ := off
  obtain ⟨p, pn, hp⟩ : ∃ p < n, c p = c j := ⟨j % n, Nat.mod_lt _ h.hole.pos, h.hole.mod j⟩
  have p0 : p ≠ 0 := by
    rintro rfl
    exact (h.anti 0 k (by omega) (by omega)).1 (by rw [h.start, hp, r])
  have p1 : p ≠ 1 := by
    rintro rfl
    exact (h.anti k (m + 1) (by omega) le_rfl).1 (by rw [h.stop, hp, r])
  have ad1 (k' : k ≠ m) : p = 2 := by
    have : G.Adj (c p) (c 1) := by
      rw [hp, r, ← h.stop]
      exact h.qq (by omega) le_rfl
    have := (h.hole.adj_lt pn (by omega)).mp this
    omega
  have ad0 (k' : k ≠ 1) : p + 1 = n := by
    have : G.Adj (c 0) (c p) := by
      rw [hp, r, ← h.start]
      exact h.qq (by omega) (by omega)
    have := (h.hole.adj_lt (by omega) pn).mp this
    omega
  by_cases k' : k = m
  · have pn' := ad0 (by omega)
    refine ⟨n - 1, Or.inr (by omega), fun i i2 iN s => ?_⟩
    have := h.on_hole hG (by rw [← k', ← r, ← hp, show p = n - 1 by omega]) i i2 iN s
    omega
  · have k1' : k = 1 := by
      by_contra k2
      have := ad0 k2
      have := ad1 k'
      omega
    have p2 := ad1 k'
    refine h.unreflect ⟨n - 1, Or.inr (by omega), fun i i2 iN s => ?_⟩
    have := h.reflect.on_hole hG (by
      rw [at_reflect (by omega), show n + 1 - (n - 1) = 2 by omega,
        show m + 1 - m = 1 by omega, ← k1', ← r, ← hp, p2]) i i2 iN s
    omega

/-- A vertex that is adjacent to the whole antipath and to no vertex of the hole but `c 0` and
`c 1`. -/
private structure Hat (G : SimpleGraph V) (c q : ℕ → V) (n m : ℕ) (z : V) : Prop where
  all : ∀ k ≤ m + 1, G.Adj z (q k)
  rest : ∀ i, 2 ≤ i → i < n → ¬G.Adj z (c i)

/-- A `Hat` stays one if the configuration is read backwards. -/
private theorem hat_reflect {z : V} (hz : Hat G c q n m z) :
    Hat G (fun i => c (1 + (n - i % n))) (fun k => q (m + 1 - k)) n m z where
  all k _ := hz.all _ (by omega)
  rest i i2 iN := by
    rw [at_reflect (by omega)]
    exact hz.rest _ (by omega) (by omega)

/-- With a `Hat`, the inner vertices of the antipath avoid the hole. -/
private theorem off_hat (h : Conf G c q n m) {z : V} (hz : Hat G c q n m z) (i k : ℕ)
    (k1 : 1 ≤ k) (km : k ≤ m) : c i ≠ q k := by
  intro e
  obtain ⟨p, pn, hp⟩ : ∃ p < n, c p = c i := ⟨i % n, Nat.mod_lt _ h.hole.pos, h.hole.mod i⟩
  obtain rfl | rfl | p2 : p = 0 ∨ p = 1 ∨ 2 ≤ p := by omega
  · exact (h.anti 0 k (by omega) (by omega)).1 (by rw [h.start, hp, e])
  · exact (h.anti k (m + 1) (by omega) le_rfl).1 (by rw [h.stop, hp, e])
  · exact hz.rest p p2 pn (by rw [hp, e]; exact hz.all k (by omega))

/-- A form of `gap` for Berge graphs with a `Hat`. Take a part of the antipath without its two ends,
and two vertices of the hole at the positions `s` and `s + L` between `1` and `n`, where
`2 ≤ L ≤ n - 2`. If both are adjacent to this whole part, while no vertex between them is, then `L`
is even. -/
private theorem gap_hat (hG : IsBerge G) (h : Conf G c q n m) {z : V} (hz : Hat G c q n m z)
    {a b s L : ℕ} (a1 : 1 ≤ a) (ab : a ≤ b) (bm : b ≤ m) (s1 : 1 ≤ s) (two : 2 ≤ L)
    (Ln : L + 2 ≤ n) (sn : s + L ≤ n) (first : Sees G q a b (c s))
    (last : Sees G q a b (c (s + L)))
    (none : ∀ i, s < i → i < s + L → ¬Sees G q a b (c i)) : Even L := by
  have := hG.path_gap (X := {v | ∃ i ≤ b - a, q (a + i) = v}) ((Set.finite_Iic _).image _)
    (h.anti.segment ab (by omega)).preconnected (h.hole.arc s (L := L) (by omega)) (s := 0) (t := L)
    (by
      rintro i hi ⟨k, hk, e⟩
      exact h.off_hat hz (s + i) (a + k) (by omega) (by omega) e.symm)
    (Nat.zero_le _) le_rfl ((complete_iff_sees ab _).mpr first)
    ((complete_iff_sees ab _).mpr last)
    (fun i i0 iL e => none (s + i) (by omega) (by omega) ((complete_iff_sees ab _).mp e)) (v := z)
    (by
      rintro _ ⟨k, hk, rfl⟩
      exact (hz.all _ (by omega)).symm)
    fun i i0 iL => hz.rest (s + i) (by omega) (by omega)
  rcases this with e | e
  · omega
  · rwa [Nat.sub_zero] at e

/-- The form of `low` for Berge graphs with a `Hat`. -/
private theorem low_hat (hG : IsBerge G) (h : Conf G c q n m) {z : V} (hz : Hat G c q n m z)
    (i : ℕ) (i2 : 2 ≤ i) (iN : i + 1 < n) (a : Sees G q 1 (m - 1) (c i)) :
    Sees G q 1 m (c 2) := by
  have six := h.six
  have three := h.three
  obtain ⟨e₁, he₁⟩ := hG.even_hole h.hole
  classical
  have ex : ∃ i, 2 ≤ i ∧ i + 1 < n ∧ Sees G q 1 (m - 1) (c i) := ⟨i, i2, iN, a⟩
  obtain ⟨j, hj⟩ : ∃ j, j = Nat.find ex := ⟨_, rfl⟩
  obtain ⟨j2, jN, aj⟩ := Nat.find_spec ex
  rw [← hj] at j2 jN aj
  have mini (k : ℕ) (k2 : 2 ≤ k) (kj : k < j) : ¬Sees G q 1 (m - 1) (c k) := fun e =>
    Nat.find_min ex (by omega) ⟨k2, by omega, e⟩
  have full := h.stepA hG j2 jN aj
  by_cases eq : j = 2
  · rwa [← eq]
  exfalso
  have sub {v : V} (e : Sees G q 1 m v) : Sees G q 1 (m - 1) v ∧ Sees G q 2 m v :=
    ⟨fun k k1 km => e k k1 (by omega), fun k k2 km => e k (by omega) km⟩
  obtain ⟨e₃, he₃⟩ := h.gap_hat hG hz (a := 1) (b := m - 1) (s := 1) (L := j - 1) le_rfl (by omega)
    (by omega) le_rfl (by omega) (by omega) (by omega)
    (fun k k1 km => by rw [← h.stop]; exact (h.qq (by omega) le_rfl).symm)
    (by rw [show 1 + (j - 1) = j by omega]; exact aj) fun k k1 kj => mini k (by omega) (by omega)
  -- on the odd way back to `c 0` there is another vertex that sees all inner vertices
  obtain ⟨k, kj, kn, ek⟩ : ∃ k, j < k ∧ k < n ∧ Sees G q 2 m (c k) := by
    by_contra! none
    obtain ⟨x, hx⟩ := h.gap_hat hG hz (a := 2) (b := m) (s := j) (L := n - j) (by omega) (by omega)
      le_rfl (by omega) (by omega) (by omega) (by omega) (sub full).2
      (by
        rw [show j + (n - j) = 0 + n by omega, h.hole.periodic]
        intro k k2 km
        rw [← h.start]
        exact h.qq (by omega) (by omega))
      fun k kj kn e => none k kj (by omega) e
    omega
  have fk := h.stepB hG (by omega) kn ek
  -- but it sees none of the inner vertices of the odd path `z, c 1, …, c j`
  have z0 : G.Adj z (c 0) := by rw [← h.start]; exact hz.all _ (Nat.zero_le _)
  have z1 : G.Adj z (c 1) := by rw [← h.stop]; exact hz.all _ le_rfl
  obtain ⟨u, line, u0, us⟩ := (h.hole.path.take (t := j) (by omega)).replace_first (z := z)
    fun s s0 sj => by
      by_cases s1 : s = 1
      · rw [s1]
        exact ⟨z1.ne, iff_of_true z1 rfl⟩
      · refine ⟨fun e => ?_, iff_of_false (hz.rest s (by omega) (by omega)) s1⟩
        rw [e, h.hole.adj_lt (by omega) (by omega)] at z0
        omega
  have conv (v : V) := complete_iff_sees (G := G) (q := q) (show 1 ≤ m by omega) v
  have not (s : ℕ) (s1 : 1 ≤ s) (sj : s < j) : ¬Sees G q 1 m (c s) := by
    intro e
    by_cases s1' : s = 1
    · have := e m (by omega) le_rfl
      rw [s1', ← h.stop] at this
      exact ((h.anti m (m + 1) (by omega) le_rfl).2.mpr rfl).2 this.symm
    · exact mini s (by omega) sj (sub e).1
  obtain ⟨s, s0, sj, e⟩ := hG.sees_interior (X := {v | ∃ i ≤ m - 1, q (1 + i) = v})
    ((Set.finite_Iic _).image _)
    (h.anti.segment (s := 1) (t := m) (by omega) (by omega)).preconnected
    line ⟨e₃, by omega⟩
    (fun s hs => by
      rintro ⟨i, hi, e⟩
      by_cases s0 : s = 0
      · rw [s0, u0] at e
        exact G.loopless.irrefl z (by
          have := hz.all (1 + i) (by omega)
          rwa [e] at this)
      · rw [us s (by omega)] at e
        exact h.off_hat hz s (1 + i) (by omega) (by omega) e.symm)
    (by
      rw [u0]
      rintro _ ⟨i, hi, rfl⟩
      exact (hz.all _ (by omega)).symm)
    (by rw [us j (by omega)]; exact (conv _).mpr full)
    (fun s sj ⟨e1, e2⟩ => by
      by_cases s0 : s = 0
      · rw [us (s + 1) (by omega)] at e2
        exact not (s + 1) (by omega) (by omega) ((conv _).mp e2)
      · rw [us s (by omega)] at e1
        exact not s (by omega) sj ((conv _).mp e1)) ((conv _).mpr fk)
  rw [us s s0, h.hole.adj_lt kn (by omega)] at e
  omega

/-- In a Berge graph with a `Hat`, let `c 2` and the last vertex of the hole be adjacent to all
inner vertices of the antipath but perhaps the first one. Then so is another vertex between them on
the way around the hole. -/
private theorem between_hat (hG : IsBerge G) (h : Conf G c q n m) {z : V} (hz : Hat G c q n m z)
    (b2 : Sees G q 2 m (c 2)) (bn : Sees G q 2 m (c (n - 1))) :
    ∃ k, 2 < k ∧ k + 1 < n ∧ Sees G q 2 m (c k) := by
  have six := h.six
  have three := h.three
  obtain ⟨e₁, he₁⟩ := hG.even_hole h.hole
  by_contra! none
  obtain ⟨x, hx⟩ := h.gap_hat hG hz (a := 2) (b := m) (s := 2) (L := n - 3) (by omega) (by omega)
    le_rfl (by omega) (by omega) (by omega) (by omega) b2
    (by rw [show 2 + (n - 3) = n - 1 by omega]; exact bn) fun k k0 kj e => none k k0 (by omega) e
  omega

/-- The conclusion of 3.3 for a configuration in a Berge graph with a `Hat`. -/
private theorem main_hat (hG : IsBerge G) (h : Conf G c q n m) {z : V} (hz : Hat G c q n m z) :
    ∃ t, (t = 2 ∨ t + 1 = n) ∧ ∀ i, 2 ≤ i → i < n →
      (Sees G q 1 (m - 1) (c i) ∨ Sees G q 2 m (c i)) → i = t := by
  have six := h.six
  have three := h.three
  by_cases no : Sees G q 1 m (c 2)
  · have hz' := hat_reflect hz
    refine h.unreflect (h.reflect.one_side hG (h.reflect.off_hat hz') (fun e => ?_)
      (h.reflect.low_hat hG hz') (h.reflect.between_hat hG hz'))
    rw [at_reflect (by omega), sees_reflect (by omega) (by omega),
      show n + 1 - 2 = n - 1 by omega, show m + 1 - m = 1 by omega,
      show m + 1 - 1 = m by omega] at e
    exact h.conflict₁ hG no e
  · exact h.one_side hG (h.off_hat hz) no (h.low_hat hG hz) (h.between_hat hG hz)

end Conf

/-- **A hole and an antipath over one of its edges.** In a slender graph, let an antipath with an
odd number `m ≥ 3` of inner vertices join `c 0` to `c 1` on a hole with at least six vertices. At
most one other vertex of the hole is adjacent to all the inner vertices, or all but the last, or all
but the first one, and it is `c 2` or the last vertex of the hole.

This is 15.6 of the reference.

Source: [M. Chudnovsky, N. Robertson, P. Seymour and R. Thomas, *The strong perfect graph theorem*
(15.6)][chudnovsky2006strong]. -/
theorem Slender.hole_antipath (hG : Slender G) {c q : ℕ → V} {n m : ℕ} (h : InducedHole G c n)
    (six : 6 ≤ n) (hq : InducedSeq Gᶜ q (m + 1)) (q0 : q 0 = c 0) (qm : q (m + 1) = c 1)
    (odd : Odd m) (three : 3 ≤ m) : ∃ t, (t = 2 ∨ t + 1 = n) ∧ ∀ i, 2 ≤ i → i < n →
      ((∀ k, 1 ≤ k → k < m → G.Adj (c i) (q k)) ∨ ∀ k, 2 ≤ k → k ≤ m → G.Adj (c i) (q k)) →
      i = t := by
  obtain ⟨t, ht, all⟩ := Conf.main hG ⟨h, six, hq, q0, qm, odd, three⟩
  exact ⟨t, ht, fun i i2 iN e => all i i2 iN (e.imp_left fun a k k1 km => a k k1 (by omega))⟩

/-- **A hole and an antipath with a common neighbour.** In a Berge graph, let an antipath with an
odd number `m ≥ 3` of inner vertices join `c 0` to `c 1` on a hole with at least six vertices. Let
some vertex be adjacent to the whole antipath but to no vertex of the hole except `c 0` and `c 1`.
At most one other vertex of the hole is adjacent to all the inner vertices, or all but the last, or
all but the first one, and it is `c 2` or the last vertex of the hole.

This is 3.3 of the reference.

Source: [M. Chudnovsky, N. Robertson, P. Seymour and R. Thomas, *The strong perfect graph theorem*
(3.3)][chudnovsky2006strong]. -/
theorem _root_.SimpleGraph.IsBerge.hole_antipath (hG : IsBerge G) {c q : ℕ → V} {n m : ℕ}
    (h : InducedHole G c n)
    (six : 6 ≤ n) (hq : InducedSeq Gᶜ q (m + 1)) (q0 : q 0 = c 0) (qm : q (m + 1) = c 1)
    (odd : Odd m) (three : 3 ≤ m) {z : V} (zq : ∀ k ≤ m + 1, G.Adj z (q k))
    (zc : ∀ i, 2 ≤ i → i < n → ¬G.Adj z (c i)) :
    ∃ t, (t = 2 ∨ t + 1 = n) ∧ ∀ i, 2 ≤ i → i < n →
      ((∀ k, 1 ≤ k → k < m → G.Adj (c i) (q k)) ∨ ∀ k, 2 ≤ k → k ≤ m → G.Adj (c i) (q k)) →
      i = t := by
  obtain ⟨t, ht, all⟩ := Conf.main_hat hG ⟨h, six, hq, q0, qm, odd, three⟩ ⟨zq, zc⟩
  exact ⟨t, ht, fun i i2 iN e => all i i2 iN (e.imp_left fun a k k1 km => a k k1 (by omega))⟩

/-- In a slender graph, a hole and an antihole with at least five vertices each cannot have three
common vertices of which only the first two are adjacent. -/
private theorem no_common (hG : Slender G) {c d : ℕ → V} {n m : ℕ} (h : InducedHole G c n)
    (hd : InducedHole Gᶜ d m) (n5 : 5 ≤ n) (m5 : 5 ≤ m) {a b z : V} (ca : ∃ i, c i = a)
    (cb : ∃ i, c i = b) (cz : ∃ i, c i = z) (da : ∃ i, d i = a) (db : ∃ i, d i = b)
    (dz : ∃ i, d i = z) (ab : G.Adj a b) (az : Gᶜ.Adj a z) (bz : Gᶜ.Adj b z) : False := by
  obtain ⟨e₁, he₁⟩ := hG.berge.even_hole h
  obtain ⟨e₂, he₂⟩ := hG.berge.compl.even_hole hd
  -- read the hole from `a` to `b`
  obtain ⟨c, h, c0, c1, k, kn, ck⟩ : ∃ c, InducedHole G c n ∧ c 0 = a ∧ c 1 = b ∧
      ∃ k < n, c k = z := by
    obtain ⟨i, hi⟩ := ca
    obtain ⟨j, hj⟩ := cb
    obtain ⟨l, hl⟩ := cz
    obtain ⟨s, sn, hs⟩ := h.exists_add i j
    obtain ⟨t, tn, ht⟩ := h.exists_add i l
    have hs' := (h.shift i).adj_lt (i := 0) (j := s) (by omega) sn
    rw [Nat.add_zero, hs, hi, hj] at hs'
    have := hs'.mp ab
    have s1 : s = 1 ∨ s + 1 = n := by omega
    rcases s1 with rfl | s1
    · exact ⟨_, h.shift i, hi, hs.trans hj, t, tn, ht.trans hl⟩
    · refine ⟨_, (h.shift i).reverse, ?_, ?_, (n - t) % n, Nat.mod_lt _ (by omega), ?_⟩
      · rw [Nat.zero_mod, Nat.sub_zero, h.periodic, hi]
      · rw [Nat.mod_eq_of_lt (by omega), show n - 1 = s by omega, hs, hj]
      · by_cases t0 : t = 0
        · rw [t0, Nat.sub_zero, Nat.mod_self, Nat.zero_mod, Nat.sub_zero, h.periodic, ← hl, ← ht,
            t0,
            Nat.add_zero]
        · rw [Nat.mod_eq_of_lt (show n - t < n by omega),
            Nat.mod_eq_of_lt (show n - t < n by omega),
            show n - (n - t) = t by omega, ht, hl]
  -- read the antihole from `z`, first through `a`
  obtain ⟨d, hd, d0, d1, dl⟩ : ∃ d, InducedHole Gᶜ d m ∧ d 0 = z ∧ d 1 = a ∧ d (m - 1) = b := by
    obtain ⟨i, hi⟩ := dz
    obtain ⟨j, hj⟩ := da
    obtain ⟨l, hl⟩ := db
    obtain ⟨s, sm, hs⟩ := hd.exists_add i j
    obtain ⟨t, tm, ht⟩ := hd.exists_add i l
    have hs' := (hd.shift i).adj_lt (i := 0) (j := s) (by omega) sm
    have ht' := (hd.shift i).adj_lt (i := 0) (j := t) (by omega) tm
    rw [Nat.add_zero, hs, hi, hj] at hs'
    rw [Nat.add_zero, ht, hi, hl] at ht'
    have hs'' := hs'.mp az.symm
    have ht'' := ht'.mp bz.symm
    have st : s ≠ t := by
      rintro rfl
      exact ab.ne (hj.symm.trans (hs.symm.trans (ht.trans hl)))
    have : s = 1 ∧ t = m - 1 ∨ s = m - 1 ∧ t = 1 := by omega
    rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨_, hd.shift i, hi, hs.trans hj, ht.trans hl⟩
    · refine ⟨_, (hd.shift i).reverse, ?_, ?_, ?_⟩
      · rw [Nat.zero_mod, Nat.sub_zero, hd.periodic, hi]
      · rw [Nat.mod_eq_of_lt (by omega), hs, hj]
      · rw [Nat.mod_eq_of_lt (show m - 1 < m by omega), show m - (m - 1) = 1 by omega, ht, hl]
  have line := hd.arc 1 (L := m - 2) le_rfl
  rw [show m - 2 = m - 3 + 1 by omega] at line
  obtain ⟨t, ht, all⟩ := hG.hole_antipath h (by omega) line (d1.trans c0.symm)
    (by rw [show 1 + (m - 3 + 1) = m - 1 by omega, dl, c1]) ⟨e₂ - 2, by omega⟩ (by omega)
  have k0 : k ≠ 0 := by
    rintro rfl
    exact az.1 (c0.symm.trans ck)
  have k1 : k ≠ 1 := by
    rintro rfl
    exact bz.1 (c1.symm.trans ck)
  have e := all k (by omega) kn (Or.inl fun s s1 sm => by
    rw [ck, ← d0]
    by_contra r
    have := (hd.adj 0 (1 + s) (by omega) (by omega)).mp
      ⟨hd.ne 0 (1 + s) (by omega) (by omega), r⟩
    omega)
  have a1 := (h.adj_lt (i := 0) (j := k) (by omega) kn).not.mp (by rw [c0, ck]; exact az.2)
  have b1 := (h.adj_lt (i := 1) (j := k) (by omega) kn).not.mp (by rw [c1, ck]; exact bz.2)
  omega

/-- **A hole and an antihole share at most two vertices** in a slender graph, if each of them has at
least five vertices.

This is 15.7 of the reference.

Source: [M. Chudnovsky, N. Robertson, P. Seymour and R. Thomas, *The strong perfect graph theorem*
(15.7)][chudnovsky2006strong]. -/
theorem Slender.hole_antihole (hG : Slender G) {c d : ℕ → V} {n m : ℕ}
    (h : InducedHole G c n) (hd : InducedHole Gᶜ d m) (n5 : 5 ≤ n) (m5 : 5 ≤ m) :
    ({v | ∃ i, c i = v} ∩ {v | ∃ i, d i = v}).ncard ≤ 2 := by
  by_contra more
  have fin : ({v | ∃ i, c i = v} ∩ {v | ∃ i, d i = v}).Finite := by
    refine Set.Finite.subset ((Set.finite_Iic n).image c) ?_
    rintro v ⟨⟨i, hi⟩, -⟩
    exact ⟨i % n, (Nat.mod_lt _ h.pos).le, (h.mod i).trans hi⟩
  obtain ⟨a, ⟨ca, da⟩, b, ⟨cb, db⟩, z, ⟨cz, dz⟩, ab, az, bz⟩ :=
    (Set.two_lt_ncard fin).mp (by omega)
  have hd' : InducedHole Gᶜᶜ c n := by rwa [compl_compl]
  -- in the complement, the hole and the antihole change roles
  have one {x y w : V} (cx : ∃ i, c i = x) (cy : ∃ i, c i = y) (cw : ∃ i, c i = w)
      (dx : ∃ i, d i = x) (dy : ∃ i, d i = y) (dw : ∃ i, d i = w) (xy : x ≠ y) (xw : x ≠ w)
      (yw : y ≠ w) (e : G.Adj x y) (f : ¬G.Adj x w) (g : ¬G.Adj y w) : False :=
    no_common hG h hd n5 m5 cx cy cw dx dy dw e ⟨xw, f⟩ ⟨yw, g⟩
  have two {x y w : V} (cx : ∃ i, c i = x) (cy : ∃ i, c i = y) (cw : ∃ i, c i = w)
      (dx : ∃ i, d i = x) (dy : ∃ i, d i = y) (dw : ∃ i, d i = w) (xy : x ≠ y) (xw : x ≠ w)
      (yw : y ≠ w) (e : ¬G.Adj x y) (f : G.Adj x w) (g : G.Adj y w) : False :=
    no_common hG.compl hd hd' m5 n5 dx dy dw cx cy cw ⟨xy, e⟩ ⟨xw, fun r => r.2 f⟩
      ⟨yw, fun r => r.2 g⟩
  -- three pairwise adjacent vertices do not fit on a hole with at least five vertices
  have tri {H : SimpleGraph V} {e : ℕ → V} {l : ℕ} (he : InducedHole H e l) (l5 : 5 ≤ l)
      (ea : ∃ i, e i = a) (eb : ∃ i, e i = b) (ez : ∃ i, e i = z) (xy : H.Adj a b) (xw : H.Adj a z)
      (yw : H.Adj b z) : False := by
    obtain ⟨i, hi⟩ := ea
    obtain ⟨j, hj⟩ := eb
    obtain ⟨k, hk⟩ := ez
    rw [← hi, ← hj, ← he.mod i, ← he.mod j,
      he.adj_lt (Nat.mod_lt _ he.pos) (Nat.mod_lt _ he.pos)] at xy
    rw [← hi, ← hk, ← he.mod i, ← he.mod k,
      he.adj_lt (Nat.mod_lt _ he.pos) (Nat.mod_lt _ he.pos)] at xw
    rw [← hj, ← hk, ← he.mod j, ← he.mod k,
      he.adj_lt (Nat.mod_lt _ he.pos) (Nat.mod_lt _ he.pos)] at yw
    omega
  by_cases e : G.Adj a b <;> by_cases f : G.Adj a z <;> by_cases g : G.Adj b z
  · exact tri h n5 ca cb cz e f g
  · exact two cb cz ca db dz da bz ab.symm az.symm g e.symm f.symm
  · exact two ca cz cb da dz db az ab bz.symm f e g.symm
  · exact one ca cb cz da db dz ab az bz e f g
  · exact two ca cb cz da db dz ab az bz e f g
  · exact one ca cz cb da dz db az ab bz.symm f e fun r => g r.symm
  · exact one cb cz ca db dz da bz ab.symm az.symm g (fun r => e r.symm) fun r => f r.symm
  · exact tri hd m5 da db dz ⟨ab, e⟩ ⟨az, f⟩ ⟨bz, g⟩

/- In an `Impoverished` graph, a hole and an antihole each of length at least five have at most
two vertices in common. -/
theorem Impoverished.hole_antihole (hG : Impoverished G) {c d : ℕ → V} {n m : ℕ}
    (h : InducedHole G c n) (hd : InducedHole Gᶜ d m) (n5 : 5 ≤ n) (m5 : 5 ≤ m) :
    ({v | ∃ i, c i = v} ∩ {v | ∃ i, d i = v}).ncard ≤ 2 :=
  hG.slender.hole_antihole h hd n5 m5

end SimpleGraph.Berge
