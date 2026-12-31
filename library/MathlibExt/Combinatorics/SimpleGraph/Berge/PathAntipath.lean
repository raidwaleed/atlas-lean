/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.Berge.Attachments
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.Interval.Set.Defs

/-! # Antipaths over an inner edge of an induced path in Berge graphs

In a Berge graph, let an antipath join two consecutive inner vertices of an induced path. Suppose
that it has an odd number of inner vertices, at least three, and that each of them is adjacent to a
vertex of the path before the chosen edge and to one after it. Then the edges between the antipath
and the vertices of the path near the chosen edge follow one of two patterns, which are mirror
images of each other.

This is 3.2 of the reference. The proof uses the lemma of Roussel and Rubio in the complement, where
it finds two leaps.

## References

* [M. Chudnovsky, N. Robertson, P. Seymour and R. Thomas, *The strong perfect graph
  theorem*][chudnovsky2006strong]
-/

public section

namespace SimpleGraph

open Berge Berge.Internal

variable {V : Type*} {G : SimpleGraph V}

/-- A path and an antipath over one of its inner edges `p s, p (s + 1)`, with an odd number `n ≥ 3`
of inner vertices, each of which has neighbours on the path before and after that edge. -/
private structure Over (G : SimpleGraph V) (p q : ℕ → V) (M s n : ℕ) : Prop where
  path : InducedSeq G p M
  low : 1 ≤ s
  high : s + 2 ≤ M
  anti : InducedSeq Gᶜ q (n + 1)
  start : q 0 = p s
  stop : q (n + 1) = p (s + 1)
  odd : Odd n
  three : 3 ≤ n
  before : ∀ k, 1 ≤ k → k ≤ n → ∃ i < s, G.Adj (q k) (p i)
  after : ∀ k, 1 ≤ k → k ≤ n → ∃ i, s + 1 < i ∧ i ≤ M ∧ G.Adj (q k) (p i)

namespace Over

variable {p q : ℕ → V} {M s n : ℕ}

/-- The configuration read backwards. -/
private theorem flip (h : Over G p q M s n) :
    Over G (fun i => p (M - i)) (fun k => q (n + 1 - k)) M (M - s - 1) n where
  path := h.path.reverse
  low := by have := h.high; omega
  high := by have := h.high; have := h.low; omega
  anti := h.anti.reverse
  start := by
    have := h.high
    rw [Nat.sub_zero, h.stop, show M - (M - s - 1) = s + 1 by omega]
  stop := by
    have := h.high
    rw [Nat.sub_self, h.start, show M - (M - s - 1 + 1) = s by omega]
  odd := h.odd
  three := h.three
  before k k1 kn := by
    have := h.high
    obtain ⟨i, si, iM, e⟩ := h.after (n + 1 - k) (by omega) (by omega)
    exact ⟨M - i, by omega, by rwa [show M - (M - i) = i by omega]⟩
  after k k1 kn := by
    have := h.high
    obtain ⟨i, si, e⟩ := h.before (n + 1 - k) (by omega) (by omega)
    exact ⟨M - i, by omega, by omega, by rwa [show M - (M - i) = i by omega]⟩

/-- No inner vertex of the antipath lies on the path. -/
private theorem off (h : Over G p q M s n) {k i : ℕ} (k1 : 1 ≤ k) (kn : k ≤ n) (iM : i ≤ M) :
    q k ≠ p i := by
  have hi := h.high
  intro e
  obtain ⟨a, as, e1⟩ := h.before k k1 kn
  obtain ⟨b, sb, bM, e2⟩ := h.after k k1 kn
  rw [e, h.path.adj_iff iM (by omega)] at e1
  rw [e, h.path.adj_iff iM bM] at e2
  -- only `s` and `s + 1` remain, and these are the ends of the antipath
  have : i = s ∨ i = s + 1 := by omega
  rcases this with rfl | rfl
  · exact (h.anti 0 k (by omega) (by omega)).1 (by rw [h.start, e])
  · exact (h.anti k (n + 1) (by omega) le_rfl).1 (by rw [h.stop, e])

/-- In a Berge graph let the part of the path after the edge contain a leap for the antipath, in the
complement. Then the leap consists of the first two vertices of this part, and the vertex before the
edge is adjacent to all inner vertices of the antipath. -/
private theorem ahead (hG : IsBerge G) (h : Over G p q M s n) {a b : V}
    (ha : a ∈ {v | ∃ i ≤ M - (s + 2), p (s + 2 + i) = v})
    (hb : b ∈ {v | ∃ i ≤ M - (s + 2), p (s + 2 + i) = v}) (ab : G.Adj a b)
    (sa : ∀ k ≤ n + 1, (Gᶜ.Adj a (q k) ↔ k = 0 ∨ k = 1))
    (sb : ∀ k ≤ n + 1, (Gᶜ.Adj b (q k) ↔ k = 0 ∨ k = n + 1)) :
    s + 3 ≤ M ∧ ∀ k, 1 ≤ k → k ≤ n → G.Adj (p (s - 1)) (q k) ∧
      (G.Adj (p (s + 2)) (q k) ↔ k ≠ 1) ∧ G.Adj (p (s + 3)) (q k) := by
  have hi := h.high
  have lo := h.low
  have three := h.three
  obtain ⟨i, hi', rfl⟩ := ha
  obtain ⟨j, hj', rfl⟩ := hb
  -- `a` is next to `p (s + 1)`, and `b` is next to `a`
  have a1 := (sa (n + 1) le_rfl).not.mpr (by omega)
  rw [h.stop, compl_adj, not_and_not_right] at a1
  have a2 := a1 fun e => by
    have := h.path.inj (by omega) (by omega) e
    omega
  rw [h.path.adj_iff (by omega) (by omega)] at a2
  obtain rfl : i = 0 := by omega
  rw [h.path.adj_iff (by omega) (by omega)] at ab
  obtain rfl : j = 1 := by omega
  have see (v : V) (k : ℕ) (ne : v ≠ q k) (r : ¬Gᶜ.Adj v (q k)) : G.Adj v (q k) := by
    by_contra e
    exact r ⟨ne, e⟩
  have s2 (k : ℕ) (k1 : 1 ≤ k) (kn : k ≤ n) : G.Adj (p (s + 2)) (q k) ↔ k ≠ 1 := by
    have := sa k (by omega)
    rw [Nat.add_zero] at this
    constructor
    · rintro e rfl
      exact (this.mpr (Or.inr rfl)).2 e
    · intro ne
      exact see _ _ (h.off k1 kn (by omega)).symm (this.not.mpr (by omega))
  have s3 (k : ℕ) (k1 : 1 ≤ k) (kn : k ≤ n) : G.Adj (p (s + 3)) (q k) :=
    see _ _ (h.off k1 kn (by omega)).symm ((sb k (by omega)).not.mpr (by omega))
  refine ⟨by omega, fun k k1 kn => ⟨?_, s2 k k1 kn, s3 k k1 kn⟩⟩
  -- the antipath goes on from `p (s + 1)` to `p (s + 3)`, and it starts at `p (s + 2)` as well
  have nonadj (i j : ℕ) (ij : i + 2 ≤ j) (jM : j ≤ M) : Gᶜ.Adj (p i) (p j) :=
    h.path.compl_adj (by omega) jM (Or.inl ij)
  obtain ⟨v, hv, v0, vq⟩ := h.anti.replace_first (z := p (s + 2)) fun t t0 ht => by
    by_cases tn : t = n + 1
    · rw [tn, h.stop]
      exact ⟨(h.path _ _ (by omega) (by omega)).1.symm,
        iff_of_false (fun e => e.2 (h.path.adj_succ (by omega)).symm) (by omega)⟩
    · have ne := (h.off (k := t) (i := s + 2) (by omega) (by omega) (by omega)).symm
      rw [compl_adj, s2 t (by omega) (by omega)]
      exact ⟨ne, fun e => by omega, fun e => ⟨ne, by omega⟩⟩
  obtain ⟨u, hu, uv, u2⟩ : ∃ u : ℕ → V, InducedSeq Gᶜ u (n + 2) ∧ (∀ t ≤ n + 1, u t = v t) ∧
      u (n + 2) = p (s + 3) := hv.exists_snoc (fun t ht => by
      by_cases t0 : t = 0
      · rw [t0, v0]
        exact (h.path _ _ (by omega) (by omega)).1
      rw [vq t (by omega)]
      by_cases tn : t = n + 1
      · rw [tn, h.stop]
        exact (h.path _ _ (by omega) (by omega)).1
      · exact h.off (by omega) (by omega) (by omega)) fun t ht => by
      by_cases t0 : t = 0
      · rw [t0, v0]
        exact iff_of_false (fun e => e.2 (h.path.adj_succ (by omega))) (by omega)
      rw [vq t (by omega)]
      by_cases tn : t = n + 1
      · rw [tn, h.stop]
        exact iff_of_true (nonadj _ _ (by omega) (by omega)) rfl
      · exact iff_of_false (fun e => e.2 (s3 t (by omega) (by omega)).symm) tn
  have u0 : u 0 = p (s + 2) := (uv 0 (Nat.zero_le _)).trans v0
  have um (t : ℕ) (t0 : 0 < t) (tn : t ≤ n) : u t = q t := (uv t (by omega)).trans (vq t t0)
  have u1 : u (n + 1) = p (s + 1) := (uv _ le_rfl).trans ((vq _ (by omega)).trans h.stop)
  -- its ends see nothing of the path up to `p s`, but its inner vertices do
  have far (v : V) (i : ℕ) (si : s + 2 ≤ i) (iM : i ≤ M) (e : v = p i) :
      CompleteTo Gᶜ {v | ∃ i ≤ s, p i = v} v := by
    rintro _ ⟨j, hj, rfl⟩
    rw [e]
    exact nonadj j i (by omega) iM
  obtain ⟨z, hz⟩ := h.odd
  rcases hG.compl.odd_seq_attachment (X := {v | ∃ i ≤ s, p i = v}) ((Set.finite_Iic _).image _)
    (by rw [compl_compl]; exact (h.path.take (by omega)).preconnected) hu ⟨z + 1, by omega⟩
    (fun t ht => by
      rintro ⟨i, his, e⟩
      by_cases t0 : t = 0
      · rw [t0, u0] at e
        have := h.path.inj (by omega) (by omega) e
        omega
      by_cases t1 : t = n + 1
      · rw [t1, u1] at e
        have := h.path.inj (by omega) (by omega) e
        omega
      by_cases t2 : t = n + 2
      · rw [t2, u2] at e
        have := h.path.inj (by omega) (by omega) e
        omega
      · rw [um t (by omega) (by omega)] at e
        exact h.off (by omega) (by omega) (by omega) e.symm)
    (far _ _ le_rfl (by omega) u0) (far _ _ (by omega) (by omega) u2) with
    ⟨t, tn, e1, e2⟩ | ⟨n1, -⟩ | ⟨-, x, ⟨i, his, rfl⟩, y, ⟨j, hjs, rfl⟩, xy, sx, sy⟩
  · -- an inner vertex would see nothing up to `p s`
    have inner (t : ℕ) (t0 : 0 < t) (tn : t ≤ n + 1) :
        ¬CompleteTo Gᶜ {v | ∃ i ≤ s, p i = v} (u t) := by
      intro e
      by_cases t1 : t = n + 1
      · rw [t1, u1] at e
        exact (e _ ⟨s, le_rfl, rfl⟩).2 (h.path.adj_succ (by omega))
      · rw [um t t0 (by omega)] at e
        obtain ⟨i, his, r⟩ := h.before t t0 (by omega)
        exact (e _ ⟨i, his.le, rfl⟩).2 r.symm
    by_cases t0 : t = 0
    · exact (inner (t + 1) (by omega) (by omega) e2).elim
    · exact (inner t (by omega) (by omega) e1).elim
  · omega
  · -- the leap consists of `p s` and `p (s - 1)`
    rw [compl_compl] at xy
    have x1 := (sx (n + 1) (by omega)).not.mpr (by omega)
    rw [u1, compl_adj, not_and_not_right] at x1
    have x2 := x1 fun e => by
      have := h.path.inj (by omega) (by omega) e
      omega
    rw [h.path.adj_iff (by omega) (by omega)] at x2
    obtain rfl : i = s := by omega
    rw [h.path.adj_iff (by omega) (by omega)] at xy
    obtain rfl : j = i - 1 := by omega
    have := (sy k (by omega)).not.mpr (by omega)
    rw [um k (by omega) kn] at this
    exact see _ _ (h.off k1 kn (by omega)).symm this

end Over

/-- **Antipaths spanning an interior edge.** In a Berge graph, join consecutive interior vertices
`p s` and `p (s + 1)` of an induced path by an antipath with an odd number `n ≥ 3` of internal
vertices. Each internal vertex must have a neighbour on the path strictly before the edge and one
strictly after it. Then either `p (s - 2)` exists and, like `p (s + 2)`, is adjacent to every
internal vertex of the antipath, while `p (s - 1)` is adjacent exactly to those other than the last;
or `p (s + 3)` exists and, like `p (s - 1)`, is adjacent to every internal vertex, while `p (s + 2)`
is adjacent exactly to those other than the first.

This is 3.2 of the reference.

Source: [M. Chudnovsky, N. Robertson, P. Seymour and R. Thomas, *The strong perfect graph theorem*
(3.2)][chudnovsky2006strong]. -/
theorem IsBerge.path_antipath (hG : IsBerge G) {p q : ℕ → V} {M s n : ℕ} (hp : InducedSeq G p M)
    (low : 1 ≤ s) (high : s + 2 ≤ M) (hq : InducedSeq Gᶜ q (n + 1)) (q0 : q 0 = p s)
    (qn : q (n + 1) = p (s + 1)) (odd : Odd n) (three : 3 ≤ n)
    (before : ∀ k, 1 ≤ k → k ≤ n → ∃ i < s, G.Adj (q k) (p i))
    (after : ∀ k, 1 ≤ k → k ≤ n → ∃ i, s + 1 < i ∧ i ≤ M ∧ G.Adj (q k) (p i)) :
    (2 ≤ s ∧ ∀ k, 1 ≤ k → k ≤ n → G.Adj (p (s - 2)) (q k) ∧
      (G.Adj (p (s - 1)) (q k) ↔ k ≠ n) ∧ G.Adj (p (s + 2)) (q k)) ∨
    (s + 3 ≤ M ∧ ∀ k, 1 ≤ k → k ≤ n → G.Adj (p (s - 1)) (q k) ∧
      (G.Adj (p (s + 2)) (q k) ↔ k ≠ 1) ∧ G.Adj (p (s + 3)) (q k)) := by
  have h : Over G p q M s n := ⟨hp, low, high, hq, q0, qn, odd, three, before, after⟩
  have nonadj (i j : ℕ) (ij : i + 2 ≤ j) (jM : j ≤ M) : Gᶜ.Adj (p i) (p j) :=
    hp.compl_adj (by omega) jM (Or.inl ij)
  -- an even antipath between the connected parts of the path after and before the edge
  rcases hG.compl.even_seq_leap (X := {v | ∃ i ≤ M - (s + 2), p (s + 2 + i) = v})
    (Y := {v | ∃ i ≤ s - 1, p i = v}) ((Set.finite_Iic _).image _) ((Set.finite_Iic _).image _)
    (by rw [compl_compl]; exact (hp.drop high).preconnected)
    (by rw [compl_compl]; exact (hp.take (by omega)).preconnected)
    (by
      rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩
      exact (nonadj j (s + 2 + i) (by omega) (by omega)).symm) hq odd.add_one (Nat.succ_pos n)
    (fun k hk => by
      rintro ⟨i, hi, e⟩
      by_cases k0 : k = 0
      · rw [k0, q0] at e
        have := hp.inj (by omega) (by omega) e
        omega
      by_cases kn : k = n + 1
      · rw [kn, qn] at e
        have := hp.inj (by omega) (by omega) e
        omega
      · exact h.off (by omega) (by omega) (by omega) e.symm)
    (fun k hk => by
      rintro ⟨i, hi, e⟩
      by_cases k0 : k = 0
      · rw [k0, q0] at e
        have := hp.inj (by omega) (by omega) e
        omega
      by_cases kn : k = n + 1
      · rw [kn, qn] at e
        have := hp.inj (by omega) (by omega) e
        omega
      · exact h.off (by omega) (by omega) (by omega) e.symm)
    (fun k hk => by
      refine ⟨fun c => ?_, ?_⟩
      · by_contra k0
        by_cases kn : k = n + 1
        · have := c _ ⟨0, Nat.zero_le _, rfl⟩
          rw [kn, qn] at this
          exact this.2 (hp.adj_succ (by omega)).symm
        · obtain ⟨i, si, iM, e⟩ := after k (by omega) (by omega)
          have := c (p i) ⟨i - (s + 2), by omega, by rw [show s + 2 + (i - (s + 2)) = i by omega]⟩
          exact this.2 e.symm
      · rintro rfl _ ⟨i, hi, rfl⟩
        rw [q0]
        exact (nonadj s (s + 2 + i) (by omega) (by omega)).symm)
    (fun k hk => by
      refine ⟨fun c => ?_, ?_⟩
      · by_contra kn
        by_cases k0 : k = 0
        · have := c _ ⟨s - 1, le_rfl, rfl⟩
          rw [k0, q0] at this
          exact this.2 (by
            have := hp.adj_succ (i := s - 1) (by omega)
            rwa [show s - 1 + 1 = s by omega] at this)
        · obtain ⟨i, si, e⟩ := before k (by omega) (by omega)
          exact (c (p i) ⟨i, by omega, rfl⟩).2 e.symm
      · rintro rfl _ ⟨i, hi, rfl⟩
        rw [qn]
        exact nonadj i (s + 1) (by omega) (by omega)) with
    e | ⟨a, ha, b, hb, ab, sa, sb⟩ | ⟨a, ha, b, hb, ab, sa, sb⟩
  · omega
  · rw [compl_compl] at ab
    exact Or.inr (h.ahead hG ha hb ab sa sb)
  · -- read everything backwards
    rw [compl_compl] at ab
    have flipped (v : V) (hv : v ∈ {v | ∃ i ≤ s - 1, p i = v}) :
        v ∈ {v | ∃ i ≤ M - (M - s - 1 + 2), p (M - (M - s - 1 + 2 + i)) = v} := by
      obtain ⟨i, hi, rfl⟩ := hv
      exact ⟨s - 1 - i, by omega, by
        rw [show M - (M - s - 1 + 2 + (s - 1 - i)) = i by omega]⟩
    obtain ⟨m, all⟩ := h.flip.ahead hG (flipped b hb) (flipped a ha) ab.symm
      (fun k hk => by rw [sb _ (by omega)]; omega) fun k hk => by rw [sa _ (by omega)]; omega
    refine Or.inl ⟨by omega, fun k k1 kn => ?_⟩
    obtain ⟨e1, e2, e3⟩ := all (n + 1 - k) (by omega) (by omega)
    rw [show n + 1 - (n + 1 - k) = k by omega] at e1 e2 e3
    rw [show M - (M - s - 1 - 1) = s + 2 by omega] at e1
    rw [show M - (M - s - 1 + 2) = s - 1 by omega] at e2
    rw [show M - (M - s - 1 + 3) = s - 2 by omega] at e3
    exact ⟨e3, e2.trans (by omega), e1⟩

end SimpleGraph
