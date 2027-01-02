/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.Berge.Attachments
import Mathlib.Data.Fin.VecNotation
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.Interval.Set.Defs
import MathlibExt.Combinatorics.SimpleGraph.Berge.Rook
import MathlibExt.Combinatorics.SimpleGraph.Berge.TetraLine

/-! # Paths and holes in slender Berge graphs

We call a Berge graph slender if neither the graph nor its complement contains a long prism, a
double diamond or the line graph of some bipartite subdivision of `K₄`. These are the graphs that
are left after Section 14 of the reference. In a slender graph two parity rules hold without further
assumptions.

Let an antipath with at least two inner vertices join two consecutive inner vertices of an induced
path, and let both ends of the path be adjacent to all inner vertices of the antipath. Then the
antipath has an even number of inner vertices, and the path has three edges (15.4 of the reference).
Now let `X` be a finite set off a hole, connected in the complement. Take an arc of the hole with at
least two edges whose two ends are complete to `X`, while no inner vertex is. If the ends are not
adjacent, the arc has even length (15.5).

## References

* [M. Chudnovsky, N. Robertson, P. Seymour and R. Thomas, *The strong perfect graph theorem* (15.4
  and 15.5)][chudnovsky2006strong]
-/

@[expose] public section

namespace SimpleGraph.Berge

open SimpleGraph.Berge.Internal

variable {V : Type*} {G : SimpleGraph V}

/-- **Slender graph.** A Berge graph with no long prism, double diamond or line graph arising from a
bipartite subdivision of `K₄`, in either the graph or its complement. Odd wheels are allowed. This
is the class `𝓕₆` in the reference. It is enough to exclude double diamonds in the graph, because
the complement of a double diamond is a double diamond.

Source: [M. Chudnovsky, N. Robertson, P. Seymour and R. Thomas, *The strong perfect graph theorem*
(Section 1, the classes defined before 1.3)][chudnovsky2006strong]. -/
structure Slender (G : SimpleGraph V) : Prop where
  /-- The graph is Berge. -/
  berge : IsBerge G
  /-- The graph excludes line graphs of bipartite subdivisions of `K₄`. -/
  tetra : ¬HasTetraLine G
  /-- The complement excludes line graphs of bipartite subdivisions of `K₄`. -/
  tetraDual : ¬HasTetraLine Gᶜ
  /-- The graph has no long prism. -/
  prism : ¬HasLongPrism G
  /-- The complement has no long prism. -/
  prismDual : ¬HasLongPrism Gᶜ
  /-- The graph has no double diamond. -/
  diamond : ¬HasDoubleDiamond G

/- The complement of a slender graph contains no double diamond, because the complement of a double
diamond is a double diamond. -/
theorem Slender.diamondDual (h : Slender G) : ¬HasDoubleDiamond Gᶜ := fun d =>
  h.diamond (by rw [← compl_compl G]; exact d.compl)

/- The complement of a slender graph is slender. -/
theorem Slender.compl (h : Slender G) : Slender Gᶜ :=
  ⟨h.berge.compl, h.tetraDual, by rw [compl_compl]; exact h.tetra, h.prismDual,
    by rw [compl_compl]; exact h.prism, h.diamondDual⟩

/- Impoverished graphs are slender. -/
theorem Impoverished.slender (h : Impoverished G) : Slender G :=
  ⟨h.berge, h.poor.tetra, h.poor_compl.tetra, h.poor.prism, h.poor_compl.prism, h.poor.diamond⟩

/-- **An antipath across a path** (15.4 in the reference, for `Slender` graphs). In a slender graph,
let an antipath with at least two inner vertices join two successive inner vertices of an induced
path. If all inner vertices of the antipath are adjacent to both ends of the path, then their number
is even, and the path has three edges.

Source: [M. Chudnovsky, N. Robertson, P. Seymour and R. Thomas, *The strong perfect graph theorem*
(15.4)][chudnovsky2006strong]. -/
theorem Slender.antipath_across (hG : Slender G) {p q : ℕ → V} {L s n : ℕ}
    (hp : InducedSeq G p L) (s1 : 1 ≤ s) (sL : s + 2 ≤ L) (hq : InducedSeq Gᶜ q (n + 1))
    (q0 : q 0 = p s) (qn : q (n + 1) = p (s + 1)) (two : 2 ≤ n)
    (first : ∀ k, 1 ≤ k → k ≤ n → G.Adj (p 0) (q k))
    (last : ∀ k, 1 ≤ k → k ≤ n → G.Adj (p L) (q k)) : Even n ∧ L = 3 := by
  have far (i j : ℕ) (ij : i + 2 ≤ j) (jL : j ≤ L) : Gᶜ.Adj (p i) (p j) :=
    hp.compl_adj (by omega) jL (Or.inl ij)
  by_cases even : Even n
  · -- an odd antipath: each end of the path sees one of the two middle vertices
    refine ⟨even, ?_⟩
    have odd : Odd (n + 1) := even.add_one
    have s1' : s = 1 := by
      by_contra no
      obtain ⟨t, t0, tn, e⟩ := hG.berge.exists_inner_not_adj hq odd (by omega) (z := p 0)
        (by rw [q0]; exact (far 0 s (by omega) (by omega)).symm)
        (by rw [qn]; exact (far 0 (s + 1) (by omega) (by omega)).symm)
      exact e (first t (by omega) (by omega)).symm
    have sL' : s + 2 = L := by
      by_contra no
      obtain ⟨t, t0, tn, e⟩ := hG.berge.exists_inner_not_adj hq odd (by omega) (z := p L)
        (by rw [q0]; exact far s L (by omega) le_rfl)
        (by rw [qn]; exact far (s + 1) L (by omega) le_rfl)
      exact e (last t (by omega) (by omega)).symm
    omega
  -- an even antipath leads from the part of the path after `s + 1` to the part before `s`
  exfalso
  rw [Nat.not_even_iff_odd] at even
  let X : Set V := {v | ∃ i ≤ L - (s + 2), p (s + 2 + i) = v}
  let Y : Set V := {v | ∃ i ≤ s - 1, p i = v}
  have connX : ((Gᶜᶜ).induce X).Preconnected := by
    rw [compl_compl]
    exact (hp.segment (s := s + 2) (t := L) sL le_rfl).preconnected
  have connY : ((Gᶜᶜ).induce Y).Preconnected := by
    rw [compl_compl]
    exact (hp.take (t := s - 1) (by omega)).preconnected
  have := hG.berge.compl.even_seq_short hG.prismDual (X := X) (Y := Y)
    ((Set.finite_Iic _).image _) ((Set.finite_Iic _).image _) connX connY ?_ hq even.add_one
    (Nat.succ_pos n) ?_ ?_ ?_ ?_
  · omega
  · rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩
    exact (far j (s + 2 + i) (by omega) (by omega)).symm
  · rintro k hk ⟨i, hi, e⟩
    by_cases k0 : k = 0
    · rw [k0, q0] at e
      have := hp.inj (by omega) (by omega) e
      omega
    by_cases kn : k = n + 1
    · rw [kn, qn] at e
      have := hp.inj (by omega) (by omega) e
      omega
    have := first k (by omega) (by omega)
    rw [← e, hp.adj_iff (by omega) (by omega)] at this
    omega
  · rintro k hk ⟨i, hi, e⟩
    by_cases k0 : k = 0
    · rw [k0, q0] at e
      have := hp.inj (by omega) (by omega) e
      omega
    by_cases kn : k = n + 1
    · rw [kn, qn] at e
      have := hp.inj (by omega) (by omega) e
      omega
    have := last k (by omega) (by omega)
    rw [← e, hp.adj_iff (by omega) (by omega)] at this
    omega
  · intro k hk
    refine ⟨fun c => ?_, ?_⟩
    · by_contra k0
      by_cases kn : k = n + 1
      · have := c _ ⟨0, Nat.zero_le _, rfl⟩
        rw [kn, qn] at this
        exact this.2 (hp.adj_succ (by omega)).symm
      · have := c (p L) ⟨L - (s + 2), le_rfl, by rw [show s + 2 + (L - (s + 2)) = L by omega]⟩
        exact this.2 (last k (by omega) (by omega))
    · rintro rfl _ ⟨i, hi, rfl⟩
      rw [q0]
      exact (far s (s + 2 + i) (by omega) (by omega)).symm
  · intro k hk
    refine ⟨fun c => ?_, ?_⟩
    · by_contra kn
      by_cases k0 : k = 0
      · have := c (p (s - 1)) ⟨s - 1, le_rfl, rfl⟩
        rw [k0, q0] at this
        exact this.2 (by
          have := hp.adj_succ (i := s - 1) (by omega)
          rwa [show s - 1 + 1 = s by omega] at this)
      · exact (c (p 0) ⟨0, Nat.zero_le _, rfl⟩).2 (first k (by omega) (by omega))
    · rintro rfl _ ⟨i, hi, rfl⟩
      rw [qn]
      exact far i (s + 1) (by omega) (by omega)

/-- Adjacency on eight vertices: a cycle `0, …, 5`, a vertex `6` adjacent to `0, 2, 3, x` and a
vertex `7` adjacent to `0, 1, 3, y`. -/
private def eightAdj (x y a b : ℕ) : Bool :=
  (decide (a < 6) && decide (b < 6) && (b == a + 1 || a == b + 1 || a == 0 && b == 5 ||
    b == 0 && a == 5)) ||
  (a == 6 && (b == 0 || b == 2 || b == 3 || b == x)) ||
  (b == 6 && (a == 0 || a == 2 || a == 3 || a == x)) ||
  (a == 7 && (b == 0 || b == 1 || b == 3 || b == y)) ||
  (b == 7 && (a == 0 || a == 1 || a == 3 || a == y))

/-- Let nonadjacent vertices outside an induced six-cycle be adjacent exactly to the positions
`{0, 2, 3, x}` and `{0, 1, 3, y}`, with `x, y` a permutation of `4, 5`. The graph then contains an
eight-vertex rook or a double diamond. -/
private theorem rook_or_diamond {c : ℕ → V} (h : InducedHole G c 6) {u v : V}
    (offu : ∀ i, c i ≠ u) (offv : ∀ i, c i ≠ v) (uv : Gᶜ.Adj u v) {x y : ℕ}
    (xy : x = 5 ∧ y = 4 ∨ x = 4 ∧ y = 5)
    (hu : ∀ i < 6, (G.Adj u (c i) ↔ i = 0 ∨ i = 2 ∨ i = 3 ∨ i = x))
    (hv : ∀ i < 6, (G.Adj v (c i) ↔ i = 0 ∨ i = 1 ∨ i = 3 ∨ i = y)) :
    HasRookCorner G ∨ HasDoubleDiamond G := by
  let g (k : ℕ) : V := if k < 6 then c k else if k = 6 then u else v
  have gc (k : ℕ) (hk : k < 6) : g k = c k := by simp only [g, hk, ite_true]
  have g6 : g 6 = u := rfl
  have g7 : g 7 = v := rfl
  have cases (k : ℕ) (hk : k < 8) : k < 6 ∨ k = 6 ∨ k = 7 := by omega
  have inj (a : ℕ) (ha : a < 8) (b : ℕ) (hb : b < 8) (e : g a = g b) : a = b := by
    rcases cases a ha with a6 | rfl | rfl <;> rcases cases b hb with b6 | rfl | rfl
    · rw [gc a a6, gc b b6, h.eq_iff] at e
      omega
    · rw [gc a a6, g6] at e
      exact (offu a e).elim
    · rw [gc a a6, g7] at e
      exact (offv a e).elim
    · rw [gc b b6, g6] at e
      exact (offu b e.symm).elim
    · rfl
    · rw [g6, g7] at e
      exact (uv.1 e).elim
    · rw [gc b b6, g7] at e
      exact (offv b e.symm).elim
    · rw [g6, g7] at e
      exact (uv.1 e.symm).elim
    · rfl
  have adj (a : ℕ) (ha : a < 8) (b : ℕ) (hb : b < 8) :
      G.Adj (g a) (g b) ↔ eightAdj x y a b = true := by
    have x6 : x < 6 ∧ y < 6 := by omega
    rcases cases a ha with a6 | rfl | rfl <;> rcases cases b hb with b6 | rfl | rfl
    · rw [gc a a6, gc b b6, h.adj_lt a6 b6]
      simp [eightAdj, a6, b6]
      omega
    · rw [gc a a6, g6, G.adj_comm, hu a a6]
      simp [eightAdj]
      omega
    · rw [gc a a6, g7, G.adj_comm, hv a a6]
      simp [eightAdj]
      omega
    · rw [gc b b6, g6, hu b b6]
      simp [eightAdj]
      omega
    · rw [g6]
      refine iff_of_false (G.loopless.irrefl _) ?_
      simp [eightAdj]
      omega
    · rw [g6, g7]
      refine iff_of_false uv.2 ?_
      simp [eightAdj]
      omega
    · rw [gc b b6, g7, hv b b6]
      simp [eightAdj]
      omega
    · rw [g6, g7]
      refine iff_of_false (fun e => uv.2 e.symm) ?_
      simp [eightAdj]
      omega
    · rw [g7]
      refine iff_of_false (G.loopless.irrefl _) ?_
      simp [eightAdj]
      omega
  rcases xy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · left
    let σ : Fin 8 → ℕ := ![0, 6, 5, 7, 3, 4, 1, 2]
    have lt : ∀ i, σ i < 8 := by decide
    have one : ∀ i j, σ i = σ j → i = j := by decide
    have table : ∀ i j : Fin 8, eightAdj 5 4 (σ i) (σ j) = true ↔
        i ≠ j ∧ (i.val / 3 = j.val / 3 ∨ i.val % 3 = j.val % 3) := by decide
    exact ⟨⟨fun i => g (σ i), fun i j e => one i j (inj _ (lt i) _ (lt j) e)⟩,
      fun i j => (adj _ (lt i) _ (lt j)).trans (table i j)⟩
  · right
    let σ : Bool × Fin 4 → ℕ := fun p => cond p.1 (![6, 3, 2, 4] p.2) (![0, 7, 1, 5] p.2)
    have lt : ∀ i, σ i < 8 := by decide
    have one : ∀ i j, σ i = σ j → i = j := by decide
    have table : ∀ i j : Bool × Fin 4, eightAdj 4 5 (σ i) (σ j) = true ↔
        i.1 = j.1 ∧ i.2 ≠ j.2 ∧ (i.2.val < 2 ∨ j.2.val < 2) ∨ i.1 ≠ j.1 ∧ i.2 = j.2 := by decide
    exact ⟨⟨fun i => g (σ i), fun i j e => one i j (inj _ (lt i) _ (lt j) e)⟩,
      fun i j => (adj _ (lt i) _ (lt j)).trans (table i j)⟩

/-- In a slender graph, let the vertices `c 0` and `c 3` of a hole with six vertices be adjacent to
all of `X`. Then no antipath through `X` that joins `c 1` and `c 2` is at most as long as every
antipath through `X` that joins `c 4` and `c 5`. -/
private theorem no_least_antipath (hG : Slender G) {X : Set V} {c : ℕ → V}
    (h : InducedHole G c 6) (off : ∀ i, c i ∉ X) (c0 : CompleteTo G X (c 0))
    (c3 : CompleteTo G X (c 3)) {q : ℕ → V} {m : ℕ} (hq : InducedSeq Gᶜ q m) (q0 : q 0 = c 1)
    (qm : q m = c 2) (inX : ∀ s, 0 < s → s < m → q s ∈ X)
    (least : ∀ (r : ℕ → V) (l : ℕ), InducedSeq Gᶜ r l → r 0 = c 4 → r l = c 5 →
      (∀ s, 0 < s → s < l → r s ∈ X) → m ≤ l) : False := by
  have cne (i j : ℕ) (hi : i < 6) (hj : j < 6) (ij : i ≠ j) : c i ≠ c j := fun e => by
    have := h.eq_iff.mp e
    omega
  have co (i j : ℕ) (hi : i < 6) (hj : j < 6) (ij : i ≠ j)
      (no : ¬(j = i + 1 ∨ i = j + 1 ∨ i = 0 ∧ j + 1 = 6 ∨ j = 0 ∧ i + 1 = 6)) :
      Gᶜ.Adj (c i) (c j) := ⟨cne i j hi hj ij, fun e => no ((h.adj_lt hi hj).mp e)⟩
  have e12 : G.Adj (c 1) (c 2) := h.adj_succ 1
  have m2 : 2 ≤ m := by
    by_contra lt
    obtain rfl | rfl : m = 0 ∨ m = 1 := by omega
    · exact e12.ne (q0.symm.trans qm)
    · have := (hq 0 1 Nat.one_pos le_rfl).2.mpr rfl
      rw [q0, qm] at this
      exact this.2 e12
  have qne (s : ℕ) (s0 : 0 < s) (sm : s < m) (i : ℕ) : q s ≠ c i := fun e =>
    off i (by rw [← e]; exact inX s s0 sm)
  -- closed through `c 3` and `c 0`, the antipath is seen to be odd
  have odd : Odd m := by
    have hr := inducedSeq_three (G := Gᶜ) (co 1 3 (by omega) (by omega) (by omega) (by omega))
      (co 3 0 (by omega) (by omega) (by omega) (by omega))
      (co 0 2 (by omega) (by omega) (by omega) (by omega)) (h.adj_succ 0).ne' e12.ne
      (h.adj_succ 2).ne' (fun e => e.2 (h.adj_succ 0).symm) (fun e => e.2 e12)
      fun e => e.2 (h.adj_succ 2).symm
    obtain ⟨a, ha⟩ := hG.berge.compl.even_add hq hr m2 (by omega) q0.symm qm.symm
      fun s t s0 sm t0 t3 => by
        obtain rfl | rfl : t = 1 ∨ t = 2 := by omega
        · have e : G.Adj (q s) (c 3) := c3 _ (inX s s0 sm)
          exact ⟨e.ne, fun e' => e'.2 e⟩
        · have e : G.Adj (q s) (c 0) := c0 _ (inX s s0 sm)
          exact ⟨e.ne, fun e' => e'.2 e⟩
    exact ⟨a - 2, by omega⟩
  have m3 : 3 ≤ m := by
    obtain ⟨a, ha⟩ := odd
    omega
  -- an antipath through `X` that misses `c 4` and `c 5` only at its two ends
  have build (u : ℕ → V) (D : ℕ) (hu : InducedSeq Gᶜ u D) (uX : ∀ s ≤ D, u s ∈ X)
      (s4 : ∀ s ≤ D, (¬G.Adj (u s) (c 4) ↔ s = 0)) (s5 : ∀ s ≤ D, (¬G.Adj (u s) (c 5) ↔ s = D)) :
      m ≤ D + 2 := by
    have une (s : ℕ) (hs : s ≤ D) (i : ℕ) : u s ≠ c i := fun e =>
      off i (by rw [← e]; exact uX s hs)
    have l1 := hu.cons (z := c 4) (fun s hs => une s hs 4) fun s hs => by
      rw [compl_adj, ← s4 s hs]
      exact ⟨And.right, fun e => ⟨une s hs 4, e⟩⟩
    have v0 : joinSeq (fun _ => c 4) 0 u 0 = c 4 := joinSeq_left le_rfl
    have vs (s : ℕ) (s0 : 0 < s) : joinSeq (fun _ => c 4) 0 u s = u (s - 1) := joinSeq_right s0
    have l2 := l1.snoc (z := c 5) (fun s hs => by
        by_cases s0 : s = 0
        · rw [s0, v0]
          exact cne 4 5 (by omega) (by omega) (by omega)
        · rw [vs s (by omega)]
          exact une _ (by omega) 5) fun s hs => by
        by_cases s0 : s = 0
        · rw [s0, v0]
          exact iff_of_false (fun e => e.2 (h.adj_succ 4)) (by omega)
        · rw [vs s (by omega), compl_adj]
          have := s5 (s - 1) (by omega)
          exact ⟨fun e => by have := this.mp e.2; omega,
            fun e => ⟨une _ (by omega) 5, this.mpr (by omega)⟩⟩
    refine least _ _ l2 ((joinSeq_left (Nat.zero_le _)).trans v0)
      (joinSeq_right (Nat.lt_succ_self _)) fun s s0 sl => ?_
    rw [joinSeq_left (by omega), vs s s0]
    exact uX _ (by omega)
  -- so any two vertices of the antipath missing `c 4` and `c 5` are at distance `m - 2`
  let Pair (i j : ℕ) : Prop := 0 < i ∧ i < m ∧ 0 < j ∧ j < m ∧ ¬G.Adj (q i) (c 4) ∧
    ¬G.Adj (q j) (c 5)
  have dist (i j : ℕ) (p : Pair i j) : m ≤ (i - j) + (j - i) + 2 := by
    classical
    have ex : ∃ D i j, Pair i j ∧ (i - j) + (j - i) = D := ⟨_, i, j, p, rfl⟩
    obtain ⟨a, b, pab, hD⟩ := Nat.find_spec ex
    have mini (a' b' : ℕ) (p' : Pair a' b') : (a - b) + (b - a) ≤ (a' - b') + (b' - a') := by
      rw [hD]
      exact Nat.find_min' ex ⟨a', b', p', rfl⟩
    refine le_trans ?_ (Nat.add_le_add_right (mini i j p) 2)
    obtain ⟨a0, am, b0, bm, na, nb⟩ := pab
    by_cases ab : a ≤ b
    · have := build (fun s => q (a + s)) (b - a) (hq.segment ab (by omega))
        (fun s hs => inX _ (by omega) (by omega))
        (fun s hs => ⟨fun e => by
          have := mini (a + s) b ⟨by omega, by omega, b0, bm, e, nb⟩
          omega, fun e => by rw [e]; exact na⟩)
        (fun s hs => ⟨fun e => by
          have := mini a (a + s) ⟨a0, am, by omega, by omega, na, e⟩
          omega, fun e => by rw [e, show a + (b - a) = b by omega]; exact nb⟩)
      omega
    · have line : InducedSeq Gᶜ (fun s => q (a - s)) (a - b) :=
        ((hq.segment (s := b) (t := a) (by omega) (by omega)).reverse).congr fun s hs => by
          rw [show b + (a - b - s) = a - s by omega]
      have := build _ _ line (fun s hs => inX _ (by omega) (by omega))
        (fun s hs => ⟨fun e => by
          have := mini (a - s) b ⟨by omega, by omega, b0, bm, e, nb⟩
          omega, fun e => by rw [e]; exact na⟩)
        (fun s hs => ⟨fun e => by
          have := mini a (a - s) ⟨a0, am, by omega, by omega, na, e⟩
          omega, fun e => by rw [e, show a - (a - b) = b by omega]; exact nb⟩)
      omega
  obtain ⟨i, i0, im, ni⟩ := hG.berge.exists_inner_not_adj hq odd m2 (z := c 4)
    (by rw [q0]; exact co 1 4 (by omega) (by omega) (by omega) (by omega))
    (by rw [qm]; exact co 2 4 (by omega) (by omega) (by omega) (by omega))
  obtain ⟨j, j0, jm, nj⟩ := hG.berge.exists_inner_not_adj hq odd m2 (z := c 5)
    (by rw [q0]; exact co 1 5 (by omega) (by omega) (by omega) (by omega))
    (by rw [qm]; exact co 2 5 (by omega) (by omega) (by omega) (by omega))
  have d := dist i j ⟨i0, im, j0, jm, ni, nj⟩
  -- `c 4` misses one end of the inner antipath and `c 5` the other one
  have only4 (s : ℕ) (s0 : 0 < s) (sm : s < m) : ¬G.Adj (q s) (c 4) ↔ s = i := by
    refine ⟨fun e => ?_, fun e => by rw [e]; exact ni⟩
    have := dist s j ⟨s0, sm, j0, jm, e, nj⟩
    omega
  have only5 (s : ℕ) (s0 : 0 < s) (sm : s < m) : ¬G.Adj (q s) (c 5) ↔ s = j := by
    refine ⟨fun e => ?_, fun e => by rw [e]; exact nj⟩
    have := dist i s ⟨i0, im, s0, sm, ni, e⟩
    omega
  have ends : i = 1 ∧ j + 1 = m ∨ i + 1 = m ∧ j = 1 := by omega
  have see (s : ℕ) (s0 : 0 < s) (sm : s < m) (k : ℕ) : Gᶜ.Adj (q s) (c k) ↔ ¬G.Adj (q s) (c k) :=
    ⟨And.right, fun e => ⟨qne s s0 sm k, e⟩⟩
  have at1 (s : ℕ) (s0 : 0 < s) (sm : s < m) : Gᶜ.Adj (q s) (c 1) ↔ s = 1 := by
    rw [← q0, hq.adj_iff sm.le (Nat.zero_le _)]
    omega
  have at2 (s : ℕ) (s0 : 0 < s) (sm : s < m) : Gᶜ.Adj (q s) (c 2) ↔ s + 1 = m := by
    rw [← qm, hq.adj_iff sm.le le_rfl]
    omega
  by_cases long : 4 ≤ m
  · -- a long prism in the complement
    have line := hq.segment (s := 1) (t := m - 1) (by omega) (by omega)
    apply hG.prismDual
    rcases ends with ⟨rfl, jm'⟩ | ⟨im', rfl⟩
    · refine hasLongPrism_of_path line (by omega) (a := c 4) (a' := c 2) (b := c 1) (b' := c 5)
        (co 4 1 (by omega) (by omega) (by omega) (by omega))
        (co 2 5 (by omega) (by omega) (by omega) (by omega))
        (co 4 2 (by omega) (by omega) (by omega) (by omega))
        (co 1 5 (by omega) (by omega) (by omega) (by omega)) (fun e => e.2 (h.adj_succ 4))
        (fun e => e.2 e12) (fun s hs => ⟨qne _ (by omega) (by omega) 4, ?_⟩)
        (fun s hs => ⟨qne _ (by omega) (by omega) 1, ?_⟩)
        (fun s hs => ⟨qne _ (by omega) (by omega) 2, ?_⟩)
        fun s hs => ⟨qne _ (by omega) (by omega) 5, ?_⟩
      · rw [see _ (by omega) (by omega), only4 _ (by omega) (by omega)]
        omega
      · rw [at1 _ (by omega) (by omega)]
        omega
      · rw [at2 _ (by omega) (by omega)]
        omega
      · rw [see _ (by omega) (by omega), only5 _ (by omega) (by omega)]
        omega
    · refine hasLongPrism_of_path line (by omega) (a := c 1) (a' := c 4) (b := c 5) (b' := c 2)
        (co 1 5 (by omega) (by omega) (by omega) (by omega))
        (co 4 2 (by omega) (by omega) (by omega) (by omega))
        (co 1 4 (by omega) (by omega) (by omega) (by omega))
        (co 5 2 (by omega) (by omega) (by omega) (by omega)) (fun e => e.2 e12)
        (fun e => e.2 (h.adj_succ 4).symm) (fun s hs => ⟨qne _ (by omega) (by omega) 1, ?_⟩)
        (fun s hs => ⟨qne _ (by omega) (by omega) 5, ?_⟩)
        (fun s hs => ⟨qne _ (by omega) (by omega) 4, ?_⟩)
        fun s hs => ⟨qne _ (by omega) (by omega) 2, ?_⟩
      · rw [at1 _ (by omega) (by omega)]
        omega
      · rw [see _ (by omega) (by omega), only5 _ (by omega) (by omega)]
        omega
      · rw [see _ (by omega) (by omega), only4 _ (by omega) (by omega)]
        omega
      · rw [at2 _ (by omega) (by omega)]
        omega
  -- eight vertices are left
  obtain rfl : m = 3 := by omega
  have adj (s : ℕ) (s0 : 0 < s) (sm : s < 3) (k : ℕ) (hk : k < 6) : G.Adj (q s) (c k) ↔
      k = 0 ∨ k = 3 ∨ k = 1 ∧ s ≠ 1 ∨ k = 2 ∧ s ≠ 2 ∨ k = 4 ∧ s ≠ i ∨ k = 5 ∧ s ≠ j := by
    have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl
    · exact iff_of_true (c0 _ (inX s s0 sm)) (Or.inl rfl)
    · have := not_congr (at1 s s0 sm)
      rw [see s s0 sm, not_not] at this
      rw [this]
      omega
    · have := not_congr (at2 s s0 sm)
      rw [see s s0 sm, not_not] at this
      rw [this]
      omega
    · exact iff_of_true (c3 _ (inX s s0 sm)) (Or.inr (Or.inl rfl))
    · have := not_congr (only4 s s0 sm)
      rw [not_not] at this
      rw [this]
      omega
    · have := not_congr (only5 s s0 sm)
      rw [not_not] at this
      rw [this]
      omega
  rcases rook_or_diamond h (u := q 1) (v := q 2) (x := if i = 1 then 5 else 4)
    (y := if i = 1 then 4 else 5) (fun k => (qne 1 (by omega) (by omega) k).symm)
    (fun k => (qne 2 (by omega) (by omega) k).symm) ((hq 1 2 (by omega) (by omega)).2.mpr rfl)
    (by split_ifs <;> omega) (fun k hk => by
      rw [adj 1 (by omega) (by omega) k hk]
      split_ifs <;> omega) (fun k hk => by
      rw [adj 2 (by omega) (by omega) k hk]
      split_ifs <;> omega) with r | r
  · exact hG.tetra r.tetra
  · exact hG.diamond r

/-- **Even gaps on a hole** (a form of 15.5 in the reference). In a slender graph, let a finite set
`X` that is connected in the complement avoid a hole with `n` vertices. For `2 ≤ L ≤ n - 2`, suppose
that the first and the last vertex of the arc `c 0, …, c L` are adjacent to all of `X`, but no
vertex between them is. Then `L` is even. No further vertex adjacent to all of `X` is needed
here.

Source: [M. Chudnovsky, N. Robertson, P. Seymour and R. Thomas, *The strong perfect graph theorem*
(15.5)][chudnovsky2006strong]. -/
theorem Slender.even_gap (hG : Slender G) {X : Set V} (fin : X.Finite)
    (conn : ((Gᶜ).induce X).Preconnected) {c : ℕ → V} {n L : ℕ} (h : InducedHole G c n)
    (off : ∀ i, c i ∉ X) (two : 2 ≤ L) (Ln : L + 2 ≤ n) (first : CompleteTo G X (c 0))
    (last : CompleteTo G X (c L)) (none : ∀ i, 0 < i → i < L → ¬CompleteTo G X (c i)) :
    Even L := by
  by_contra odd
  rw [Nat.not_even_iff_odd] at odd
  obtain ⟨a, ha⟩ := id odd
  obtain ⟨b, hb⟩ := hG.berge.even_hole h
  have path := h.path.take (t := L) (by omega)
  have edge (i : ℕ) (hi : i < L) : ¬(CompleteTo G X (c i) ∧ CompleteTo G X (c (i + 1))) := by
    rintro ⟨e1, e2⟩
    by_cases i0 : i = 0
    · exact none (i + 1) (by omega) (by omega) e2
    · exact none i (by omega) hi e1
  rcases hG.berge.short_odd_seq hG.prism fin conn path odd (fun i _ => off i) first last with
    ⟨i, hi, e⟩ | ⟨rfl, q, m, hq, -, q0, qm, inX⟩
  · exact edge i hi e
  -- the other vertices do not see all of `X`, since they miss `c 1` and `c 2`
  have others (i : ℕ) (i4 : 4 ≤ i) (iN : i < n) : ¬CompleteTo G X (c i) := by
    intro e
    obtain ⟨j, j0, j3, adj⟩ := hG.berge.sees_interior fin conn path odd (fun i _ => off i) first
      last edge e
    have := (h.adj_lt iN (by omega)).mp adj
    omega
  have end' : CompleteTo G X (c (3 + (n - 3))) := by
    rw [show 3 + (n - 3) = 0 + n by omega, h.periodic]
    exact first
  rcases hG.berge.short_odd_seq hG.prism fin conn (h.arc 3 (L := n - 3) (by omega))
    ⟨b - 2, by omega⟩ (fun i _ => off (3 + i)) last end' with ⟨i, hi, e1, e2⟩ | ⟨n3, -⟩
  · by_cases i0 : i = 0
    · exact others (3 + (i + 1)) (by omega) (by omega) e2
    · exact others (3 + i) (by omega) (by omega) e1
  obtain rfl : n = 6 := by omega
  -- take the shorter of the antipaths at the two gaps
  classical
  let P (c : ℕ → V) (m : ℕ) : Prop := ∃ q : ℕ → V, InducedSeq Gᶜ q m ∧ q 0 = c 1 ∧ q m = c 2 ∧
    ∀ s, 0 < s → s < m → q s ∈ X
  have ex : ∃ m, P c m ∨ P (fun i => c (3 + i)) m := ⟨m, Or.inl ⟨q, hq, q0, qm, inX⟩⟩
  have mini (l : ℕ) (p : P c l ∨ P (fun i => c (3 + i)) l) : Nat.find ex ≤ l :=
    Nat.find_min' ex p
  rcases Nat.find_spec ex with ⟨r, hr, r0, rm, inr⟩ | ⟨r, hr, r0, rm, inr⟩
  · exact no_least_antipath hG h off first last hr r0 rm inr
      fun u l hu u0 ul inu => mini l (Or.inr ⟨u, hu, u0, ul, inu⟩)
  · exact no_least_antipath hG (h.shift 3) (fun i => off (3 + i)) last end' hr r0 rm inr
      fun u l hu u0 ul inu => mini l (Or.inl ⟨u, hu, u0.trans (h.periodic 1),
        ul.trans (h.periodic 2), inu⟩)

end SimpleGraph.Berge
