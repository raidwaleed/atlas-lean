/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.Berge.Attachments

/-! # Common neighbours of a set near an odd path or a triangle

Let `X` be a finite vertex set in a Berge graph, connected in the complement. This file proves two
statements about the vertices that are complete to `X`.

Take an induced path of odd length outside `X` whose two ends are complete to `X`, while no edge of
it has both ends complete to `X`. Then every vertex complete to `X` has a neighbour among the first
two vertices of the path, or its only neighbour among the inner vertices is the last of them (2.5 of
the reference). Now take three disjoint connected sets outside `X` with exactly three edges between
them, which form a triangle. If each of the sets contains a vertex complete to `X`, then two
vertices of the triangle are complete to `X`, or one is and each vertex complete to `X` has a
neighbour among the other two (2.8, where the sets are paths).

## References

* [M. Chudnovsky, N. Robertson, P. Seymour and R. Thomas, *The strong perfect graph
  theorem*][chudnovsky2006strong]
-/

public section

namespace SimpleGraph

open Berge Berge.Internal

variable {V : Type*} {G : SimpleGraph V}

/-- **Where a complete vertex meets an odd path.** In a Berge graph, let `X` be a finite set
connected in the complement and let an odd induced path off `X` have ends, but no edge, complete to
`X`. A common neighbour of `X` is then adjacent to one of the first two vertices of the path, or it
is adjacent to the last vertex but one and no other inner vertex.

This is 2.5 of the reference, with the hypothesis that `X` is connected in the complement.

Source: [M. Chudnovsky, N. Robertson, P. Seymour and R. Thomas, *The strong perfect graph theorem*
(2.5)][chudnovsky2006strong]. -/
theorem IsBerge.sees_early (hG : IsBerge G) {X : Set V} (fin : X.Finite)
    (conn : ((Gᶜ).induce X).Preconnected) {w : ℕ → V} {L : ℕ} (h : InducedSeq G w L) (odd : Odd L)
    (off : ∀ i ≤ L, w i ∉ X) (first : CompleteTo G X (w 0)) (last : CompleteTo G X (w L))
    (none : ∀ i < L, ¬(CompleteTo G X (w i) ∧ CompleteTo G X (w (i + 1)))) {v : V}
    (hv : CompleteTo G X v) :
    G.Adj v (w 0) ∨ G.Adj v (w 1) ∨ ∀ i, 0 < i → i < L → (G.Adj v (w i) ↔ i + 1 = L) := by
  by_contra! no
  obtain ⟨n0, n1, i, i0, iL, ni⟩ := no
  -- some inner vertex other than the last one is seen
  obtain ⟨j, j2, jL, sj⟩ : ∃ j, 2 ≤ j ∧ j + 2 ≤ L ∧ G.Adj v (w j) := by
    obtain ⟨j, j0, jL, sj⟩ := hG.sees_interior fin conn h odd off first last none hv
    have j1 : j ≠ 1 := by
      rintro rfl
      exact n1 sj
    by_cases jl : j + 1 = L
    · rcases ni with ⟨si, il⟩ | ⟨si, il⟩
      · have i1 : i ≠ 1 := by
          rintro rfl
          exact n1 si
        exact ⟨i, by omega, by omega, si⟩
      · exact (si (by rw [show i = j by omega]; exact sj)).elim
    · exact ⟨j, by omega, by omega, sj⟩
  rcases hG.odd_seq_attachment fin conn h odd off first last with ⟨i, iL, e⟩ | ⟨rfl, -⟩ |
    ⟨five, a, ha, b, hb, ab, sa, sb⟩
  · exact none i iL e
  · omega
  -- with a leap, the vertex is linked to a triangle at the beginning of the path
  have aw (i : ℕ) (hi : i ≤ L) : a ≠ w i := fun e => off i hi (by rw [← e]; exact ha)
  have bw (i : ℕ) (hi : i ≤ L) : b ≠ w i := fun e => off i hi (by rw [← e]; exact hb)
  let K₀ : Set V := {w 0, b}
  let K₁ : Set V := {v | ∃ i ≤ L - 3, w (1 + i) = v}
  have k01 : ∀ x ∈ K₀, ∀ y ∈ K₁, x ≠ y ∧ (G.Adj x y ↔ x = w 0 ∧ y = w 1) := by
    rintro x (rfl | rfl) y ⟨i, hi, rfl⟩
    · have := h 0 (1 + i) (by omega) (by omega)
      refine ⟨this.1, this.2.trans ⟨fun e => ⟨rfl, ?_⟩, fun e => ?_⟩⟩
      · rw [show 1 + i = 1 by omega]
      · have := h.inj (by omega) (by omega) e.2
        omega
    · refine ⟨bw _ (by omega), iff_of_false (fun e => ?_) fun e => bw 0 (Nat.zero_le _) e.1⟩
      have := (sb (1 + i) (by omega)).mp e
      omega
  have k02 : ∀ x ∈ K₀, ∀ y ∈ ({a} : Set V), x ≠ y ∧ (G.Adj x y ↔ x = w 0 ∧ y = a) := by
    rintro x (rfl | rfl) y rfl
    · exact ⟨(aw 0 (Nat.zero_le _)).symm, iff_of_true (first _ ha).symm ⟨rfl, rfl⟩⟩
    · exact ⟨ab.1.symm, iff_of_false (fun e => ab.2 e.symm) fun e => bw 0 (Nat.zero_le _) e.1⟩
  have k12 : ∀ x ∈ K₁, ∀ y ∈ ({a} : Set V), x ≠ y ∧ (G.Adj x y ↔ x = w 1 ∧ y = a) := by
    rintro x ⟨i, hi, rfl⟩ y rfl
    refine ⟨(aw _ (by omega)).symm, ?_⟩
    rw [G.adj_comm, sa _ (by omega)]
    refine ⟨fun e => ⟨?_, rfl⟩, fun e => ?_⟩
    · rw [show 1 + i = 1 by omega]
    · have := h.inj (by omega) (by omega) e.1
      omega
  have pair : (G.induce {w 0, b}).Preconnected :=
    preconnected_insert (preconnected_singleton b) rfl (first _ hb).symm
  rcases hG.linked_triangle_sets (K := K₀) (L := K₁) (M := {a}) (v := v) (Or.inl rfl)
    ⟨0, Nat.zero_le _, rfl⟩ rfl pair
    (h.segment (s := 1) (t := L - 2) (by omega) (by omega)).preconnected
    Preconnected.of_subsingleton k01 k02 k12 ⟨b, Or.inr rfl, (hv b hb).symm⟩
    ⟨w j, ⟨j - 1, by omega, by rw [show 1 + (j - 1) = j by omega]⟩, sj⟩ ⟨a, rfl, (hv a ha).symm⟩
    with e | e | e
  exacts [n0 e.1, n0 e.1, n1 e.1]

/-- **Common neighbours at a triangle.** In a Berge graph take three pairwise disjoint connected
sets and, outside them, a finite set `X` that is connected in the complement. Suppose the only edges
between the three sets form a triangle and each set contains a vertex complete to `X`. Either at
least two triangle vertices are complete to `X`, or one is and each common neighbour of `X` has a
neighbour among the other two triangle vertices.

This is 2.8 of the reference, with connected sets in place of paths. There the second case adds that
the other two paths have one edge each. This follows, since a vertex complete to `X` on one of them
has a neighbour among the two triangle vertices, which must be the one on its own path.

Source: [M. Chudnovsky, N. Robertson, P. Seymour and R. Thomas, *The strong perfect graph theorem*
(2.8)][chudnovsky2006strong]. -/
theorem IsBerge.linked_set (hG : IsBerge G) {X : Set V} (fin : X.Finite)
    (conn : ((Gᶜ).induce X).Preconnected) {a : Fin 3 → V} {K : Fin 3 → Set V}
    (mem : ∀ i, a i ∈ K i) (connK : ∀ i, (G.induce (K i)).Preconnected)
    (apart : ∀ i j, i ≠ j → ∀ x ∈ K i, ∀ y ∈ K j, x ≠ y ∧ (G.Adj x y ↔ x = a i ∧ y = a j))
    (off : ∀ i, ∀ x ∈ K i, x ∉ X) (sees : ∀ i, ∃ x ∈ K i, CompleteTo G X x) :
    (∃ i j, i ≠ j ∧ CompleteTo G X (a i) ∧ CompleteTo G X (a j)) ∨
      ∃ i j k, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ CompleteTo G X (a k) ∧
        ∀ v, CompleteTo G X v → G.Adj v (a i) ∨ G.Adj v (a j) := by
  by_cases two : ∃ i j, i ≠ j ∧ CompleteTo G X (a i) ∧ CompleteTo G X (a j)
  · exact Or.inl two
  right
  push Not at two
  -- in each set, an induced path from the corner, stopped at its first vertex complete to `X`
  have short (i : Fin 3) : ∃ (w : ℕ → V) (L : ℕ), InducedSeq G w L ∧ w 0 = a i ∧
      CompleteTo G X (w L) ∧ (∀ s < L, ¬CompleteTo G X (w s)) ∧ ∀ s, w s ∈ K i :=
    exists_inducedSeq_first (connK i) (mem i) (sees i)
  choose w L line w0 wL before inK using short
  obtain ⟨i, j, k, ij, ik, jk, par⟩ : ∃ i j k : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
      L i % 2 = L j % 2 := by
    by_cases h₁ : L 0 % 2 = L 1 % 2
    · exact ⟨0, 1, 2, by decide, by decide, by decide, h₁⟩
    by_cases h₂ : L 0 % 2 = L 2 % 2
    · exact ⟨0, 2, 1, by decide, by decide, by decide, h₂⟩
    exact ⟨1, 2, 0, by decide, by decide, by decide, by omega⟩
  -- the two paths of the same parity form one odd path
  have joined (i j : Fin 3) (ij : i ≠ j) :
      InducedSeq G (joinSeq (fun s => w i (L i - s)) (L i) (w j)) (L i + L j + 1) :=
    (line i).reverse.join (line j) fun s hs t ht => by
      have := apart i j ij _ (inK i (L i - s)) _ (inK j t)
      refine ⟨this.1, this.2.trans ⟨fun e => ⟨?_, ?_⟩, fun e => ⟨?_, ?_⟩⟩⟩
      · have := (line i).inj (by omega) (Nat.zero_le _) (e.1.trans (w0 i).symm)
        omega
      · exact (line j).inj ht (Nat.zero_le _) (e.2.trans (w0 j).symm)
      · rw [e.1, Nat.sub_self, w0]
      · rw [e.2, w0]
  have at1 (i j : Fin 3) (s : ℕ) (hs : s ≤ L i) :
      joinSeq (fun s => w i (L i - s)) (L i) (w j) s = w i (L i - s) := joinSeq_left hs
  have at2 (i j : Fin 3) (s : ℕ) (hs : L i < s) :
      joinSeq (fun s => w i (L i - s)) (L i) (w j) s = w j (s - (L i + 1)) := joinSeq_right hs
  have offJ (i j : Fin 3) (s : ℕ) : joinSeq (fun s => w i (L i - s)) (L i) (w j) s ∉ X := by
    by_cases hs : s ≤ L i
    · rw [at1 i j s hs]
      exact off i _ (inK i _)
    · rw [at2 i j s (by omega)]
      exact off j _ (inK j _)
  have inner (i j : Fin 3) (s : ℕ) (s0 : 0 < s) (sL : s < L i + L j + 1) :
      ¬CompleteTo G X (joinSeq (fun s => w i (L i - s)) (L i) (w j) s) := by
    by_cases hs : s ≤ L i
    · rw [at1 i j s hs]
      exact before i _ (by omega)
    · rw [at2 i j s (by omega)]
      exact before j _ (by omega)
  have first (i j : Fin 3) :
      CompleteTo G X (joinSeq (fun s => w i (L i - s)) (L i) (w j) 0) := by
    rw [at1 i j 0 (Nat.zero_le _), Nat.sub_zero]
    exact wL i
  have last (i j : Fin 3) :
      CompleteTo G X (joinSeq (fun s => w i (L i - s)) (L i) (w j) (L i + L j + 1)) := by
    rw [at2 i j _ (by omega), show L i + L j + 1 - (L i + 1) = L j by omega]
    exact wL j
  have long (i j : Fin 3) (ij : i ≠ j) : 0 < L i + L j := by
    by_contra zero
    refine two i j ij ?_ ?_
    · have := wL i
      rwa [show L i = 0 by omega, w0] at this
    · have := wL j
      rwa [show L j = 0 by omega, w0] at this
  have edge (i j : Fin 3) (ij : i ≠ j) (s : ℕ) (sL : s < L i + L j + 1) :
      ¬(CompleteTo G X (joinSeq (fun s => w i (L i - s)) (L i) (w j) s) ∧
        CompleteTo G X (joinSeq (fun s => w i (L i - s)) (L i) (w j) (s + 1))) := by
    rintro ⟨e1, e2⟩
    have := long i j ij
    by_cases s0 : s = 0
    · exact inner i j (s + 1) (by omega) (by omega) e2
    · exact inner i j s (by omega) sL e1
  have odd : Odd (L i + L j + 1) := by
    rw [Nat.odd_iff]
    omega
  -- the third corner sees all of `X`, and it sees exactly the two corners on that path
  have lk : L k = 0 := by
    obtain ⟨s, s0, sL, e⟩ := hG.sees_interior fin conn (joined i j ij) odd (fun s _ => offJ i j s)
      (first i j) (last i j) (edge i j ij) (wL k)
    by_cases hs : s ≤ L i
    · rw [at1 i j s hs] at e
      exact (line k).inj le_rfl (Nat.zero_le _)
        (((apart k i ik.symm _ (inK k _) _ (inK i _)).2.mp e).1.trans (w0 k).symm)
    · rw [at2 i j s (by omega)] at e
      exact (line k).inj le_rfl (Nat.zero_le _)
        (((apart k j jk.symm _ (inK k _) _ (inK j _)).2.mp e).1.trans (w0 k).symm)
  have ck : CompleteTo G X (a k) := by
    have := wL k
    rwa [lk, w0] at this
  have pos (i : Fin 3) (ik : i ≠ k) : 0 < L i := by
    by_contra zero
    refine two i k ik ?_ ck
    have := wL i
    rwa [show L i = 0 by omega, w0] at this
  have tri (i j : Fin 3) (ij : i ≠ j) : G.Adj (a i) (a j) :=
    (apart i j ij _ (mem i) _ (mem j)).2.mpr ⟨rfl, rfl⟩
  -- so both paths have one edge
  have small (i j : Fin 3) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
      (odd : Odd (L i + L j + 1)) : L i = 1 := by
    have pi := pos i ik
    have pj := pos j jk
    rcases hG.sees_early fin conn (joined i j ij) odd (fun s _ => offJ i j s) (first i j)
      (last i j) (edge i j ij) ck with e | e | e
    · rw [at1 i j 0 (Nat.zero_le _)] at e
      have := (line i).inj (by omega) (Nat.zero_le _)
        (((apart k i ik.symm _ (mem k) _ (inK i _)).2.mp e).2.trans (w0 i).symm)
      omega
    · rw [at1 i j 1 (by omega)] at e
      have := (line i).inj (by omega) (Nat.zero_le _)
        (((apart k i ik.symm _ (mem k) _ (inK i _)).2.mp e).2.trans (w0 i).symm)
      omega
    · have := (e (L i) (by omega) (by omega)).mp (by
        rw [at1 i j _ le_rfl, Nat.sub_self, w0]
        exact tri k i ik.symm)
      omega
  have li := small i j ij ik jk odd
  have lj := small j i ij.symm jk ik (by rwa [Nat.add_comm (L j) (L i)])
  refine ⟨i, j, k, ij, ik, jk, ck, fun v hv => ?_⟩
  obtain ⟨s, s0, sL, e⟩ := hG.sees_interior fin conn (joined i j ij) odd (fun s _ => offJ i j s)
    (first i j) (last i j) (edge i j ij) hv
  obtain rfl | rfl : s = 1 ∨ s = 2 := by omega
  · rw [at1 i j 1 (by omega), show L i - 1 = 0 by omega, w0] at e
    exact Or.inl e
  · rw [at2 i j 2 (by omega), show 2 - (L i + 1) = 0 by omega, w0] at e
    exact Or.inr e

end SimpleGraph
