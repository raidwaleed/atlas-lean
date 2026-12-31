/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.Berge.InducedSeq

/-! # Balanced pairs of sets in Berge graphs

Let `A` and `B` be sets of vertices in a graph. The pair `(A, B)` is balanced if every induced path
between two vertices of `B` with all inner vertices in `A`, and every induced antipath between two
vertices of `A` with all inner vertices in `B`, has even length as soon as it has an inner vertex.
The definition does not ask that `A` and `B` be disjoint. It speaks of sequences of vertices;
`balancedPair_iff` says the same with embeddings of path graphs.

In a Berge graph, a vertex outside `A` that is adjacent to all of `B` and to nothing in `A` makes
the pair `(A, B)` balanced (2.6 of the reference). Now let `A` and `B` be disjoint and `(A, B)`
balanced. If `A` is finite and connected and contains a neighbour of each vertex of `B`, then
`(W, B)` is balanced for every set `W` that is disjoint from `A` and has no edge to `A`. The other
half of 2.7 exchanges the two sets and passes to the complement. These lemmas serve to find balanced
skew partitions.

## References

* [M. Chudnovsky, N. Robertson, P. Seymour and R. Thomas, *The strong perfect graph theorem*
  (Sections 1 and 2)][chudnovsky2006strong]
-/

public section

namespace SimpleGraph.Berge

open SimpleGraph.Berge.Internal

variable {V : Type*} {G : SimpleGraph V}

/-- **Balanced pair.** Induced paths through `A` between vertices of `B`, and induced antipaths
through `B` between vertices of `A`, must have even length if they have an inner vertex. This
records the parity conditions only; the source also assumes `A` and `B` disjoint.

Source: [M. Chudnovsky, N. Robertson, P. Seymour and R. Thomas, *The strong perfect graph theorem*
(Section 1, p. 2)][chudnovsky2006strong]. -/
structure BalancedPair (G : SimpleGraph V) (A B : Set V) : Prop where
  /-- Induced paths with ends in `B` and nonempty interior in `A` are even. -/
  paths : ∀ (w : ℕ → V) (L : ℕ), InducedSeq G w L → 2 ≤ L → w 0 ∈ B → w L ∈ B →
    (∀ i, 0 < i → i < L → w i ∈ A) → Even L
  /-- Induced antipaths with ends in `A` and nonempty interior in `B` are even. -/
  antipaths : ∀ (w : ℕ → V) (L : ℕ), InducedSeq Gᶜ w L → 2 ≤ L → w 0 ∈ A → w L ∈ A →
    (∀ i, 0 < i → i < L → w i ∈ B) → Even L

/- Reversing a balanced pair gives a balanced pair in the complement. -/
theorem BalancedPair.compl {A B : Set V} (h : BalancedPair G A B) : BalancedPair Gᶜ B A :=
  ⟨h.antipaths, by rw [compl_compl]; exact h.paths⟩

/- A pair is balanced as soon as the exchanged pair is balanced in the complement. -/
theorem BalancedPair.of_compl {A B : Set V} (h : BalancedPair Gᶜ B A) : BalancedPair G A B := by
  have := h.compl
  rwa [compl_compl] at this

/- Restricting both sets of a balanced pair preserves balance. -/
theorem BalancedPair.mono {A A' B B' : Set V} (h : BalancedPair G A B) (a : A' ⊆ A) (b : B' ⊆ B) :
    BalancedPair G A' B' :=
  ⟨fun w L hw two x y mid => h.paths w L hw two (b x) (b y) fun i i0 iL => a (mid i i0 iL),
    fun w L hw two x y mid => h.antipaths w L hw two (a x) (a y) fun i i0 iL => b (mid i i0 iL)⟩

/-- A parity condition on induced paths means the same for sequences of vertices and for embeddings
of path graphs. -/
private theorem even_iff_embedding {H : SimpleGraph V} {A B : Set V} :
    (∀ (w : ℕ → V) (L : ℕ), InducedSeq H w L → 2 ≤ L → w 0 ∈ B → w L ∈ B →
      (∀ i, 0 < i → i < L → w i ∈ A) → Even L) ↔
    ∀ (k : ℕ) (f : pathGraph (k + 1) ↪g H), 2 ≤ k → f 0 ∈ B → f (Fin.last k) ∈ B →
      (∀ i : Fin (k + 1), 0 < i.val → i.val < k → f i ∈ A) → Even k := by
  refine ⟨fun h k f two first last mid => ?_, fun h w L hw two first last mid => ?_⟩
  · obtain ⟨w, hw, e⟩ := exists_inducedSeq f
    exact h w k hw two (by rw [show w 0 = f 0 from e 0]; exact first)
      (by rw [show w k = f (Fin.last k) from e (Fin.last k)]; exact last)
      fun i i0 ik => by rw [show w i = f ⟨i, by omega⟩ from e ⟨i, by omega⟩]; exact mid _ i0 ik
  · obtain ⟨f, e⟩ := hw.embedding
    exact h L f two (by rw [e]; exact first) (by rw [e]; exact last)
      fun i i0 iL => by rw [e]; exact mid _ i0 iL

/-- **Balance with path graphs.** The pair `(A, B)` is balanced exactly when two conditions hold for
induced paths with at least two edges, given as embeddings of path graphs. In `G`, such a path has
even length if its ends lie in `B` and its other vertices in `A`. In the complement, such a path has
even length if its ends lie in `A` and its other vertices in `B`. -/
theorem balancedPair_iff {A B : Set V} : BalancedPair G A B ↔
    (∀ (k : ℕ) (f : pathGraph (k + 1) ↪g G), 2 ≤ k → f 0 ∈ B → f (Fin.last k) ∈ B →
      (∀ i : Fin (k + 1), 0 < i.val → i.val < k → f i ∈ A) → Even k) ∧
    ∀ (k : ℕ) (f : pathGraph (k + 1) ↪g Gᶜ), 2 ≤ k → f 0 ∈ A → f (Fin.last k) ∈ A →
      (∀ i : Fin (k + 1), 0 < i.val → i.val < k → f i ∈ B) → Even k :=
  ⟨fun h => ⟨even_iff_embedding.mp h.paths, even_iff_embedding.mp h.antipaths⟩,
    fun h => ⟨even_iff_embedding.mpr h.1, even_iff_embedding.mpr h.2⟩⟩

private theorem even_of_apex (hG : IsBerge G) {A B : Set V} {v : V}
    (far : ∀ a ∈ A, a ≠ v ∧ ¬G.Adj a v) (near : ∀ b ∈ B, G.Adj b v) {w : ℕ → V} {L : ℕ}
    (hw : InducedSeq G w L) (two : 2 ≤ L) (first : w 0 ∈ B) (last : w L ∈ B)
    (mid : ∀ i, 0 < i → i < L → w i ∈ A) : Even L := by
  have cases (i : ℕ) (hi : i ≤ L) : (i = 0 ∨ i = L) ∧ w i ∈ B ∨ (0 < i ∧ i < L) ∧ w i ∈ A := by
    by_cases i0 : i = 0
    · exact Or.inl ⟨Or.inl i0, by rw [i0]; exact first⟩
    by_cases iL : i = L
    · exact Or.inl ⟨Or.inr iL, by rw [iL]; exact last⟩
    · exact Or.inr ⟨by omega, mid i (by omega) (by omega)⟩
  refine hG.even_of_close hw two (z := v) (fun i hi => ?_) fun i hi => ?_
  · rcases cases i hi with ⟨-, h⟩ | ⟨-, h⟩
    · exact (near _ h).ne
    · exact (far _ h).1
  · rcases cases i hi with ⟨e, h⟩ | ⟨e, h⟩
    · exact iff_of_true (near _ h) e
    · exact iff_of_false (far _ h).2 (by omega)

/-- **A common neighbour balances.** In a Berge graph, a vertex that is adjacent to all of `B` and
to nothing in `A`, and lies outside `A`, makes `(A, B)` a balanced pair.

Source: [M. Chudnovsky, N. Robertson, P. Seymour and R. Thomas, *The strong perfect graph theorem*
(2.6, p. 7)][chudnovsky2006strong]. -/
theorem _root_.SimpleGraph.IsBerge.balancedPair (hG : IsBerge G) {A B : Set V} {v : V}
    (far : ∀ a ∈ A, a ≠ v ∧ ¬G.Adj a v) (near : ∀ b ∈ B, G.Adj b v) : BalancedPair G A B :=
  ⟨fun _ _ hw two x y mid => even_of_apex hG far near hw two x y mid,
    fun _ _ hw two x y mid => even_of_apex hG.compl
      (fun b hb => ⟨(near b hb).ne, fun e => e.2 (near b hb)⟩) far hw two x y mid⟩

/-- **Transferring balance across a cut.** In a Berge graph let `K` and `Q` be disjoint and form a
balanced pair. Suppose `K` is finite and connected and `K` contains a neighbour of each member of
`Q`. Then `(W, Q)` is balanced whenever `W` is disjoint from and anticomplete to `K`.

Source: [M. Chudnovsky, N. Robertson, P. Seymour and R. Thomas, *The strong perfect graph theorem*
(2.7, first half, p. 7)][chudnovsky2006strong]. -/
theorem BalancedPair.transfer (hG : IsBerge G) {K W Q : Set V} (h : BalancedPair G K Q)
    (fin : K.Finite) (conn : (G.induce K).Preconnected) (sees : ∀ x ∈ Q, ∃ a ∈ K, G.Adj x a)
    (dis : ∀ a ∈ K, a ∉ Q) (far : ∀ a ∈ K, ∀ y ∈ W, a ≠ y ∧ ¬G.Adj a y) : BalancedPair G W Q := by
  constructor
  · intro w L hw two first last mid
    have t := hw 0 L (by omega) le_rfl
    obtain ⟨q, m, hq, m2, q0, qm, inK⟩ := exists_inducedSeq_through conn t.1
      (fun e => by have := t.2.mp e; omega) (sees _ first) (sees _ last)
    obtain ⟨a, ha⟩ := hG.even_add hw hq two m2 q0 qm fun i j i0 iL j0 jm => by
      have := far (q j) (inK j j0 jm) (w i) (mid i i0 iL)
      exact ⟨this.1.symm, fun e => this.2 e.symm⟩
    obtain ⟨b, hb⟩ := h.paths q m hq m2 (by rw [q0]; exact first) (by rw [qm]; exact last) inK
    exact ⟨a - b, by omega⟩
  · intro w L hw two first last mid
    by_contra odd
    rw [Nat.not_even_iff_odd] at odd
    have co (y : V) (hy : y ∈ W) : CompleteTo Gᶜ K y := fun a ha => far a ha y hy
    have off (i : ℕ) (hi : i ≤ L) : w i ∉ K := by
      intro h'
      by_cases i0 : i = 0
      · rw [i0] at h'
        exact (far _ h' _ first).1 rfl
      by_cases iL : i = L
      · rw [iL] at h'
        exact (far _ h' _ last).1 rfl
      · exact dis _ h' (mid i (by omega) (by omega))
    rcases hG.compl.odd_seq_attachment fin (by rw [compl_compl]; exact conn) hw odd off
      (co _ first) (co _ last) with ⟨i, iL, e1, e2⟩ | ⟨rfl, q, m, hq, om, q0, qm, inK⟩ |
      ⟨five, a, ha, b, hb, ab, sa, sb⟩
    · obtain ⟨t, t0, tL, full⟩ : ∃ t, 0 < t ∧ t < L ∧ CompleteTo Gᶜ K (w t) := by
        by_cases i0 : i = 0
        · exact ⟨i + 1, by omega, by omega, e2⟩
        · exact ⟨i, by omega, iL, e1⟩
      obtain ⟨a, ha, e⟩ := sees _ (mid t t0 tL)
      exact (full a ha).2 e.symm
    · rw [compl_compl] at hq
      have m1 : m ≠ 1 := by
        rintro rfl
        have := hq.adj_succ Nat.one_pos
        rw [q0, qm] at this
        exact (hw.adj_succ (i := 1) (by omega)).2 this
      have m2 : 2 ≤ m := by
        obtain ⟨t, ht⟩ := om
        omega
      exact Nat.not_even_iff_odd.mpr om (h.paths q m hq m2
        (by rw [q0]; exact mid 1 (by omega) (by omega))
        (by rw [qm]; exact mid 2 (by omega) (by omega)) inK)
    · -- the leap takes the place of the ends
      have out {x : V} (hx : x ∈ K) (i : ℕ) (i0 : 0 < i) (iL : i < L) : x ≠ w i := fun e =>
        dis x hx (by rw [e]; exact mid i i0 iL)
      obtain ⟨s, leap, s0, sL, sm⟩ := hw.replace_ends two ab
        (fun i i0 iL => ⟨out ha i i0 iL, (sa i iL.le).trans (by omega)⟩)
        fun i i0 iL => ⟨out hb i i0 iL, (sb i iL.le).trans (by omega)⟩
      exact Nat.not_even_iff_odd.mpr odd (h.antipaths s L leap two (by rw [s0]; exact ha)
        (by rw [sL]; exact hb) fun i i0 iL => by rw [sm i i0 iL]; exact mid i i0 iL)

/-- **Transferring balance in the complement.** In a Berge graph let `A` and `Q` be disjoint and
form a balanced pair. Suppose `Q` is finite and connected in the complement, and it contains a
nonneighbour of each vertex of `A`. Then `(A, C)` is balanced for any set `C` complete to `Q`.

Source: [M. Chudnovsky, N. Robertson, P. Seymour and R. Thomas, *The strong perfect graph theorem*
(2.7, second half, p. 7)][chudnovsky2006strong]. -/
theorem BalancedPair.transfer_compl (hG : IsBerge G) {A Q C : Set V} (h : BalancedPair G A Q)
    (fin : Q.Finite) (conn : ((Gᶜ).induce Q).Preconnected) (miss : ∀ a ∈ A, ¬CompleteTo G Q a)
    (dis : ∀ x ∈ Q, x ∉ A) (join : ∀ x ∈ Q, ∀ y ∈ C, G.Adj x y) : BalancedPair G A C := by
  refine (h.compl.transfer hG.compl fin conn (fun a ha => ?_) dis fun x hx y hy =>
    ⟨(join x hx y hy).ne, fun e => e.2 (join x hx y hy)⟩).of_compl
  have := miss a ha
  unfold CompleteTo at this
  push Not at this
  obtain ⟨x, hx, e⟩ := this
  exact ⟨x, hx, fun h' => dis x hx (by rw [← h']; exact ha), fun e' => e e'.symm⟩

/- If two sets without an edge between them cover the inner vertices of an induced path, then one
of the two sets contains all of them. -/
theorem InducedSeq.interior_subset_or_subset {S T : Set V} {w : ℕ → V} {L : ℕ}
    (hw : InducedSeq G w L) (no : ∀ x ∈ S, ∀ y ∈ T, ¬G.Adj x y)
    (cover : ∀ i, 0 < i → i < L → w i ∈ S ∨ w i ∈ T) :
    (∀ i, 0 < i → i < L → w i ∈ S) ∨ ∀ i, 0 < i → i < L → w i ∈ T := by
  have same (S T : Set V) (no : ∀ x ∈ S, ∀ y ∈ T, ¬G.Adj x y)
      (cover : ∀ i, 0 < i → i < L → w i ∈ S ∨ w i ∈ T) (one : w 1 ∈ S) :
      ∀ i, 0 < i → i < L → w i ∈ S := by
    intro i i0 iL
    induction i with
    | zero => omega
    | succ i ih =>
      by_cases i0' : i = 0
      · rw [i0']
        exact one
      · refine (cover (i + 1) i0 iL).resolve_right fun t => ?_
        exact no _ (ih (by omega) (by omega)) _ t (hw.adj_succ (by omega))
  by_cases two : 2 ≤ L
  · rcases cover 1 Nat.one_pos (by omega) with s | s
    · exact Or.inl (same S T no cover s)
    · exact Or.inr (same T S (fun x hx y hy e => no y hy x hx e.symm)
        (fun i i0 iL => (cover i i0 iL).symm) s)
  · exact Or.inl fun i i0 iL => by omega

/- If two disjoint anticomplete sets each form a balanced pair with `B`, so does their union. -/
theorem BalancedPair.union {A C B : Set V} (hA : BalancedPair G A B) (hC : BalancedPair G C B)
    (apart : ∀ x ∈ A, ∀ y ∈ C, x ≠ y ∧ ¬G.Adj x y) : BalancedPair G (A ∪ C) B := by
  constructor
  · intro w L hw two first last mid
    rcases hw.interior_subset_or_subset (fun x hx y hy => (apart x hx y hy).2) mid with s | s
    · exact hA.paths w L hw two first last s
    · exact hC.paths w L hw two first last s
  · intro w L hw two first last mid
    have t : G.Adj (w 0) (w L) := by
      by_contra no
      have := (hw 0 L (by omega) le_rfl).2.mp ⟨(hw 0 L (by omega) le_rfl).1, no⟩
      omega
    rcases first with a | c <;> rcases last with a' | c'
    · exact hA.antipaths w L hw two a a' mid
    · exact ((apart _ a _ c').2 t).elim
    · exact ((apart _ a' _ c).2 t.symm).elim
    · exact hC.antipaths w L hw two c c' mid

end SimpleGraph.Berge
