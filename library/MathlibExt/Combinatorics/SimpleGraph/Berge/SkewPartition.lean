/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.Berge.BalancedPair

/-! # Skew partitions of Berge graphs

Let the vertices of a graph be split into four nonempty sets `A₁`, `A₂`, `C₁` and `C₂` such that no
edge joins `A₁` to `A₂` and all edges between `C₁` and `C₂` are present (`SkewPartition`). We call
`C₁ ∪ C₂` the separator. The skew partition is balanced if `(A₁ ∪ A₂, C₁ ∪ C₂)` is a balanced pair:
induced paths through the rest between two vertices of the separator, and induced antipaths through
the separator between two other vertices, have even length as soon as they have an inner vertex.
`HasBalancedSkewPartition` says that a graph has a balanced skew partition.

Take a skew partition of a finite Berge graph. In each of the cases below the graph also has a
balanced skew partition, which need not be the given one. The numbers are those of the reference.

* One of the four sets is a single vertex: 4.1 (`HasBalancedSkewPartition.of_star`,
  `HasBalancedSkewPartition.of_single`).
* A vertex of the separator has no neighbour in `A₁`, or a vertex outside the separator is adjacent
  to all of `C₁`: 4.2 (`HasBalancedSkewPartition.of_loose`,
  `HasBalancedSkewPartition.of_loose_compl`).
* The pair `(A₁, C₁)` is balanced: the last case of 4.5
  (`HasBalancedSkewPartition.of_balancedPair`).

## References

* [M. Chudnovsky, N. Robertson, P. Seymour and R. Thomas, *The strong perfect graph theorem*
  (Section 4)][chudnovsky2006strong]
-/

@[expose] public section

namespace SimpleGraph.Berge

open SimpleGraph.Berge.Internal

variable {V : Type*} {G : SimpleGraph V}

/-- **Skew partition, in four parts.** The vertices of `G` are split into nonempty sets `A₁` and
`A₂` without an edge between them and nonempty sets `C₁` and `C₂` with all edges between them. We
call `C₁ ∪ C₂` the separator. The sets `C₁` and `C₂` are disjoint, because no vertex is adjacent to
itself. The same notion with two sets instead of four is `IsSkewPartition`. -/
structure SkewPartition (G : SimpleGraph V) (A₁ A₂ C₁ C₂ : Set V) : Prop where
  /-- The first part outside the separator is nonempty. -/
  left : A₁.Nonempty
  /-- The second part outside the separator is nonempty. -/
  right : A₂.Nonempty
  /-- The first half of the separator is nonempty. -/
  first : C₁.Nonempty
  /-- The second half of the separator is nonempty. -/
  second : C₂.Nonempty
  /-- Every vertex lies in one of the four parts. -/
  cover : ∀ x, x ∈ A₁ ∨ x ∈ A₂ ∨ x ∈ C₁ ∨ x ∈ C₂
  /-- The parts outside the separator are disjoint. -/
  apart : Disjoint A₁ A₂
  /-- The first part avoids the separator. -/
  off₁ : Disjoint A₁ (C₁ ∪ C₂)
  /-- The second part avoids the separator. -/
  off₂ : Disjoint A₂ (C₁ ∪ C₂)
  /-- There is no edge between the parts outside the separator. -/
  miss : ∀ x ∈ A₁, ∀ y ∈ A₂, ¬G.Adj x y
  /-- The halves of the separator are complete to each other. -/
  join : ∀ x ∈ C₁, ∀ y ∈ C₂, G.Adj x y

/-- **Balanced skew partition, in four parts.** The graph has a skew partition into sets `A₁`, `A₂`,
`C₁` and `C₂` such that `(A₁ ∪ A₂, C₁ ∪ C₂)` is a balanced pair. The same notion with two sets
instead of four is `IsBalancedSkewPartition`. -/
def HasBalancedSkewPartition (G : SimpleGraph V) : Prop :=
  ∃ A₁ A₂ C₁ C₂ : Set V, SkewPartition G A₁ A₂ C₁ C₂ ∧ BalancedPair G (A₁ ∪ A₂) (C₁ ∪ C₂)

/- A skew partition of a graph is one of the complement, with the separator and the rest
exchanged. -/
theorem SkewPartition.compl {A₁ A₂ C₁ C₂ : Set V} (h : SkewPartition G A₁ A₂ C₁ C₂) :
    SkewPartition Gᶜ C₁ C₂ A₁ A₂ where
  left := h.first
  right := h.second
  first := h.left
  second := h.right
  cover x := by
    have := h.cover x
    tauto
  apart := Set.disjoint_left.mpr fun x hx hy => (h.join x hx x hy).ne rfl
  off₁ := Set.disjoint_left.mpr fun x hx hy => hy.elim
    (fun a => Set.disjoint_left.mp h.off₁ a (Or.inl hx))
    fun a => Set.disjoint_left.mp h.off₂ a (Or.inl hx)
  off₂ := Set.disjoint_left.mpr fun x hx hy => hy.elim
    (fun a => Set.disjoint_left.mp h.off₁ a (Or.inr hx))
    fun a => Set.disjoint_left.mp h.off₂ a (Or.inr hx)
  miss x hx y hy e := e.2 (h.join x hx y hy)
  join x hx y hy :=
    ⟨fun e => Set.disjoint_left.mp h.apart hx (by rw [e]; exact hy), h.miss x hx y hy⟩

/- A balanced skew partition of the complement gives one of the graph, with the separator and the
rest exchanged. -/
theorem HasBalancedSkewPartition.of_compl (h : HasBalancedSkewPartition Gᶜ) :
    HasBalancedSkewPartition G := by
  obtain ⟨A₁, A₂, C₁, C₂, p, b⟩ := h
  have := p.compl
  rw [compl_compl] at this
  exact ⟨C₁, C₂, A₁, A₂, this, b.of_compl⟩

/- The first part of a skew partition can be taken connected: it shrinks to a connected piece, and
the rest of it joins the second part. -/
theorem SkewPartition.exists_connected {A₁ A₂ C₁ C₂ : Set V} (h : SkewPartition G A₁ A₂ C₁ C₂) :
    ∃ K ⊆ A₁, (G.induce K).Preconnected ∧ SkewPartition G K ((A₁ \ K) ∪ A₂) C₁ C₂ := by
  obtain ⟨a, ha⟩ := h.left
  obtain ⟨K, KA, aK, conn, out⟩ := exists_connected_part G ha
  refine ⟨K, KA, conn, ⟨a, aK⟩, h.right.mono Set.subset_union_right, h.first, h.second,
    fun x => ?_, ?_, h.off₁.mono_left KA, ?_, ?_, h.join⟩
  · rcases h.cover x with hx | hx | hx | hx
    · by_cases k : x ∈ K
      · exact Or.inl k
      · exact Or.inr (Or.inl (Or.inl ⟨hx, k⟩))
    · exact Or.inr (Or.inl (Or.inr hx))
    · exact Or.inr (Or.inr (Or.inl hx))
    · exact Or.inr (Or.inr (Or.inr hx))
  · exact Set.disjoint_left.mpr fun x k hx => hx.elim (fun n => n.2 k)
      fun b => Set.disjoint_left.mp h.apart (KA k) b
  · exact Set.disjoint_left.mpr fun x hx c => hx.elim
      (fun n => Set.disjoint_left.mp h.off₁ n.1 c) fun b => Set.disjoint_left.mp h.off₂ b c
  · rintro x k y (n | b)
    · exact out x k y n.1 n.2
    · exact h.miss x (KA k) y b

/-- **An isolated side.** In a Berge graph, let two nonempty sets joined by all possible edges
have union `C`. Suppose `C` contains every neighbour of `u` but omits `u` and another vertex. If
each vertex of `C` not adjacent to `u` is adjacent to all other members of `C`, then the graph has a
balanced skew partition. -/
private theorem HasBalancedSkewPartition.of_nbhd (hG : IsBerge G) {u w : V} {C₁ C₂ : Set V}
    (h₁ : C₁.Nonempty)
    (h₂ : C₂.Nonempty) (join : ∀ x ∈ C₁, ∀ y ∈ C₂, G.Adj x y) (hu : u ∉ C₁ ∪ C₂)
    (hN : ∀ x, G.Adj x u → x ∈ C₁ ∪ C₂) (hw : w ∉ C₁ ∪ C₂) (hwu : w ≠ u)
    (hX : ∀ x ∈ C₁ ∪ C₂, ¬G.Adj x u → ∀ y ∈ C₁ ∪ C₂, y ≠ x → G.Adj y x) : HasBalancedSkewPartition
        G := by
  set C := C₁ ∪ C₂
  have out (x : V) : x ∈ ({u} : Set V) ∪ (insert u C)ᶜ ↔ x ∉ C := by
    by_cases e : x = u
    · subst e
      simp [hu]
    · simp [e]
  refine ⟨{u}, (insert u C)ᶜ, C₁, C₂, ⟨⟨u, rfl⟩, ⟨w, by simp [hwu, hw]⟩, h₁, h₂, fun x => ?_,
    Set.disjoint_left.mpr fun x hx h => h (Or.inl hx),
    Set.disjoint_left.mpr fun x hx h => hu (hx ▸ h),
    Set.disjoint_left.mpr fun x hx h => hx (Or.inr h), ?_, join⟩, ⟨?_, ?_⟩⟩
  · by_cases h : x ∈ C
    · exact Or.inr (Or.inr h)
    · exact ((out x).mpr h).elim Or.inl fun h => Or.inr (Or.inl h)
  · rintro x rfl y hy h
    exact hy (Or.inr (hN y h.symm))
  · -- the ends of an odd path would be the only neighbours of `u` on it
    intro p L hp two first last mid
    by_contra odd
    obtain ⟨m, hm⟩ := Nat.not_even_iff_odd.mp odd
    have t := hp 0 L (by omega) le_rfl
    have nadj : ¬G.Adj (p 0) (p L) := fun e => by have := t.2.mp e; omega
    have inner (i : ℕ) (i0 : 0 < i) (iL : i < L) : ¬G.Adj (p i) u := fun e =>
      (out _).mp (mid i i0 iL) (hN _ e)
    have a₀ : G.Adj (p 0) u := by
      by_contra h
      exact nadj (hX _ first h _ last t.1.symm).symm
    have a₁ : G.Adj (p L) u := by
      by_contra h
      exact nadj (hX _ last h _ first t.1)
    refine odd (hG.even_of_close hp two (z := u) (fun i iL e => ?_) fun i iL => ?_)
    · by_cases h : i = 0 ∨ i = L
      · rcases h with rfl | rfl
        exacts [a₀.ne e, a₁.ne e]
      by_cases i1 : i = 1
      · refine inner (i + 1) (by omega) (by omega) ?_
        rw [← e]
        exact (hp.adj_succ (by omega)).symm
      · refine inner (i - 1) (by omega) (by omega) ?_
        have := hp.adj_succ (i := i - 1) (by omega)
        rwa [show i - 1 + 1 = i by omega, e] at this
    · by_cases h : i = 0 ∨ i = L
      · refine iff_of_true ?_ h
        rcases h with rfl | rfl
        exacts [a₀, a₁]
      · exact iff_of_false (inner i (by omega) (by omega)) h
  · -- the ends of an odd antipath would be the only vertices on it that `u` misses
    intro q L hq two first last mid
    by_contra odd
    obtain ⟨m, hm⟩ := Nat.not_even_iff_odd.mp odd
    have inner (i : ℕ) (i0 : 0 < i) (iL : i < L) : G.Adj (q i) u := by
      by_contra e
      obtain ⟨j, j0, jL, a⟩ : ∃ j, 0 < j ∧ j < L ∧ Gᶜ.Adj (q j) (q i) := by
        by_cases i1 : i = 1
        · exact ⟨i + 1, by omega, by omega, (hq.adj_succ (by omega)).symm⟩
        · have := hq.adj_succ (i := i - 1) (by omega)
          rw [show i - 1 + 1 = i by omega] at this
          exact ⟨i - 1, by omega, by omega, this⟩
      exact a.2 (hX _ (mid i i0 iL) e _ (mid j j0 jL) a.1)
    have far (i j : ℕ) (hi : q i ∈ ({u} : Set V) ∪ (insert u C)ᶜ) (j0 : 0 < j) (jL : j < L)
        (a : Gᶜ.Adj (q i) (q j)) : Gᶜ.Adj (q i) u :=
      ⟨fun e => a.2 (by rw [e]; exact (inner j j0 jL).symm), fun e => (out _).mp hi (hN _ e)⟩
    have a₀ : Gᶜ.Adj (q 0) u := far 0 1 first Nat.one_pos (by omega) (hq.adj_succ (by omega))
    have a₁ : Gᶜ.Adj (q L) u := by
      have := hq.adj_succ (i := L - 1) (by omega)
      rw [show L - 1 + 1 = L by omega] at this
      exact far L (L - 1) last (by omega) (by omega) this.symm
    refine odd (hG.compl.even_of_close hq two (z := u) (fun i iL => ?_) fun i iL => ?_)
    · by_cases h : i = 0 ∨ i = L
      · rcases h with rfl | rfl
        exacts [a₀.ne, a₁.ne]
      · exact (inner i (by omega) (by omega)).ne
    · by_cases h : i = 0 ∨ i = L
      · refine iff_of_true ?_ h
        rcases h with rfl | rfl
        exacts [a₀, a₁]
      · exact iff_of_false (fun e => e.2 (inner i (by omega) (by omega))) h

/-- Let `u` and `y` be distinct vertices of a Berge graph, both adjacent to all vertices of a
nonempty set `Q`. Suppose that every neighbour of `u` outside `Q` is adjacent to all of `Q`, too,
and that `u` has a nonneighbour outside `Q` other than `y`. Then the graph has a balanced skew
partition. -/
private theorem skew_of_point (hG : IsBerge G) {Q : Set V} {u y z : V} (ne : Q.Nonempty)
    (uQ : ∀ x ∈ Q, G.Adj x u) (near : ∀ t, G.Adj t u → t ∉ Q → ∀ x ∈ Q, G.Adj x t)
    (yQ : ∀ x ∈ Q, G.Adj x y) (yu : y ≠ u) (zQ : z ∉ Q) (zu : z ≠ u) (zy : z ≠ y)
    (nz : ¬G.Adj z u) : HasBalancedSkewPartition G := by
  have out : u ∉ Q := fun h => (uQ u h).ne rfl
  by_cases more : ∃ t, G.Adj t u ∧ t ∉ Q
  · refine HasBalancedSkewPartition.of_nbhd hG (u := u) (w := z) (C₁ := Q)
      (C₂ := {t | G.Adj t u ∧ t ∉ Q}) ne more
      (fun x hx t ht => near t ht.1 ht.2 x hx) ?_ (fun x hx => ?_) ?_ zu fun x hx no => ?_
    · rintro (h | h)
      · exact out h
      · exact h.1.ne rfl
    · by_cases h : x ∈ Q
      · exact Or.inl h
      · exact Or.inr ⟨hx, h⟩
    · rintro (h | h)
      · exact zQ h
      · exact nz h.1
    · rcases hx with h | h
      · exact (no (uQ x h)).elim
      · exact (no h.1).elim
  · push Not at more
    refine HasBalancedSkewPartition.of_nbhd hG (u := u) (w := z) (C₁ := Q) (C₂ := {y}) ne ⟨y, rfl⟩
      (fun x hx t ht => ?_) ?_ (fun x hx => Or.inl (more x hx)) ?_ zu fun x hx no t ht tx => ?_
    · have ht : t = y := ht
      rw [ht]
      exact yQ x hx
    · rintro (h | h)
      · exact out h
      · exact yu (Eq.symm h)
    · rintro (h | h)
      · exact zQ h
      · exact zy h
    · rcases hx with h | h
      · exact (no (uQ x h)).elim
      have h : x = y := h
      rcases ht with h' | h'
      · rw [h]
        exact yQ t h'
      · have h' : t = y := h'
        exact (tx (h'.trans h.symm)).elim

/-- In a finite Berge graph let `K`, `W` and `Q` be pairwise disjoint, with `K` connected and
without an edge to `W`. Suppose that `Q` is nonempty and connected in the complement, that its
members have a common neighbour, and that they are adjacent to all vertices outside the three sets.
Let every member of `Q` have a neighbour in `K`, and let `(K, Q)` be a balanced pair. If the
vertices of `K ∪ W` with a nonneighbour in `Q` split into two nonempty sets without an edge between
them, then the graph has a balanced skew partition. -/
private theorem skew_of_split [Finite V] (hG : IsBerge G) {K W Q M₁ M₂ : Set V} {r : V}
    (conn : (G.induce K).Preconnected) (far : ∀ a ∈ K, ∀ y ∈ W, a ≠ y ∧ ¬G.Adj a y)
    (Qne : Q.Nonempty) (anti : ((Gᶜ).induce Q).Preconnected) (off : ∀ x ∈ Q, x ∉ K ∧ x ∉ W)
    (sees : ∀ x ∈ Q, ∃ a ∈ K, G.Adj x a)
    (full : ∀ x ∈ Q, ∀ y, y ∉ K → y ∉ W → y ∉ Q → G.Adj x y) (bK : BalancedPair G K Q)
    (rQ : ∀ x ∈ Q, G.Adj x r) (n₁ : M₁.Nonempty) (n₂ : M₂.Nonempty)
    (un : ∀ x, (x ∈ M₁ ∨ x ∈ M₂) ↔ (x ∈ K ∨ x ∈ W) ∧ ∃ q ∈ Q, ¬G.Adj q x)
    (dis : Disjoint M₁ M₂) (miss : ∀ x ∈ M₁, ∀ y ∈ M₂, ¬G.Adj x y) : HasBalancedSkewPartition G :=
        by
  have bW : BalancedPair G W Q :=
    bK.transfer hG K.toFinite conn sees (fun a ha h => (off a h).1 ha) far
  -- the vertices of `K` and `W` with a nonneighbour in `Q`, and the remaining ones outside `Q`
  let M : Set V := M₁ ∪ M₂
  let R : Set V := {x | x ∉ M ∧ x ∉ Q}
  have MQ : ∀ x ∈ M, x ∉ Q := fun x hx h => ((un x).mp hx).1.elim (off x h).1 (off x h).2
  have QR : ∀ q ∈ Q, ∀ x ∈ R, G.Adj q x := by
    intro q hq x hx
    by_contra no
    by_cases h : x ∈ K ∨ x ∈ W
    · exact hx.1 ((un x).mpr ⟨h, q, hq, no⟩)
    · push Not at h
      exact no (full q hq x h.1 h.2 hx.2)
  have bM : BalancedPair G M Q := (bK.union bW far).mono (fun x hx => ((un x).mp hx).1) subset_rfl
  have bR : BalancedPair G M R := bM.transfer_compl hG Q.toFinite anti
    (fun x hx all => by
      obtain ⟨_, q, hq, no⟩ := (un x).mp hx
      exact no (all q hq))
    (fun q hq h => MQ q h hq) QR
  have all : BalancedPair G M (Q ∪ R) := .of_compl (bM.compl.union bR.compl fun q hq x hx =>
    ⟨(QR q hq x hx).ne, fun e => e.2 (QR q hq x hx)⟩)
  have rR : r ∈ R := ⟨fun h => by
    obtain ⟨_, q, hq, no⟩ := (un r).mp h
    exact no (rQ q hq), fun h => (rQ r h).ne rfl⟩
  have out : ∀ x ∈ M, x ∉ Q ∪ R := fun x hx h => h.elim (MQ x hx) fun h => h.1 hx
  refine ⟨M₁, M₂, Q, R, ⟨n₁, n₂, Qne, ⟨r, rR⟩, fun x => ?_, dis,
    Set.disjoint_left.mpr fun x hx => out x (Or.inl hx),
    Set.disjoint_left.mpr fun x hx => out x (Or.inr hx), miss, QR⟩, all⟩
  by_cases hx : x ∈ M
  · exact hx.elim Or.inl fun h => Or.inr (Or.inl h)
  · by_cases h : x ∈ Q
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr ⟨hx, h⟩))

/-- In a finite Berge graph let `K`, `W` and `Q` be pairwise disjoint. Let `K` be nonempty,
connected and without an edge to `W`, and let `Q` be nonempty and connected in the complement.
Suppose that all members of `Q` have neighbours in `K` and are adjacent to all vertices outside the
three sets. If `W` contains a vertex adjacent to all of `Q` and a second vertex, then the graph has
a balanced skew partition. -/
private theorem skew_core [Finite V] (hG : IsBerge G) {K W Q : Set V} {v v' : V}
    (Kne : K.Nonempty) (conn : (G.induce K).Preconnected)
    (far : ∀ a ∈ K, ∀ y ∈ W, a ≠ y ∧ ¬G.Adj a y) (Qne : Q.Nonempty)
    (anti : ((Gᶜ).induce Q).Preconnected) (off : ∀ x ∈ Q, x ∉ K ∧ x ∉ W)
    (sees : ∀ x ∈ Q, ∃ a ∈ K, G.Adj x a)
    (full : ∀ x ∈ Q, ∀ y, y ∉ K → y ∉ W → y ∉ Q → G.Adj x y) (vW : v ∈ W)
    (vQ : ∀ x ∈ Q, G.Adj x v) (vW' : v' ∈ W) (vv : v' ≠ v) : HasBalancedSkewPartition G := by
  have bK : BalancedPair G K Q := hG.balancedPair (fun a ha => far a ha v vW) vQ
  let M : Set V := {x | (x ∈ K ∨ x ∈ W) ∧ ∃ q ∈ Q, ¬G.Adj q x}
  by_cases split : ∃ M₁ M₂ : Set V, M₁.Nonempty ∧ M₂.Nonempty ∧ M₁ ∪ M₂ = M ∧ Disjoint M₁ M₂ ∧
      ∀ x ∈ M₁, ∀ y ∈ M₂, ¬G.Adj x y
  · obtain ⟨M₁, M₂, n₁, n₂, un, dis, miss⟩ := split
    exact skew_of_split hG conn far Qne anti off sees full bK vQ n₁ n₂ (Set.ext_iff.mp un) dis miss
  have side : (∀ x ∈ M, x ∈ K) ∨ ∀ x ∈ M, x ∈ W := by
    by_contra! h
    obtain ⟨⟨x, hx, xK⟩, y, hy, yW⟩ := h
    refine split ⟨{x | x ∈ M ∧ x ∈ K}, {x | x ∈ M ∧ x ∈ W}, ⟨y, hy, hy.1.resolve_right yW⟩,
      ⟨x, hx, hx.1.resolve_left xK⟩, ?_, ?_, fun a ha b hb => (far a ha.2 b hb.2).2⟩
    · ext a
      exact ⟨fun h => h.elim And.left And.left, fun h => h.1.imp (fun k => ⟨h, k⟩) fun k => ⟨h, k⟩⟩
    · exact Set.disjoint_left.mpr fun a ha hb => (far a ha.2 a hb.2).1 rfl
  obtain ⟨c, hc⟩ := Kne
  rcases side with s | s
  · have WQ : ∀ y ∈ W, ∀ x ∈ Q, G.Adj x y := by
      intro y hy x hx
      by_contra no
      exact (far y (s y ⟨Or.inr hy, x, hx, no⟩) y hy).1 rfl
    refine skew_of_point hG (u := v) (y := v') (z := c) Qne vQ (fun t e tQ x hx => ?_) (WQ v' vW')
      vv (fun h => (off c h).1 hc) (far c hc v vW).1 (far c hc v' vW').1 (far c hc v vW).2
    by_cases tW : t ∈ W
    · exact WQ t tW x hx
    · exact full x hx t (fun h => (far t h v vW).2 e) tW tQ
  · have KQ : ∀ y ∈ K, ∀ x ∈ Q, G.Adj x y := by
      intro y hy x hx
      by_contra no
      exact (far y hy y (s y ⟨Or.inl hy, x, hx, no⟩)).1 rfl
    refine skew_of_point hG (u := c) (y := v) (z := v') Qne (KQ c hc) (fun t e tQ x hx => ?_) vQ
      (far c hc v vW).1.symm (fun h => (off v' h).2 vW') (far c hc v' vW').1.symm vv
      fun e => (far c hc v' vW').2 e.symm
    by_cases tK : t ∈ K
    · exact KQ t tK x hx
    · exact full x hx t tK (fun h => (far c hc t h).2 e.symm) tQ

/-- **Loose skew partitions, first case.** Suppose that a finite Berge graph has a skew partition in
which some vertex of the separator `C₁ ∪ C₂` has no neighbour in `A₁`. Then it has a balanced skew
partition. The balanced one need not be the given one. In the source `A₁` is a component of the
graph outside the separator; here it can be any union of components with a nonempty rest.

Source: [M. Chudnovsky, N. Robertson, P. Seymour and R. Thomas, *The strong perfect graph theorem*
(4.2, p. 12)][chudnovsky2006strong]. -/
theorem HasBalancedSkewPartition.of_loose [Finite V] (hG : IsBerge G) {A₁ A₂ C₁ C₂ : Set V}
    (h : SkewPartition G A₁ A₂ C₁ C₂) {b : V} (hb : b ∈ C₁ ∪ C₂)
    (loose : ∀ x ∈ A₁, ¬G.Adj x b) : HasBalancedSkewPartition G := by
  obtain ⟨a, ha⟩ := h.left
  obtain ⟨K, KA, aK, conn, out⟩ := exists_connected_part G ha
  -- the vertices attached to the component `K`, and those with no neighbour in it
  let N : Set V := {x | x ∉ K ∧ ∃ a ∈ K, G.Adj x a}
  let W : Set V := {x | x ∉ K ∧ x ∉ N}
  have NC : ∀ x ∈ N, x ∈ C₁ ∪ C₂ := by
    rintro x ⟨xK, c, cK, e⟩
    rcases h.cover x with hx | hx | hx | hx
    · exact (out c cK x hx xK e.symm).elim
    · exact (h.miss c (KA cK) x hx e.symm).elim
    · exact Or.inl hx
    · exact Or.inr hx
  have CK : ∀ x ∈ C₁ ∪ C₂, x ∉ K := fun x hx k => Set.disjoint_left.mp h.off₁ (KA k) hx
  have far : ∀ a ∈ K, ∀ y ∈ W, a ≠ y ∧ ¬G.Adj a y := fun a ha y hy =>
    ⟨fun e => hy.1 (by rw [← e]; exact ha), fun e => hy.2 ⟨hy.1, a, ha, e.symm⟩⟩
  obtain ⟨v', hv'⟩ := h.right
  have vK : v' ∉ K := fun k => Set.disjoint_left.mp h.apart (KA k) hv'
  have vC : v' ∉ C₁ ∪ C₂ := Set.disjoint_left.mp h.off₂ hv'
  have away : ∀ c ∈ C₁ ∪ C₂, v' ≠ c := fun c hc e => vC (by rw [e]; exact hc)
  by_cases none : ∀ x, x ∉ N
  · obtain ⟨c, hc⟩ := h.first
    obtain ⟨d, hd⟩ := h.second
    have alone : ∀ y, y ∉ K → ∀ x ∈ K, Gᶜ.Adj x y := fun y hy x hx =>
      ⟨fun e => hy (by rw [← e]; exact hx), fun e => none y ⟨hy, x, hx, e.symm⟩⟩
    exact HasBalancedSkewPartition.of_compl
        (skew_of_point hG.compl (Q := K) (u := d) (y := v') (z := c)
      ⟨a, aK⟩ (alone d (CK d (Or.inr hd))) (fun t _ tK => alone t tK) (alone v' vK)
      (away d (Or.inr hd)) (CK c (Or.inl hc)) (h.join c hc d hd).ne (away c (Or.inl hc)).symm
      fun e => e.2 (h.join c hc d hd))
  push Not at none
  obtain ⟨n, hn⟩ := none
  have pick (D E : Set V) (join : ∀ x ∈ D, ∀ y ∈ E, G.Adj x y)
      (cov : ∀ y ∈ C₁ ∪ C₂, y ∈ D ∨ y ∈ E) (sub : ∀ x ∈ D, x ∈ C₁ ∪ C₂) (v : V) (vD : v ∈ D)
      (vN : v ∉ N) (q : V) (qE : q ∈ E) (qN : q ∈ N) : HasBalancedSkewPartition G := by
    obtain ⟨Q, QS, qQ, anti, rest⟩ :=
      exists_connected_part Gᶜ (S := {x | x ∈ N ∧ x ∈ E}) (a := q) ⟨qN, qE⟩
    refine skew_core hG (K := K) (W := W) (Q := Q) (v := v) (v' := v') ⟨a, aK⟩ conn far
      ⟨q, qQ⟩ anti (fun x hx => ⟨(QS hx).1.1, fun w => w.2 (QS hx).1⟩) (fun x hx => (QS hx).1.2)
      (fun x hx y yK yW yQ => ?_) ⟨CK v (sub v vD), vN⟩
      (fun x hx => (join v vD x (QS hx).2).symm) ⟨vK, fun k => vC (NC v' k)⟩ (away v (sub v vD))
    have yN : y ∈ N := by_contra fun k => yW ⟨yK, k⟩
    rcases cov y (NC y yN) with yD | yE
    · exact (join y yD x (QS hx).2).symm
    · by_contra no
      exact rest x hx y ⟨yN, yE⟩ yQ ⟨fun e => yQ (by rw [← e]; exact hx), no⟩
  have bN : b ∉ N := fun ⟨_, c, cK, e⟩ => loose c (KA cK) e.symm
  have back : ∀ x ∈ C₂, ∀ y ∈ C₁, G.Adj x y := fun x hx y hy => (h.join y hy x hx).symm
  rcases hb with hb | hb
  · by_cases t : ∃ q ∈ N, q ∈ C₂
    · obtain ⟨q, qN, q2⟩ := t
      exact pick C₁ C₂ h.join (fun _ hy => hy) (fun _ hx => Or.inl hx) b hb bN q q2 qN
    · push Not at t
      obtain ⟨d, hd⟩ := h.second
      exact pick C₂ C₁ back (fun _ hy => Or.symm hy) (fun _ hx => Or.inr hx) d hd
        (fun w => t d w hd) n ((NC n hn).resolve_right (t n hn)) hn
  · by_cases t : ∃ q ∈ N, q ∈ C₁
    · obtain ⟨q, qN, q1⟩ := t
      exact pick C₂ C₁ back (fun _ hy => Or.symm hy) (fun _ hx => Or.inr hx) b hb bN q q1 qN
    · push Not at t
      obtain ⟨d, hd⟩ := h.first
      exact pick C₁ C₂ h.join (fun _ hy => hy) (fun _ hx => Or.inl hx) d hd (fun w => t d w hd)
        n ((NC n hn).resolve_left (t n hn)) hn

/-- **Loose skew partitions, second case.** Suppose that a finite Berge graph has a skew partition
in which some vertex outside the separator is adjacent to all of `C₁`. Then it has a balanced skew
partition. The balanced one need not be the given one. This is the first case for the complement of
the graph.

Source: [M. Chudnovsky, N. Robertson, P. Seymour and R. Thomas, *The strong perfect graph theorem*
(4.2, p. 12)][chudnovsky2006strong]. -/
theorem HasBalancedSkewPartition.of_loose_compl [Finite V] (hG : IsBerge G) {A₁ A₂ C₁ C₂ : Set V}
    (h : SkewPartition G A₁ A₂ C₁ C₂) {a : V} (ha : a ∈ A₁ ∪ A₂)
    (full : ∀ x ∈ C₁, G.Adj x a) : HasBalancedSkewPartition G :=
  HasBalancedSkewPartition.of_compl
      (HasBalancedSkewPartition.of_loose hG.compl h.compl ha fun x hx e => e.2 (full x hx))

/-- **Star cutsets.** Suppose that a vertex `v` of a finite Berge graph and a nonempty set of its
neighbours together separate the other vertices into two nonempty sets without an edge between them.
Then the graph has a balanced skew partition. This is the case of a part of the separator with one
vertex.

Source: [M. Chudnovsky, N. Robertson, P. Seymour and R. Thomas, *The strong perfect graph theorem*
(4.1, p. 12)][chudnovsky2006strong]. -/
theorem HasBalancedSkewPartition.of_star [Finite V] (hG : IsBerge G) {v : V} {A₁ A₂ D : Set V}
    (h : SkewPartition G A₁ A₂ {v} D) : HasBalancedSkewPartition G := by
  by_cases t : ∃ a ∈ A₁, G.Adj v a
  · obtain ⟨a, ha, e⟩ := t
    refine HasBalancedSkewPartition.of_loose_compl hG h (Or.inl ha) fun x hx => ?_
    have hx : x = v := hx
    rw [hx]
    exact e
  · push Not at t
    exact HasBalancedSkewPartition.of_loose hG h (Or.inl rfl) fun x hx e => t x hx e.symm

/-- **A part with one vertex.** If a finite Berge graph has a skew partition in which one of the two
parts outside the separator is a single vertex, then it has a balanced skew partition.

Source: [M. Chudnovsky, N. Robertson, P. Seymour and R. Thomas, *The strong perfect graph theorem*
(4.1, p. 12)][chudnovsky2006strong]. -/
theorem HasBalancedSkewPartition.of_single [Finite V] (hG : IsBerge G) {a : V} {A₂ C₁ C₂ : Set V}
    (h : SkewPartition G {a} A₂ C₁ C₂) : HasBalancedSkewPartition G :=
  HasBalancedSkewPartition.of_compl (HasBalancedSkewPartition.of_star hG.compl h.compl)

/-- **One balanced pair is enough.** If a finite Berge graph has a skew partition in which one part
outside the separator and one half of the separator form a balanced pair, then it has a balanced
skew partition. The balanced one need not be the given one.

Source: [M. Chudnovsky, N. Robertson, P. Seymour and R. Thomas, *The strong perfect graph theorem*
(4.5, last case, p. 14)][chudnovsky2006strong]. -/
theorem HasBalancedSkewPartition.of_balancedPair [Finite V] (hG : IsBerge G) {A₁ A₂ C₁ C₂ : Set V}
    (h : SkewPartition G A₁ A₂ C₁ C₂) (b : BalancedPair G A₁ C₁) : HasBalancedSkewPartition G := by
  obtain ⟨K, KA, conn, hK⟩ := h.exists_connected
  obtain ⟨Q, QC, anti, hQ⟩ := hK.compl.exists_connected
  have p := hQ.compl
  rw [compl_compl] at p
  by_cases sees : ∀ x ∈ Q, ∃ a ∈ K, G.Adj x a
  swap
  · push Not at sees
    obtain ⟨b, hb, no⟩ := sees
    exact HasBalancedSkewPartition.of_loose hG p (Or.inl hb) fun a ha e => no a ha e.symm
  by_cases some : ∃ a ∈ K ∪ ((A₁ \ K) ∪ A₂), ∀ x ∈ Q, G.Adj x a
  · obtain ⟨a, ha, full⟩ := some
    exact HasBalancedSkewPartition.of_loose_compl hG p ha full
  push Not at some
  obtain ⟨r, hr⟩ := p.second
  refine skew_of_split hG (K := K) (W := (A₁ \ K) ∪ A₂) (Q := Q) (r := r) conn
    (fun a ha y hy => ⟨fun e => Set.disjoint_left.mp p.apart ha (by rw [e]; exact hy),
      p.miss a ha y hy⟩) p.first anti
    (fun x hx => ⟨fun k => Set.disjoint_left.mp p.off₁ k (Or.inl hx),
      fun w => Set.disjoint_left.mp p.off₂ w (Or.inl hx)⟩) sees
    (fun x hx y yK yW yQ => ?_) (b.mono KA QC) (fun x hx => p.join x hx r hr) p.left p.right
    (fun x => ⟨fun hx => ⟨hx, some x hx⟩, fun hx => hx.1⟩) p.apart p.miss
  rcases p.cover y with hy | hy | hy | hy
  · exact (yK hy).elim
  · exact (yW hy).elim
  · exact (yQ hy).elim
  · exact p.join x hx y hy

end SimpleGraph.Berge
