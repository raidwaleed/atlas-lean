/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.Berge.Configurations
public import MathlibExt.Combinatorics.SimpleGraph.Berge.InducedSeqLemmas

/-! # Outer paths around a set of vertices

This file prepares the theorem of Chudnovsky and Seymour on even pairs: a finite impoverished graph
is complete, or it has a star cutset, a dominant pair or an even pair. Their proof studies a
nonempty set `T` that is connected in the complement and has two nonadjacent common neighbours, such
that for every vertex outside `T` that is not a common neighbour, its neighbours among the common
neighbours form a clique (`WideSet`; for a maximal set `T` this is 3.2 of their paper). An outer
path for `T` is an induced path with at least two edges between two common neighbours of `T` whose
inner vertices neither lie in `T` nor are common neighbours of it.

For a `WideSet` an outer path has at least three edges. In the argument for impoverished graphs,
`Impoverished.two_apart` will use the path and antipath constructions here to study the first two
internal vertices of longer paths.

## References

* M. Chudnovsky and P. Seymour, *Even pairs in Berge graphs*, 3.2 (2009; numbering of the revision
  of 27 April 2007)
-/

@[expose] public section

namespace SimpleGraph.Berge

open SimpleGraph.Berge.Internal

variable {V : Type*} {G : SimpleGraph V}

/-- A nonempty set `T` that is connected in the complement and has two nonadjacent common
neighbours. For every vertex outside `T` that is not a common neighbour, those common neighbours to
which it is adjacent form a clique. These are the conditions on `T` used in the outer path
argument. -/
structure WideSet (G : SimpleGraph V) (T : Set V) : Prop where
  /-- The set is nonempty. -/
  ne : T.Nonempty
  /-- The set is connected in the complement. -/
  anti : ((Gᶜ).induce T).Preconnected
  /-- Its common neighbours are not a clique. -/
  pair : ∃ x y, x ≠ y ∧ ¬G.Adj x y ∧ CompleteTo G T x ∧ CompleteTo G T y
  /-- The neighbours of any other outside vertex among the common neighbours form a clique. -/
  clique : ∀ v, v ∉ T → ¬CompleteTo G T v → ∀ x y, CompleteTo G T x → CompleteTo G T y →
    G.Adj v x → G.Adj v y → x ≠ y → G.Adj x y

/-- An induced path with at least two edges between common neighbours of `T` whose inner vertices
are neither in `T` nor common neighbours. -/
structure OuterPath (G : SimpleGraph V) (T : Set V) (w : ℕ → V) (L : ℕ) : Prop where
  /-- The sequence is an induced path. -/
  path : InducedSeq G w L
  /-- It has length at least two. -/
  two : 2 ≤ L
  /-- It starts at a common neighbour. -/
  first : CompleteTo G T (w 0)
  /-- It ends at a common neighbour. -/
  last : CompleteTo G T (w L)
  /-- The inner vertices avoid the set. -/
  off : ∀ i, 0 < i → i < L → w i ∉ T
  /-- The inner vertices are not common neighbours. -/
  inner : ∀ i, 0 < i → i < L → ¬CompleteTo G T (w i)

/- A common neighbour of `T` is not in `T`. -/
theorem Internal.not_mem_of_completeTo {T : Set V} {v : V} (h : CompleteTo G T v) : v ∉ T :=
  fun hv => (h v hv).ne rfl

/- A common neighbour of `T` differs from every vertex that is not one. -/
theorem Internal.ne_of_completeTo {T : Set V} {v x : V} (h : CompleteTo G T v)
    (hx : ¬CompleteTo G T x) : v ≠ x := fun e => hx (by rw [← e]; exact h)

/- An induced path of length at least three between common neighbours of `T` avoids `T`. -/
theorem InducedSeq.avoids {T : Set V} {w : ℕ → V} {L : ℕ} (h : InducedSeq G w L) (l3 : 3 ≤ L)
    (first : CompleteTo G T (w 0)) (last : CompleteTo G T (w L)) : ∀ i ≤ L, w i ∉ T := by
  intro i hi ht
  have a := (h.adj_iff hi (Nat.zero_le L)).mp (first _ ht)
  have b := (h.adj_iff hi le_rfl).mp (last _ ht)
  omega

/- For length at least three, the inner vertices of an outer path avoid `T` automatically. -/
theorem OuterPath.of_three {T : Set V} {w : ℕ → V} {L : ℕ} (h : InducedSeq G w L)
    (l3 : 3 ≤ L) (first : CompleteTo G T (w 0)) (last : CompleteTo G T (w L))
    (inner : ∀ i, 0 < i → i < L → ¬CompleteTo G T (w i)) : OuterPath G T w L :=
  ⟨h, by omega, first, last, fun i _ iL => InducedSeq.avoids h l3 first last i iL.le, inner⟩

/- For a `WideSet`, every outer path has at least three edges (the consequence of 3.2 in the
reference).

Source: M. Chudnovsky and P. Seymour, *Even pairs in Berge graphs*, 3.2 (2009; numbering of the
revision of 27 April 2007). -/
theorem OuterPath.three_le {T : Set V} (wide : WideSet G T) {w : ℕ → V} {L : ℕ}
    (h : OuterPath G T w L) : 3 ≤ L := by
  have two := h.two
  by_contra lt
  obtain rfl : L = 2 := by omega
  have m := h.path.compl_adj (Nat.zero_le 2) le_rfl (Or.inl le_rfl)
  exact m.2 (wide.clique (w 1) (h.off 1 (by omega) (by omega)) (h.inner 1 (by omega) (by omega))
    _ _ h.first h.last (h.path.adj_succ (by omega)).symm (h.path.adj_succ (by omega)) m.1)

/- An outer path read backwards. -/
theorem OuterPath.reverse {T : Set V} {w : ℕ → V} {L : ℕ} (h : OuterPath G T w L) :
    OuterPath G T (fun i => w (L - i)) L where
  path := h.path.reverse
  two := h.two
  first := h.last
  last := by
    rw [Nat.sub_self]
    exact h.first
  off i i0 iL := h.off (L - i) (by omega) (by omega)
  inner i i0 iL := h.inner (L - i) (by omega) (by omega)

/- A vertex outside `T` that is not a common neighbour has a nonneighbour in `T`. -/
theorem Internal.exists_compl_adj {T : Set V} {x : V} (xT : x ∉ T) (hx : ¬CompleteTo G T x) :
    ∃ a ∈ T, Gᶜ.Adj x a := by
  by_contra! no
  refine hx fun a ha => ?_
  by_contra e
  exact no a ha ⟨fun q => xT (by rw [q]; exact ha), fun q => e q.symm⟩

/- Let `T` be connected in the complement. Two adjacent vertices outside `T` that both have a
nonneighbour in `T` are the ends of an induced path of the complement with inner vertices in `T`. -/
theorem Internal.exists_antipath {T : Set V} (anti : ((Gᶜ).induce T).Preconnected) {u v : V}
    (uv : G.Adj u v) (uT : u ∉ T) (vT : v ∉ T) (hu : ¬CompleteTo G T u)
    (hv : ¬CompleteTo G T v) : ∃ (s : ℕ → V) (M : ℕ), InducedSeq Gᶜ s M ∧ 2 ≤ M ∧ s 0 = u ∧
      s M = v ∧ ∀ i, 0 < i → i < M → s i ∈ T :=
  exists_inducedSeq_through anti uv.ne (fun e => e.2 uv) (exists_compl_adj uT hu)
    (exists_compl_adj vT hv)

end SimpleGraph.Berge
