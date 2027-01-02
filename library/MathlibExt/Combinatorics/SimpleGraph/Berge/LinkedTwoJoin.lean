/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.Berge.Outcomes
public import MathlibExt.Combinatorics.SimpleGraph.Berge.SkewPartition

/-! # Two-joins with linked sides

A two-join splits the vertices of a graph into two sides, each with two attachment sets. A side is
linked if every component of it meets both of its attachment sets. In a finite Berge graph a
two-join with a side that is not linked gives a balanced skew partition. So a finite Berge graph
with a two-join has a balanced skew partition or a two-join with linked sides.

## References

* [M. Chudnovsky, N. Robertson, P. Seymour and R. Thomas, *The strong perfect graph theorem*
  (Section 1)][chudnovsky2006strong]
-/

@[expose] public section

namespace SimpleGraph.Berge

open SimpleGraph.Berge.Internal

variable {V : Type*} {G : SimpleGraph V} {X Y : Wing V}

/-- A side of a two-join is linked if every component of its induced subgraph meets both attachment
sets. -/
def Wing.Linked (G : SimpleGraph V) (X : Wing V) : Prop :=
  ∀ (K : (G.induce X.zone).ConnectedComponent) (i : Bool), ∃ x ∈ K, (x : V) ∈ X.port i

/-- **Two-join with linked sides.** The vertices split into two sides with at least three vertices
each. Each side has two disjoint nonempty attachment sets. The edges between the sides are those
between corresponding attachment sets, and all of these are present. Every component of a side meets
both of its attachment sets. No side is a path with two edges between two single attachment
vertices.

These are the two-joins in Section 1 of the reference. There a side that is a path between two
single attachment vertices must have at least three edges. With the condition on components this
gives at least three vertices on each side.

Source: [M. Chudnovsky, N. Robertson, P. Seymour and R. Thomas, *The strong perfect graph theorem*
(Section 1)][chudnovsky2006strong]. -/
def HasTwoJoin (G : SimpleGraph V) : Prop :=
  ∃ X Y : Wing V, Seam G X Y ∧ (X.Linked G ∧ Y.Linked G) ∧ ¬X.Short G ∧ ¬Y.Short G

/- A two-join with linked sides is a two-join. -/
theorem HasTwoJoin.twoJoin (h : HasTwoJoin G) : HasWeakTwoJoin G :=
  let ⟨X, Y, s, _, short⟩ := h
  ⟨X, Y, s, short⟩

/-- In a finite Berge graph let `K` be a part of a side of a two-join without an edge to the rest of
the side, and let one of the attachment sets have no vertex in `K`. If `K` has a vertex outside the
other attachment set, or two vertices, cutting off `K` or part of it gives a loose skew partition.
Hence the graph has a balanced skew partition, not necessarily the same one. -/
private theorem Seam.skewBal_of_part [Finite V] (hG : IsBerge G) (s : Seam G X Y) {K : Set V}
    {i : Bool} (sub : K ⊆ X.zone) (closed : ∀ x ∈ K, ∀ y ∈ X.zone, G.Adj x y → y ∈ K)
    (miss : ∀ x ∈ K, x ∉ X.port i)
    (size : (∃ x ∈ K, x ∉ X.port (!i)) ∨ ∃ x ∈ K, ∃ y ∈ K, x ≠ y) : HasBalancedSkewPartition G := by
  have YX {y : V} {j : Bool} (hy : y ∈ Y.port j) : y ∉ X.zone := fun k =>
    (s.partition y).mp k (Y.sub _ hy)
  -- an edge that leaves `K` joins the other pair of attachment sets
  have out {x y : V} (hx : x ∈ K) (hy : y ∉ K) (e : G.Adj x y) :
      x ∈ X.port (!i) ∧ y ∈ Y.port (!i) := by
    have yX : y ∉ X.zone := fun k => hy (closed x hx y k e)
    obtain ⟨j, hj, hj'⟩ :=
      (s.cross (sub hx) (not_not.mp fun n => yX ((s.partition y).mpr n))).mp e
    obtain rfl : j = !i := by
      cases i <;> cases j <;> first | rfl | exact (miss x hx hj).elim
    exact ⟨hj, hj'⟩
  have full {x y : V} (hx : x ∈ X.port (!i)) (hy : y ∈ Y.port (!i)) : G.Adj x y :=
    (s.cross (X.sub _ hx) (Y.sub _ hy)).mpr ⟨_, hx, hy⟩
  obtain ⟨p, hp⟩ := X.live i
  have pX := X.sub i hp
  have pK : p ∉ K := fun k => miss p k hp
  by_cases meets : ∃ x ∈ K, x ∈ X.port (!i)
  · obtain ⟨q, hq⟩ := Y.live (!i)
    by_cases rest : ∃ x ∈ K, x ∉ X.port (!i)
    · refine HasBalancedSkewPartition.of_loose hG (A₁ := {x | x ∈ K ∧ x ∉ X.port (!i)})
        (A₂ := {x | x ∉ K ∧ x ∉ Y.port (!i)}) (C₁ := {x | x ∈ K ∧ x ∈ X.port (!i)})
        (C₂ := Y.port (!i)) (b := q) ⟨rest, ⟨p, pK, fun k => YX k pX⟩, meets, ⟨q, hq⟩, fun x => ?_,
          Set.disjoint_left.mpr fun x hx k => k.1 hx.1, Set.disjoint_left.mpr fun x hx k => ?_,
          Set.disjoint_left.mpr fun x hx k => k.elim (fun k => hx.1 k.1) hx.2,
          fun x hx y hy e => hx.2 (out hx.1 hy.1 e).1, fun x hx y hy => full hx.2 hy⟩ (.inr hq)
        fun x hx e => hx.2 (out hx.1 (fun k => YX hq (sub k)) e).1
      · simp only [Set.mem_ofPred_eq]
        tauto
      · exact k.elim (fun k => hx.2 k.2) fun k => YX k (sub hx.1)
    · push Not at rest
      obtain ⟨k, hk, k', hk', ne⟩ := size.resolve_left fun ⟨x, hx, n⟩ => n (rest x hx)
      refine HasBalancedSkewPartition.of_loose_compl hG (A₁ := {k})
          (A₂ := {x | x ∉ K ∧ x ∉ Y.port (!i)})
        (C₁ := Y.port (!i)) (C₂ := {x | x ∈ K ∧ x ≠ k}) (a := k) ⟨⟨k, rfl⟩,
          ⟨p, pK, fun k => YX k pX⟩, ⟨q, hq⟩, ⟨k', hk', ne.symm⟩, fun x => ?_,
          Set.disjoint_left.mpr fun x hx n => n.1 (by rw [hx]; exact hk),
          Set.disjoint_left.mpr fun x hx n => ?_,
          Set.disjoint_left.mpr fun x hx n => n.elim hx.2 fun n => hx.1 n.1, fun x hx y hy e => ?_,
          fun x hx y hy => (full (rest y hy.1) hx).symm⟩ (.inl rfl)
        fun x hx => (full (rest k hk) hx).symm
      · by_cases xk : x = k
        · exact .inl xk
        · simp only [Set.mem_ofPred_eq]
          tauto
      · rw [hx] at n
        exact n.elim (fun n => YX n (sub hk)) fun n => n.2 rfl
      · rw [hx] at e
        exact hy.2 (out hk hy.1 e).2
  · push Not at meets
    have stay {x y : V} (hx : x ∈ K) (e : G.Adj x y) : y ∈ K :=
      not_not.mp fun n => meets x hx (out hx n e).1
    obtain ⟨k, hk⟩ : K.Nonempty := by
      rcases size with ⟨x, hx, -⟩ | ⟨x, hx, -⟩ <;> exact ⟨x, hx⟩
    obtain ⟨q, hq⟩ := Y.live i
    obtain ⟨z, hz, zq, -⟩ := Y.large q q
    have zX : z ∉ X.zone := fun k => (s.partition z).mp k hz
    have pq : G.Adj p q := (s.cross pX (Y.sub _ hq)).mpr ⟨i, hp, hq⟩
    have qK : q ∉ K := fun k => YX hq (sub k)
    refine HasBalancedSkewPartition.of_loose hG (A₁ := K) (A₂ := {x | x ∉ K ∧ x ≠ p ∧ x ≠ q})
        (C₁ := {p})
      (C₂ := {q}) (b := p) ⟨⟨k, hk⟩,
        ⟨z, fun k => zX (sub k), fun e => zX (by rw [e]; exact pX), zq⟩, ⟨p, rfl⟩, ⟨q, rfl⟩,
        fun x => ?_, Set.disjoint_left.mpr fun x hx n => n.1 hx,
        Set.disjoint_left.mpr fun x hx n => ?_,
        Set.disjoint_left.mpr fun x hx n => n.elim hx.2.1 hx.2.2,
        fun x hx y hy e => hy.1 (stay hx e), fun x hx y hy => by rw [hx, hy]; exact pq⟩ (.inl rfl)
      fun x hx e => pK (stay hx e)
    · simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      tauto
    · rcases n with n | n <;> rw [n] at hx
      exacts [pK hx, qK hx]

/-- Let `u` and `v` be distinct nonadjacent vertices of a finite Berge graph, where `u` has a
neighbour and every neighbour of `u` is one of `v`. If some other vertex is not adjacent to `u`,
then the graph has a balanced skew partition: `v` and the neighbours of `u` cut off `u`. -/
private theorem skewBal_of_dominated [Finite V] (hG : IsBerge G) {u v w : V} (uv : u ≠ v)
    (nadj : ¬G.Adj u v) (some : (G.neighborSet u).Nonempty)
    (sub : G.neighborSet u ⊆ G.neighborSet v) (wu : w ≠ u) (wv : w ≠ v) (wn : ¬G.Adj u w) :
    HasBalancedSkewPartition G := by
  refine HasBalancedSkewPartition.of_single hG (a := u) (A₂ := {x | x ≠ u ∧ x ≠ v ∧ ¬G.Adj u x})
      (C₁ := {v})
    (C₂ := G.neighborSet u) ⟨⟨u, rfl⟩, ⟨w, wu, wv, wn⟩, ⟨v, rfl⟩, some, fun x => ?_,
    Set.disjoint_left.mpr fun x hx h => h.1 hx, Set.disjoint_left.mpr ?_,
    Set.disjoint_left.mpr fun x hx h => h.elim hx.2.1 hx.2.2, ?_, ?_⟩
  · by_cases a : x = u
    · exact Or.inl a
    by_cases b : x = v
    · exact Or.inr (Or.inr (Or.inl b))
    by_cases c : G.Adj u x
    · exact Or.inr (Or.inr (Or.inr c))
    · exact Or.inr (Or.inl ⟨a, b, c⟩)
  · rintro x rfl (h | h)
    exacts [uv h, G.loopless.irrefl _ h]
  · rintro x rfl y hy
    exact hy.2.2
  · rintro x rfl y hy
    exact sub hy

/-- In a finite Berge graph a side of a two-join is linked, or there is a balanced skew
partition. -/
private theorem Seam.linked_or_skewBal [Finite V] (hG : IsBerge G) (s : Seam G X Y) :
    X.Linked G ∨ HasBalancedSkewPartition G := by
  refine or_iff_not_imp_left.mpr fun no => ?_
  unfold Wing.Linked at no
  push Not at no
  obtain ⟨K, i, none⟩ := no
  let S : Set V := {x | ∃ hx : x ∈ X.zone, (⟨x, hx⟩ : X.zone) ∈ K}
  have closed : ∀ x ∈ S, ∀ y ∈ X.zone, G.Adj x y → y ∈ S := fun x ⟨hx, k⟩ y hy e =>
    ⟨hy, K.mem_supp_of_adj_mem_supp k (induce_adj.mpr e)⟩
  by_cases size : (∃ x ∈ S, x ∉ X.port (!i)) ∨ ∃ x ∈ S, ∃ y ∈ S, x ≠ y
  · exact s.skewBal_of_part hG (K := S) (fun x ⟨hx, _⟩ => hx) closed
      (fun x ⟨hx, k⟩ => none ⟨x, hx⟩ k) size
  push Not at size
  obtain ⟨⟨k, kX⟩, hk⟩ := K.nonempty_supp
  have kS : k ∈ S := ⟨kX, hk⟩
  have kp : k ∈ X.port (!i) := size.1 k kS
  -- the component is a single vertex `k` of the other attachment set
  have alone : ∀ y ∈ X.zone, ¬G.Adj k y := fun y hy e =>
    e.ne (size.2 k kS y (closed k kS y hy e))
  by_cases twin : ∃ k' ∈ X.port (!i), k' ≠ k
  · obtain ⟨k', hk', ne⟩ := twin
    obtain ⟨w, hw⟩ := X.live i
    obtain ⟨q, hq⟩ := Y.live (!i)
    have apart {v : V} (hv : v ∈ X.port (!i)) : w ≠ v := fun e => by
      have := X.unique hw (by rw [e]; exact hv)
      cases i <;> cases this
    refine skewBal_of_dominated hG (u := k) (v := k') (w := w) ne.symm (alone k' (X.sub _ hk'))
      ⟨q, (s.cross kX (Y.sub _ hq)).mpr ⟨_, kp, hq⟩⟩ (fun y hy => ?_) (apart kp) (apart hk')
      (alone w (X.sub _ hw))
    have yX : y ∉ X.zone := fun h => alone y h hy
    obtain ⟨j, hj, hj'⟩ := (s.cross kX (not_not.mp fun n => yX ((s.partition y).mpr n))).mp hy
    obtain rfl : j = !i := X.unique hj kp
    exact (s.cross (X.sub _ hk') (Y.sub _ hj')).mpr ⟨_, hk', hj'⟩
  · -- the rest of the side misses the other attachment set and has two vertices
    push Not at twin
    obtain ⟨u, hu, uk, -⟩ := X.large k k
    obtain ⟨v, hv, vk, vu⟩ := X.large k u
    exact s.skewBal_of_part hG (K := {x | x ∈ X.zone ∧ x ≠ k}) (i := !i) (fun x hx => hx.1)
      (fun x hx y hy e => ⟨hy, fun h => alone x hx.1 (by rw [← h]; exact e.symm)⟩)
      (fun x hx hp => hx.2 (twin x hp)) (.inr ⟨u, ⟨hu, uk⟩, v, ⟨hv, vk⟩, vu.symm⟩)

/-- **Linked sides.** A finite Berge graph with a two-join has a two-join with linked sides or a
balanced skew partition. -/
theorem HasWeakTwoJoin.linked_or_skewBal [Finite V] (h : HasWeakTwoJoin G) (hG : IsBerge G) :
    HasTwoJoin G ∨ HasBalancedSkewPartition G := by
  obtain ⟨X, Y, s, short⟩ := h
  have flip : Seam G Y X := ⟨fun x => by rw [s.partition]; simp, fun hx hy => by
    rw [adj_comm, s.cross hy hx]
    simp only [and_comm]⟩
  rcases s.linked_or_skewBal hG with x | b
  · rcases flip.linked_or_skewBal hG with y | b
    exacts [.inl ⟨X, Y, s, ⟨x, y⟩, short⟩, .inr b]
  · exact .inr b

end SimpleGraph.Berge
