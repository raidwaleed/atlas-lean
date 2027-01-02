/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.Berge.InducedSeqLemmas
public import MathlibExt.Combinatorics.SimpleGraph.Berge.LooseSkewPartition
public import MathlibExt.Combinatorics.SimpleGraph.Berge.SkewPartition
import MathlibExt.Combinatorics.SimpleGraph.EdgeBoundary

/-! # Paths of both parities and kernels in skew partitions

Take a skew partition of a finite Berge graph. This file gives two conditions under which the graph
also has a balanced skew partition.

If two vertices of the separator are the ends of two induced paths through the rest, one of even and
one of odd length, or if the same happens in the complement with the separator and the rest
exchanged, then the skew partition is loose (4.3 of the reference,
`IsSkewPartition.loose_of_two_paths` and `IsSkewPartition.loose_of_two_antipaths`). So the graph has
a balanced one by 4.2.

A kernel is a subset of one half of the separator that is connected in the complement and contains a
nonneighbour of every vertex of some part outside. It is enough that a kernel and one of the two
parts form a balanced pair (4.6), and this can be read off from single paths and antipaths of even
length (4.7). The two parts and the two halves need not be components.

## References

* [M. Chudnovsky, N. Robertson, P. Seymour and R. Thomas, *The strong perfect graph theorem*
  (Section 4 (4.3, 4.6 and 4.7))][chudnovsky2006strong]
-/

public section

namespace SimpleGraph.Berge

open SimpleGraph.Berge.Internal

variable {V : Type*} {G : SimpleGraph V}

/- The two parts of a skew partition outside the separator can be exchanged. -/
theorem SkewPartition.swap {A₁ A₂ C₁ C₂ : Set V} (h : SkewPartition G A₁ A₂ C₁ C₂) :
    SkewPartition G A₂ A₁ C₁ C₂ where
  left := h.right
  right := h.left
  first := h.first
  second := h.second
  cover x := by
    have := h.cover x
    tauto
  apart := h.apart.symm
  off₁ := h.off₂
  off₂ := h.off₁
  miss x hx y hy e := h.miss y hy x hx e.symm
  join := h.join

/- Swapping the halves of a skew separator preserves the skew partition. -/
theorem SkewPartition.flip {A₁ A₂ C₁ C₂ : Set V} (h : SkewPartition G A₁ A₂ C₁ C₂) :
    SkewPartition G A₁ A₂ C₂ C₁ := by
  have := h.compl.swap.compl
  rwa [compl_compl] at this

/- **A connected set and a vertex behind the separator.** Let a finite Berge graph have a skew
partition with separator `C₁ ∪ C₂` and parts `A₁`, `A₂`. Suppose that every vertex of `C₁` has a
neighbour in a connected subset `K` of `A₂`, and that some vertex is adjacent to all of `C₁`, but to
nothing in `K`, and lies outside `K`. Then the graph has a balanced skew partition.

This combines 2.6, 2.7 and 4.5 of the reference.

Source: [M. Chudnovsky, N. Robertson, P. Seymour and R. Thomas, *The strong perfect graph theorem*
(2.6, 2.7 and 4.5)][chudnovsky2006strong]. -/
theorem HasBalancedSkewPartition.of_behind [Finite V] (hG : IsBerge G) {A₁ A₂ C₁ C₂ K : Set V}
    (h : SkewPartition G A₁ A₂ C₁ C₂) (sub : K ⊆ A₂) (conn : (G.induce K).Preconnected)
    (sees : ∀ x ∈ C₁, ∃ a ∈ K, G.Adj x a) {v : V} (far : ∀ a ∈ K, a ≠ v ∧ ¬G.Adj a v)
    (near : ∀ x ∈ C₁, G.Adj x v) : HasBalancedSkewPartition G :=
  HasBalancedSkewPartition.of_balancedPair hG h
      ((hG.balancedPair far near).transfer hG K.toFinite conn sees
    (fun a ha hc => Set.disjoint_left.mp h.off₂ (sub ha) (Or.inl hc)) fun a ha y hy =>
      ⟨fun e => Set.disjoint_left.mp h.apart hy (by rw [← e]; exact sub ha),
        fun e => h.miss y hy a (sub ha) e.symm⟩)

/-- Two nonempty disjoint sets without an edge between them have a disconnected union. -/
private theorem not_preconnected_union {S T : Set V} (hS : S.Nonempty) (hT : T.Nonempty)
    (dis : Disjoint S T) (no : ∀ x ∈ S, ∀ y ∈ T, ¬G.Adj x y) :
    ¬(G.induce (S ∪ T)).Preconnected := by
  intro c
  obtain ⟨s, hs⟩ := hS
  obtain ⟨t, ht⟩ := hT
  obtain ⟨x, hx, y, hy, e⟩ := c.exists_adj_of_mem_of_notMem (s := {x | x.1 ∈ S})
    (u := ⟨s, Or.inl hs⟩) (v := ⟨t, Or.inr ht⟩) hs (Set.disjoint_right.mp dis ht)
  exact no x hx y (y.2.resolve_left hy) (induce_adj.mp e)

/- The two parts and the two halves of a skew partition form the two sets of `IsSkewPartition`. -/
theorem SkewPartition.isSkewPartition {A₁ A₂ C₁ C₂ : Set V} (h : SkewPartition G A₁ A₂ C₁ C₂) :
    IsSkewPartition G (A₁ ∪ A₂) (C₁ ∪ C₂) where
  isCompl := ⟨Set.disjoint_union_left.mpr ⟨h.off₁, h.off₂⟩,
    codisjoint_iff.mpr (Set.eq_univ_of_forall fun x => or_assoc.mpr (h.cover x))⟩
  disconnected := not_preconnected_union h.left h.right h.apart h.miss
  disconnected_compl := not_preconnected_union h.first h.second
    (Set.disjoint_left.mpr fun x hx hy => (h.join x hx x hy).ne rfl)
      fun x hx y hy e => e.2 (h.join x hx y hy)

variable {A B : Set V}

/-- In the complement the two sets of a skew partition exchange their roles. -/
theorem _root_.SimpleGraph.IsSkewPartition.compl (h : IsSkewPartition G A B) :
    IsSkewPartition Gᶜ B A :=
  ⟨h.isCompl.symm, h.disconnected_compl, by rw [compl_compl]; exact h.disconnected⟩

/-- A loose skew partition of a graph is one of the complement with the two sets exchanged. -/
theorem _root_.SimpleGraph.IsLooseSkewPartition.compl (h : IsLooseSkewPartition G A B) :
    IsLooseSkewPartition Gᶜ B A where
  toIsSkewPartition := h.toIsSkewPartition.compl
  loose := by
    rw [compl_compl]
    rcases h.loose with ⟨b, hb, K, far⟩ | ⟨a, ha, K, full⟩
    · exact Or.inr ⟨b, hb, K, fun a k => ⟨fun e =>
        Set.disjoint_left.mp h.isCompl.disjoint a.2 (by rw [← e]; exact hb), far a k⟩⟩
    · exact Or.inl ⟨a, ha, K, fun b k e => e.2 (full b k)⟩

/-- A piece of `A` without edges to the rest of `A` contains the component of each of its
vertices. -/
private theorem component_subset {K : Set V} {a : V} (ha : a ∈ A) (aK : a ∈ K)
    (out : ∀ x ∈ K, ∀ y ∈ A, y ∉ K → ¬G.Adj x y) (y : A)
    (hy : y ∈ (G.induce A).connectedComponentMk ⟨a, ha⟩) : (y : V) ∈ K := by
  obtain ⟨w⟩ := (ConnectedComponent.exact hy).symm
  suffices h : ∀ x y : A, (G.induce A).Walk x y → (x : V) ∈ K → (y : V) ∈ K from h _ _ w aK
  intro x y w
  induction w with
  | nil => exact id
  | @cons x z _ e _ ih =>
    exact fun hx => ih (by_contra fun n => out x hx z z.2 n (induce_adj.mp e))

/-- The argument for 4.3 of the reference, for sequences. -/
private theorem loose_of_two_seq (h : IsSkewPartition G A B) (hG : IsBerge G) {p q : ℕ → V}
    {k m : ℕ} (hp : InducedSeq G p k) (hq : InducedSeq G q m) (k2 : 2 ≤ k) (m2 : 2 ≤ m)
    (first : p 0 = q 0) (last : p k = q m) (u : p 0 ∈ B) (v : p k ∈ B)
    (inp : ∀ i, 0 < i → i < k → p i ∈ A) (inq : ∀ i, 0 < i → i < m → q i ∈ A)
    (odd : Odd (k + m)) : IsLooseSkewPartition G A B := by
  refine ⟨h, Or.inl ?_⟩
  by_contra! all
  -- the piece of `A` that contains the interior of the first path
  obtain ⟨K, KA, pK, connK, out⟩ := exists_connected_part G (inp 1 one_pos (by omega))
  have clear : ∀ x ∈ K, ∀ y ∈ A \ K, x ≠ y ∧ ¬G.Adj x y := fun x hx y hy =>
    ⟨fun e => hy.2 (by rw [← e]; exact hx), out x hx y hy.1 hy.2⟩
  have miss : ∀ x ∈ K, ∀ y ∈ A \ K, ¬G.Adj x y := fun x hx y hy => (clear x hx y hy).2
  have split : ∀ x ∈ A, x ∈ K ∪ A \ K := fun x hx => by
    by_cases xK : x ∈ K
    exacts [Or.inl xK, Or.inr ⟨hx, xK⟩]
  have pK := (hp.interior_subset_or_subset miss fun i i0 ik => split _ (inp i i0 ik)).resolve_right
    fun n => (n 1 one_pos (by omega)).2 pK
  -- it also contains the interior of the second one, since the two lengths have an odd sum
  have qK := (hq.interior_subset_or_subset miss fun i i0 im => split _ (inq i i0 im)).resolve_right
    fun n => Nat.not_even_iff_odd.mpr odd (hG.even_add hp hq k2 m2 first.symm last.symm
      fun i j i0 ik j0 jm => clear _ (pK i i0 ik) _ (n j j0 jm))
  -- a path between the same ends through another component has a wrong parity for one of them
  obtain ⟨z, zA, zK⟩ : (A \ K).Nonempty := by
    by_contra none
    have eq : K = A := KA.antisymm fun x hx => by_contra fun n => none ⟨x, hx, n⟩
    exact h.disconnected (by rw [← eq]; exact connK)
  obtain ⟨L, LT, zL, conn, outL⟩ := exists_connected_part G (show z ∈ A \ K from ⟨zA, zK⟩)
  have sees (x : V) (hx : x ∈ B) : ∃ a ∈ L, G.Adj x a := by
    obtain ⟨a, ha, e⟩ := all x hx ((G.induce A).connectedComponentMk ⟨z, zA⟩)
    refine ⟨a, component_subset zA zL (fun x hx y hy n e => ?_) a ha, e⟩
    by_cases yK : y ∈ K
    · exact miss y yK x (LT hx) e.symm
    · exact outL x hx y ⟨hy, yK⟩ n e
  have ends := hp 0 k (by omega) le_rfl
  obtain ⟨r, n, hr, n2, r0, rn, inL⟩ := exists_inducedSeq_through conn ends.1
    (fun e => by have := ends.2.mp e; omega) (sees _ u) (sees _ v)
  obtain ⟨a, ha⟩ := hG.even_add hp hr k2 n2 r0 rn fun i j i0 ik j0 jn =>
    clear _ (pK i i0 ik) _ (LT (inL j j0 jn))
  obtain ⟨b, hb⟩ := hG.even_add hq hr m2 n2 (r0.trans first) (rn.trans last)
    fun i j i0 im j0 jn => clear _ (qK i i0 im) _ (LT (inL j j0 jn))
  obtain ⟨c, hc⟩ := odd
  omega

/-- **Paths of both parities** (first half of 4.3 in the reference). Take a skew partition `(A, B)`
in a Berge graph. If two vertices of `B` are joined by an induced path of odd length and by one of
even length, both with all inner vertices in `A`, then the skew partition is loose.

Source: [M. Chudnovsky, N. Robertson, P. Seymour and R. Thomas, *The strong perfect graph theorem*
(4.3)][chudnovsky2006strong]. -/
theorem _root_.SimpleGraph.IsSkewPartition.loose_of_two_paths (h : IsSkewPartition G A B)
    (hG : IsBerge G) {k m : ℕ} (p : pathGraph (k + 1) ↪g G) (q : pathGraph (m + 1) ↪g G)
    (first : p 0 = q 0) (last : p (Fin.last k) = q (Fin.last m)) (u : p 0 ∈ B)
    (v : p (Fin.last k) ∈ B) (inp : ∀ i, i ≠ 0 → i ≠ Fin.last k → p i ∈ A)
    (inq : ∀ i, i ≠ 0 → i ≠ Fin.last m → q i ∈ A) (odd : Odd k) (even : Even m) :
    IsLooseSkewPartition G A B := by
  obtain ⟨p', hp, ep⟩ := exists_inducedSeq p
  obtain ⟨q', hq, eq⟩ := exists_inducedSeq q
  have p0 : p' 0 = p 0 := ep 0
  have pk : p' k = p (Fin.last k) := ep (Fin.last k)
  have q0 : q' 0 = q 0 := eq 0
  have qm : q' m = q (Fin.last m) := eq (Fin.last m)
  have ends := hp 0 k odd.pos le_rfl
  -- both paths have an inner vertex, since the ends are different and only one length is even
  have m2 : 2 ≤ m := by
    rcases m with _ | _ | m
    · exact (ends.1 (by rw [p0, pk, first, last]; rfl)).elim
    · exact absurd even (by decide)
    · omega
  have k2 : 2 ≤ k := by
    by_contra small
    have pos := odd.pos
    have e := ends.2.mpr (by omega)
    rw [p0, pk, first, last, ← q0, ← qm] at e
    have := (hq 0 m (by omega) le_rfl).2.mp e
    omega
  refine loose_of_two_seq h hG hp hq k2 m2 (by rw [p0, q0, first]) (by rw [pk, qm, last])
    (by rw [p0]; exact u) (by rw [pk]; exact v) (fun i i0 ik => ?_) (fun i i0 im => ?_)
    (odd.add_even even)
  · rw [show p' i = p ⟨i, by omega⟩ from ep ⟨i, by omega⟩]
    exact inp _ (fun e => i0.ne' (congrArg Fin.val e)) fun e => ik.ne (congrArg Fin.val e)
  · rw [show q' i = q ⟨i, by omega⟩ from eq ⟨i, by omega⟩]
    exact inq _ (fun e => i0.ne' (congrArg Fin.val e)) fun e => im.ne (congrArg Fin.val e)

/-- **Antipaths of both parities** (second half of 4.3 in the reference). Take a skew partition
`(A, B)` in a Berge graph. If two vertices of `A` are joined by an induced path of the complement of
odd length and by one of even length, both with all inner vertices in `B`, then the skew partition
is loose.

Source: [M. Chudnovsky, N. Robertson, P. Seymour and R. Thomas, *The strong perfect graph theorem*
(4.3)][chudnovsky2006strong]. -/
theorem _root_.SimpleGraph.IsSkewPartition.loose_of_two_antipaths (h : IsSkewPartition G A B)
    (hG : IsBerge G) {k m : ℕ} (p : pathGraph (k + 1) ↪g Gᶜ) (q : pathGraph (m + 1) ↪g Gᶜ)
    (first : p 0 = q 0) (last : p (Fin.last k) = q (Fin.last m)) (u : p 0 ∈ A)
    (v : p (Fin.last k) ∈ A) (inp : ∀ i, i ≠ 0 → i ≠ Fin.last k → p i ∈ B)
    (inq : ∀ i, i ≠ 0 → i ≠ Fin.last m → q i ∈ B) (odd : Odd k) (even : Even m) :
    IsLooseSkewPartition G A B := by
  have := (h.compl.loose_of_two_paths hG.compl p q first last u v inp inq odd even).compl
  rwa [compl_compl] at this

/- **Paths of both parities**, for sequences and the four sets of `SkewPartition`. If two vertices
of the separator of a skew partition of a finite Berge graph are joined through the remaining
vertices by two induced paths, both with an inner vertex, whose lengths have an odd sum, then the
graph has a balanced skew partition. This is what 4.3 and 4.2 of the reference give together. -/
theorem HasBalancedSkewPartition.of_two_paths [Finite V] (hG : IsBerge G) {A₁ A₂ C₁ C₂ : Set V}
    (h : SkewPartition G A₁ A₂ C₁ C₂) {p q : ℕ → V} {k m : ℕ} (hp : InducedSeq G p k)
    (hq : InducedSeq G q m) (k2 : 2 ≤ k) (m2 : 2 ≤ m) (first : p 0 = q 0) (last : p k = q m)
    (u : p 0 ∈ C₁ ∪ C₂) (v : p k ∈ C₁ ∪ C₂) (inp : ∀ i, 0 < i → i < k → p i ∈ A₁ ∪ A₂)
    (inq : ∀ i, 0 < i → i < m → q i ∈ A₁ ∪ A₂) (odd : Odd (k + m)) :
    HasBalancedSkewPartition G :=
  skewBal_iff.mpr ((loose_of_two_seq h.isSkewPartition hG hp hq k2 m2 first last u v inp inq
    odd).exists_isBalancedSkewPartition hG)

/- **Antipaths of both parities.** If two vertices outside the separator of a skew partition of a
finite Berge graph are joined through the separator by an odd and by an even induced antipath, both
with an inner vertex, then the graph has a balanced skew partition.

This is the case of antipaths in 4.3 of the reference, without the statement there that the given
skew partition is loose.

Source: [M. Chudnovsky, N. Robertson, P. Seymour and R. Thomas, *The strong perfect graph theorem*
(4.3)][chudnovsky2006strong]. -/
theorem HasBalancedSkewPartition.of_two_antipaths [Finite V] (hG : IsBerge G) {A₁ A₂ C₁ C₂ : Set V}
    (h : SkewPartition G A₁ A₂ C₁ C₂) {p q : ℕ → V} {k m : ℕ} (hp : InducedSeq Gᶜ p k)
    (hq : InducedSeq Gᶜ q m) (k2 : 2 ≤ k) (m2 : 2 ≤ m) (first : p 0 = q 0) (last : p k = q m)
    (u : p 0 ∈ A₁ ∪ A₂) (v : p k ∈ A₁ ∪ A₂) (inp : ∀ i, 0 < i → i < k → p i ∈ C₁ ∪ C₂)
    (inq : ∀ i, 0 < i → i < m → q i ∈ C₁ ∪ C₂) (odd : Odd (k + m)) :
    HasBalancedSkewPartition G :=
  .of_compl (.of_two_paths hG.compl h.compl hp hq k2 m2 first last u v inp inq odd)

/-- **Kernel criterion for a split.** Let a finite Berge graph have a skew partition with outside
parts `A₁`, `A₂` and separator parts `C₁`, `C₂`. Suppose `W ⊆ C₁` is connected in the complement and
every vertex of `A₁` has a nonneighbour in `W`. If `(A₁, W)` or `(A₂, W)` is balanced, the graph has
a balanced skew partition. This version of 4.6 in the reference uses parts rather than specified
components.

Source: [M. Chudnovsky, N. Robertson, P. Seymour and R. Thomas, *The strong perfect graph theorem*
(4.6)][chudnovsky2006strong]. -/
theorem HasBalancedSkewPartition.of_kernel [Finite V] (hG : IsBerge G) {A₁ A₂ C₁ C₂ W : Set V}
    (h : SkewPartition G A₁ A₂ C₁ C₂) (sub : W ⊆ C₁) (conn : ((Gᶜ).induce W).Preconnected)
    (miss : ∀ a ∈ A₁, ¬CompleteTo G W a) (b : BalancedPair G A₁ W ∨ BalancedPair G A₂ W) :
    HasBalancedSkewPartition G := by
  have finish (b : BalancedPair G A₁ W) : HasBalancedSkewPartition G :=
    HasBalancedSkewPartition.of_balancedPair hG h.flip (b.transfer_compl hG W.toFinite conn miss
      (fun x hx ha => Set.disjoint_left.mp h.off₁ ha (Or.inl (sub hx)))
      fun x hx y hy => h.join x (sub hx) y hy)
  rcases b with b | b
  · exact finish b
  obtain ⟨K, KA, connK, hK⟩ := h.swap.exists_connected
  by_cases sees : ∀ x ∈ W, ∃ a ∈ K, G.Adj x a
  · exact finish ((b.mono KA subset_rfl).transfer hG K.toFinite connK sees
      (fun a ha hw => Set.disjoint_left.mp h.off₂ (KA ha) (Or.inl (sub hw))) fun a ha y hy =>
        ⟨fun e => Set.disjoint_left.mp h.apart hy (by rw [← e]; exact KA ha),
          fun e => h.miss y hy a (KA ha) e.symm⟩)
  · push Not at sees
    obtain ⟨x, hx, no⟩ := sees
    exact HasBalancedSkewPartition.of_loose hG hK (Or.inl (sub hx)) fun a ha e => no a ha e.symm

/-- **Even connections to a kernel.** In a finite Berge graph with a skew partition, take a set
`W ⊆ C₁` that is connected in the complement. Suppose all vertices of `A₁` or all vertices of `A₂`
have a nonneighbour in `W`. Assume that an even induced path through `A₁` joins any two nonadjacent
members of `W` that both have neighbours in `A₁`. For each edge of `A₁` whose endpoints each have a
nonneighbour in `W`, assume an even induced antipath through `W` between those ends. Under these
hypotheses the graph has a balanced skew partition. This form of 4.7 in the reference uses the given
parts instead of components.

Source: [M. Chudnovsky, N. Robertson, P. Seymour and R. Thomas, *The strong perfect graph theorem*
(4.7)][chudnovsky2006strong]. -/
theorem HasBalancedSkewPartition.of_even_kernel [Finite V] (hG : IsBerge G) {A₁ A₂ C₁ C₂ W : Set V}
    (h : SkewPartition G A₁ A₂ C₁ C₂) (sub : W ⊆ C₁) (conn : ((Gᶜ).induce W).Preconnected)
    (miss : (∀ a ∈ A₁, ¬CompleteTo G W a) ∨ ∀ a ∈ A₂, ¬CompleteTo G W a)
    (paths : ∀ u ∈ W, ∀ v ∈ W, Gᶜ.Adj u v → (∃ a ∈ A₁, G.Adj u a) → (∃ a ∈ A₁, G.Adj v a) →
      ∃ (w : ℕ → V) (L : ℕ), InducedSeq G w L ∧ 2 ≤ L ∧ Even L ∧ w 0 = u ∧ w L = v ∧
        ∀ i, 0 < i → i < L → w i ∈ A₁)
    (antipaths : ∀ u ∈ A₁, ∀ v ∈ A₁, G.Adj u v → (∃ x ∈ W, Gᶜ.Adj u x) → (∃ x ∈ W, Gᶜ.Adj v x) →
      ∃ (w : ℕ → V) (L : ℕ), InducedSeq Gᶜ w L ∧ 2 ≤ L ∧ Even L ∧ w 0 = u ∧ w L = v ∧
        ∀ i, 0 < i → i < L → w i ∈ W) : HasBalancedSkewPartition G := by
  by_contra no
  have b : BalancedPair G A₁ W := by
    refine ⟨fun w L hw two x y mid => ?_, fun w L hw two x y mid => ?_⟩
    · by_contra odd
      rw [Nat.not_even_iff_odd] at odd
      have t := hw 0 L (by omega) le_rfl
      have e : G.Adj (w L) (w (L - 1)) := by
        have := (hw.adj_succ (i := L - 1) (by omega)).symm
        rwa [show L - 1 + 1 = L by omega] at this
      obtain ⟨q, m, hq, m2, em, q0, qm, inq⟩ := paths _ x _ y
        ⟨t.1, fun e => by have := t.2.mp e; omega⟩
        ⟨w 1, mid 1 (by omega) (by omega), hw.adj_succ (by omega)⟩
        ⟨w (L - 1), mid _ (by omega) (by omega), e⟩
      exact no (HasBalancedSkewPartition.of_two_paths hG h hw hq two m2 q0.symm qm.symm
          (Or.inl (sub x))
        (Or.inl (sub y)) (fun i i0 iL => Or.inl (mid i i0 iL)) (fun i i0 im => Or.inl (inq i i0 im))
        (odd.add_even em))
    · by_contra odd
      rw [Nat.not_even_iff_odd] at odd
      have t := hw 0 L (by omega) le_rfl
      have e : Gᶜ.Adj (w L) (w (L - 1)) := by
        have := (hw.adj_succ (i := L - 1) (by omega)).symm
        rwa [show L - 1 + 1 = L by omega] at this
      have f : G.Adj (w 0) (w L) := by
        by_contra r
        have := t.2.mp ⟨t.1, r⟩
        omega
      obtain ⟨q, m, hq, m2, em, q0, qm, inq⟩ := antipaths _ x _ y f
        ⟨w 1, mid 1 (by omega) (by omega), hw.adj_succ (by omega)⟩
        ⟨w (L - 1), mid _ (by omega) (by omega), e⟩
      exact no (HasBalancedSkewPartition.of_two_antipaths hG h hw hq two m2 q0.symm qm.symm
          (Or.inl x) (Or.inl y)
        (fun i i0 iL => Or.inl (sub (mid i i0 iL))) (fun i i0 im => Or.inl (sub (inq i i0 im)))
        (odd.add_even em))
  rcases miss with miss | miss
  · exact no (HasBalancedSkewPartition.of_kernel hG h sub conn miss (Or.inl b))
  · exact no (HasBalancedSkewPartition.of_kernel hG h.swap sub conn miss (Or.inr b))

end SimpleGraph.Berge
