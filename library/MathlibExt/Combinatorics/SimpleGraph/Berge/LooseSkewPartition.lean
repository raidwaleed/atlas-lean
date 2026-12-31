/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.Berge.SkewPartition
import MathlibExt.Combinatorics.SimpleGraph.EdgeBoundary

/-! # Loose skew partitions of Berge graphs

A skew partition splits the vertices of a graph into a set `A` whose induced subgraph is
disconnected and a set `B` whose induced subgraph is disconnected in the complement. It is balanced
if induced paths through `A` between nonadjacent vertices of `B` have even length, and the same
holds in the complement with the roles of `A` and `B` exchanged. It is loose if some vertex of `B`
has no neighbour in one of the components of `A`, or if a vertex of `A` is adjacent to all vertices
of a component of the graph that `B` induces in the complement.

This file defines the three notions and proves that a finite Berge graph with a loose skew partition
also has a balanced one.

## References

* [M. Chudnovsky, N. Robertson, P. Seymour and R. Thomas, *The strong perfect graph theorem*
  (Section 4)][chudnovsky2006strong]
-/

@[expose] public section

namespace SimpleGraph

open Berge Berge.Internal

variable {V : Type*} {G : SimpleGraph V} {A B : Set V}

/-- **Skew partition.** The sets `A` and `B` split the vertices of `G` between them, `A` induces a
disconnected subgraph of `G`, and `B` induces a disconnected subgraph of the complement. A graph
without vertices counts as connected, so neither set is empty. The structure `SkewPartition`
describes the same situation by four sets, two parts of `A` and two parts of `B`.

Source: [M. Chudnovsky, N. Robertson, P. Seymour and R. Thomas, *The strong perfect graph theorem*
(Section 1, p. 2)][chudnovsky2006strong]. -/
structure IsSkewPartition (G : SimpleGraph V) (A B : Set V) : Prop where
  /-- Every vertex lies in exactly one of the two sets. -/
  isCompl : IsCompl A B
  /-- The first set is disconnected in the graph. -/
  disconnected : ¬(G.induce A).Preconnected
  /-- The second set is disconnected in the complement. -/
  disconnected_compl : ¬(Gᶜ.induce B).Preconnected

/-- **Loose skew partition.** A skew partition `(A, B)` in which a vertex of `B` has no neighbours
in one of the components of `A`, or the neighbours of a vertex of `A` include every vertex of a
component of the graph that `B` induces in the complement.

Source: [M. Chudnovsky, N. Robertson, P. Seymour and R. Thomas, *The strong perfect graph theorem*
(Section 4, p. 12)][chudnovsky2006strong]. -/
structure IsLooseSkewPartition (G : SimpleGraph V) (A B : Set V) : Prop extends
    IsSkewPartition G A B where
  /-- A vertex of `B` has no neighbour in one of the components of `A`, or the neighbours of a
  vertex of `A` include every vertex of a component of `B` in the complement. -/
  loose : (∃ b ∈ B, ∃ K : (G.induce A).ConnectedComponent, ∀ a ∈ K, ¬G.Adj b a) ∨
    ∃ a ∈ A, ∃ K : (Gᶜ.induce B).ConnectedComponent, ∀ b ∈ K, G.Adj a b

/-- **Balanced skew partition.** A skew partition `(A, B)` that satisfies two parity conditions. An
induced path of `G` has even length if its ends are nonadjacent vertices of `B` and all its other
vertices lie in `A`. An induced path of the complement has even length if its ends are vertices of
`A` that are adjacent in `G` and all its other vertices lie in `B`.

Source: [M. Chudnovsky, N. Robertson, P. Seymour and R. Thomas, *The strong perfect graph theorem*
(Section 1, p. 2)][chudnovsky2006strong]. -/
structure IsBalancedSkewPartition (G : SimpleGraph V) (A B : Set V) : Prop extends
    IsSkewPartition G A B where
  /-- Induced paths through `A` between nonadjacent vertices of `B` have even length. -/
  even_path : ∀ (k : ℕ) (p : pathGraph (k + 1) ↪g G), p 0 ∈ B → p (Fin.last k) ∈ B →
    ¬G.Adj (p 0) (p (Fin.last k)) → (∀ i, i ≠ 0 → i ≠ Fin.last k → p i ∈ A) → Even k
  /-- Induced paths of the complement through `B` between vertices of `A` that are adjacent in the
  graph have even length. -/
  even_antipath : ∀ (k : ℕ) (q : pathGraph (k + 1) ↪g Gᶜ), q 0 ∈ A → q (Fin.last k) ∈ A →
    G.Adj (q 0) (q (Fin.last k)) → (∀ i, i ≠ 0 → i ≠ Fin.last k → q i ∈ B) → Even k

/-- A component of a disconnected set splits the set into two parts without an edge between them. -/
private theorem exists_split {H : SimpleGraph V} {S : Set V} (h : ¬(H.induce S).Preconnected)
    (K : (H.induce S).ConnectedComponent) :
    ∃ S₁ S₂ : Set V, S₁.Nonempty ∧ S₂.Nonempty ∧ Disjoint S₁ S₂ ∧ S₁ ∪ S₂ = S ∧
      (∀ x ∈ S₁, ∀ y ∈ S₂, ¬H.Adj x y) ∧ ∀ x ∈ S₁, ∃ hx : x ∈ S, (⟨x, hx⟩ : S) ∈ K := by
  refine ⟨{x | ∃ hx : x ∈ S, (⟨x, hx⟩ : S) ∈ K}, {x | ∃ hx : x ∈ S, (⟨x, hx⟩ : S) ∉ K},
    ?_, ?_, ?_, ?_, ?_, fun x hx => hx⟩
  · obtain ⟨x, hx⟩ := K.nonempty_supp
    exact ⟨x, x.2, hx⟩
  · by_contra none
    have all (x : S) : x ∈ K := by
      by_contra k
      exact none ⟨x, x.2, k⟩
    exact h fun x y => ConnectedComponent.exact
      (((K.mem_supp_iff x).mp (all x)).trans ((K.mem_supp_iff y).mp (all y)).symm)
  · exact Set.disjoint_left.mpr fun x ⟨_, a⟩ ⟨_, b⟩ => b a
  · ext x
    refine ⟨fun hx => hx.elim (fun a => a.1) fun a => a.1, fun hx => ?_⟩
    by_cases k : (⟨x, hx⟩ : S) ∈ K
    exacts [Or.inl ⟨hx, k⟩, Or.inr ⟨hx, k⟩]
  · rintro x ⟨hx, k⟩ y ⟨hy, n⟩ e
    exact n (K.mem_supp_of_adj_mem_supp k (induce_adj.mpr e))

/-- Two nonempty disjoint sets without an edge between them have a disconnected union. -/
private theorem not_preconnected_union {H : SimpleGraph V} {S T : Set V} (hS : S.Nonempty)
    (hT : T.Nonempty) (dis : Disjoint S T) (no : ∀ x ∈ S, ∀ y ∈ T, ¬H.Adj x y) :
    ¬(H.induce (S ∪ T)).Preconnected := by
  intro c
  obtain ⟨s, hs⟩ := hS
  obtain ⟨t, ht⟩ := hT
  obtain ⟨x, hx, y, hy, e⟩ := c.exists_adj_of_mem_of_notMem (s := {x | x.1 ∈ S})
    (u := ⟨s, Or.inl hs⟩) (v := ⟨t, Or.inr ht⟩) hs (Set.disjoint_right.mp dis ht)
  exact no x hx y (y.2.resolve_left hy) (induce_adj.mp e)

/-- A disconnected graph has a component. -/
private theorem nonempty_component {W : Type*} {H : SimpleGraph W} (h : ¬H.Preconnected) :
    Nonempty H.ConnectedComponent := by
  by_contra none
  exact h fun x => (none ⟨H.connectedComponentMk x⟩).elim

/-- A component of each side names the four parts of a skew partition. -/
private theorem IsSkewPartition.exists_parts (h : IsSkewPartition G A B)
    (K : (G.induce A).ConnectedComponent) (J : (Gᶜ.induce B).ConnectedComponent) :
    ∃ A₁ A₂ B₁ B₂, SkewPartition G A₁ A₂ B₁ B₂ ∧ A₁ ∪ A₂ = A ∧ B₁ ∪ B₂ = B ∧
      (∀ x ∈ A₁, ∃ hx : x ∈ A, (⟨x, hx⟩ : A) ∈ K) ∧
      ∀ x ∈ B₁, ∃ hx : x ∈ B, (⟨x, hx⟩ : B) ∈ J := by
  obtain ⟨A₁, A₂, a₁, a₂, dA, eA, far, inK⟩ := exists_split h.disconnected K
  obtain ⟨B₁, B₂, b₁, b₂, dB, eB, near, inJ⟩ := exists_split h.disconnected_compl J
  have dis := Set.disjoint_left.mp h.isCompl.disjoint
  refine ⟨A₁, A₂, B₁, B₂, ⟨a₁, a₂, b₁, b₂, fun x => ?_, dA, ?_, ?_, far, fun x hx y hy => ?_⟩,
    eA, eB, inK, inJ⟩
  · have : x ∈ A ⊔ B := by rw [h.isCompl.sup_eq_top]; trivial
    rw [← eA, ← eB] at this
    exact or_assoc.mp this
  · exact Set.disjoint_left.mpr fun x hx k => dis (eA ▸ Or.inl hx) (eB ▸ k)
  · exact Set.disjoint_left.mpr fun x hx k => dis (eA ▸ Or.inr hx) (eB ▸ k)
  · by_contra n
    exact near x hx y hy ⟨fun e => Set.disjoint_left.mp dB hx (by rw [e]; exact hy), n⟩

/-- An induced path with at least two edges has nonadjacent ends. -/
private theorem ends_nonadj {H : SimpleGraph V} {k : ℕ} (two : 2 ≤ k)
    (p : pathGraph (k + 1) ↪g H) : ¬H.Adj (p 0) (p (Fin.last k)) := fun e => by
  have := pathGraph_adj.mp (p.map_adj_iff.mp e)
  simp only [Fin.val_zero, Fin.val_last] at this
  omega

/-- An induced path with nonadjacent ends has even length if this holds from length two on. -/
private theorem even_of_nonadj {H : SimpleGraph V} {k : ℕ} (p : pathGraph (k + 1) ↪g H)
    (n : ¬H.Adj (p 0) (p (Fin.last k))) (h : 2 ≤ k → Even k) : Even k := by
  rcases k with _ | _ | k
  · exact Even.zero
  · exact (n (p.map_adj_iff.mpr (pathGraph_adj.mpr (Or.inl rfl)))).elim
  · exact h (by omega)

/-- The property `HasBalancedSkewPartition`, which speaks of four sets, says that the graph has a
balanced skew partition. -/
theorem Berge.skewBal_iff : HasBalancedSkewPartition G ↔ ∃ A B, IsBalancedSkewPartition G A B := by
  constructor
  · rintro ⟨A₁, A₂, B₁, B₂, p, b⟩
    obtain ⟨even, even'⟩ := balancedPair_iff.mp b
    have dB : Disjoint B₁ B₂ := Set.disjoint_left.mpr fun x hx hy => (p.join x hx x hy).ne rfl
    refine ⟨A₁ ∪ A₂, B₁ ∪ B₂, ⟨⟨Set.disjoint_union_left.mpr ⟨p.off₁, p.off₂⟩, ?_⟩,
      not_preconnected_union p.left p.right p.apart p.miss,
      not_preconnected_union p.first p.second dB fun x hx y hy e => e.2 (p.join x hx y hy)⟩,
      fun k f first last n mid => ?_, fun k f first last e mid => ?_⟩
    · exact codisjoint_iff.mpr (Set.eq_univ_of_forall fun x => or_assoc.mpr (p.cover x))
    · exact even_of_nonadj f n fun two => even k f two first last fun i i0 ik =>
        mid i (fun e => by simp [e] at i0) fun e => by simp [e] at ik
    · exact even_of_nonadj f (fun a => a.2 e) fun two => even' k f two first last fun i i0 ik =>
        mid i (fun e => by simp [e] at i0) fun e => by simp [e] at ik
  · rintro ⟨A, B, h⟩
    obtain ⟨K⟩ := nonempty_component h.disconnected
    obtain ⟨J⟩ := nonempty_component h.disconnected_compl
    obtain ⟨A₁, A₂, B₁, B₂, p, rfl, rfl, -, -⟩ := h.exists_parts K J
    refine ⟨A₁, A₂, B₁, B₂, p, balancedPair_iff.mpr
      ⟨fun k f two first last mid => ?_, fun k f two first last mid => ?_⟩⟩
    · exact h.even_path k f first last (ends_nonadj two f) fun i i0 ik =>
        mid i (Nat.pos_of_ne_zero fun e => i0 (Fin.ext e))
          (lt_of_le_of_ne (Nat.lt_succ_iff.mp i.2) fun e => ik (Fin.ext e))
    · have ne : f 0 ≠ f (Fin.last k) := fun e => by
        have := congrArg Fin.val (f.injective e)
        simp only [Fin.val_zero, Fin.val_last] at this
        omega
      exact h.even_antipath k f first last
        (not_not.mp fun n => ends_nonadj two f ⟨ne, n⟩) fun i i0 ik =>
        mid i (Nat.pos_of_ne_zero fun e => i0 (Fin.ext e))
          (lt_of_le_of_ne (Nat.lt_succ_iff.mp i.2) fun e => ik (Fin.ext e))

/-- **Loose skew partitions.** A finite Berge graph with a loose skew partition also has a balanced
skew partition. The balanced one need not be the given one.

Source: [M. Chudnovsky, N. Robertson, P. Seymour and R. Thomas, *The strong perfect graph theorem*
(4.2, p. 12)][chudnovsky2006strong]. -/
theorem IsLooseSkewPartition.exists_isBalancedSkewPartition [Finite V]
    (h : IsLooseSkewPartition G A B) (hG : IsBerge G) :
    ∃ A' B', IsBalancedSkewPartition G A' B' := by
  rw [← skewBal_iff]
  rcases h.loose with ⟨b, hb, K, far⟩ | ⟨a, ha, J, full⟩
  · obtain ⟨J⟩ := nonempty_component h.disconnected_compl
    obtain ⟨A₁, A₂, B₁, B₂, p, -, eB, inK, -⟩ := h.exists_parts K J
    refine HasBalancedSkewPartition.of_loose hG p (b := b) (by rw [eB]; exact hb) fun x hx e => ?_
    obtain ⟨hx', k⟩ := inK x hx
    exact far _ k e.symm
  · obtain ⟨K⟩ := nonempty_component h.disconnected
    obtain ⟨A₁, A₂, B₁, B₂, p, eA, -, -, inJ⟩ := h.exists_parts K J
    refine HasBalancedSkewPartition.of_loose_compl hG p (a := a) (by rw [eA]; exact ha) fun x hx =>
        ?_
    obtain ⟨hx', k⟩ := inJ x hx
    exact (full _ k).symm

end SimpleGraph
