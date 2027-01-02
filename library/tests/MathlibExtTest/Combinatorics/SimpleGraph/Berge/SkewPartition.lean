/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SimpleGraph.Berge.LooseSkewPartition

/-! # Tests for skew partitions, loose ones and balanced ones -/

namespace MathlibExtTest.BergeSkewPartition

open SimpleGraph SimpleGraph.Berge SimpleGraph.Berge.Internal

/-! ### Graphs without a skew partition, and the complement -/

section General

variable {V : Type*} {G : SimpleGraph V}

-- Neither side of a skew partition is empty.
example (B : Set V) : ¬IsSkewPartition G ∅ B := fun h =>
  h.disconnected fun x => (Set.notMem_empty _ x.2).elim

example (A : Set V) : ¬IsSkewPartition G A ∅ := fun h =>
  h.disconnected_compl fun x => (Set.notMem_empty _ x.2).elim

private theorem preconnected_top (A : Set V) : ((⊤ : SimpleGraph V).induce A).Preconnected := by
  intro x y
  by_cases e : x = y
  · subst e
    exact .refl _
  · have edge : ((⊤ : SimpleGraph V).induce A).Adj x y :=
      induce_adj.mpr ((top_adj _ _).mpr fun k => e (Subtype.ext k))
    exact edge.reachable

-- Complete graphs have no skew partition, and neither have graphs without edges.
example (A B : Set V) : ¬IsSkewPartition (⊤ : SimpleGraph V) A B := fun h =>
  h.disconnected (preconnected_top A)

example (A B : Set V) : ¬IsSkewPartition (⊥ : SimpleGraph V) A B := fun h =>
  h.disconnected_compl (by rw [compl_bot]; exact preconnected_top B)

-- In the complement the two sides change places.
example {A B : Set V} (h : IsSkewPartition G A B) : IsSkewPartition Gᶜ B A :=
  ⟨h.isCompl.symm, h.disconnected_compl, by rw [compl_compl]; exact h.disconnected⟩

/-- A set is disconnected if no edge leads from some of its vertices to the others. -/
private theorem not_preconnected {H : SimpleGraph V} {S : Set V} (T : Set V) {a b : V} (ha : a ∈ S)
    (hb : b ∈ S) (aT : a ∈ T) (bT : b ∉ T) (no : ∀ x ∈ S, ∀ y ∈ S, x ∈ T → y ∉ T → ¬H.Adj x y) :
    ¬(H.induce S).Preconnected := fun h => by
  obtain ⟨p⟩ := h ⟨a, ha⟩ ⟨b, hb⟩
  obtain ⟨d, -, h₁, h₂⟩ := p.exists_boundary_dart {x | x.1 ∈ T} aT bT
  exact no _ d.fst.2 _ d.snd.2 h₁ h₂ (induce_adj.mp d.adj)

/-- A component stays inside a set that contains one of its vertices and that no edge leaves. -/
private theorem mem_of_mem_component {H : SimpleGraph V} {S : Set V} (T : Set V) {x y : S}
    (hx : x.1 ∈ T) (no : ∀ a ∈ S, ∀ b ∈ S, a ∈ T → b ∉ T → ¬H.Adj a b)
    (hy : y ∈ (H.induce S).connectedComponentMk x) : y.1 ∈ T := by
  by_contra out
  obtain ⟨p⟩ := (ConnectedComponent.exact ((ConnectedComponent.mem_supp_iff _ _).mp hy)).symm
  obtain ⟨d, -, h₁, h₂⟩ := p.exists_boundary_dart {z | z.1 ∈ T} hx out
  exact no _ d.fst.2 _ d.snd.2 h₁ h₂ (induce_adj.mp d.adj)

/-- A graph with at most four vertices has no odd hole and no odd antihole. -/
private theorem isBerge_of_card_le_four [Fintype V] (four : Fintype.card V ≤ 4) :
    G.IsBerge := by
  intro k hk _
  have none (H : SimpleGraph V) : IsEmpty (cycleGraph k ↪g H) := ⟨fun f => by
    have := Fintype.card_le_of_injective f f.injective
    rw [Fintype.card_fin] at this
    omega⟩
  exact ⟨none G, none Gᶜ⟩

end General

/-! ### A path with three edges: loose and balanced -/

-- On the path `0 1 2 3` take the two ends on one side and the two inner vertices on the other.
private theorem path_isSkewPartition : IsSkewPartition (pathGraph 4) {0, 3} {0, 3}ᶜ where
  isCompl := isCompl_compl
  disconnected := by
    have far : ∀ x y : Fin 4, x = 0 → y = 0 ∨ y = 3 →
        ¬(x.val + 1 = y.val ∨ y.val + 1 = x.val) := by decide
    refine not_preconnected (T := {0}) (a := 0) (b := 3) (Or.inl rfl) (Or.inr rfl) rfl ?_ ?_
    · exact (by decide : (3 : Fin 4) ≠ 0)
    · exact fun x _ y hy hT _ e => far x y hT hy (pathGraph_adj.mp e)
  disconnected_compl := by
    have near : ∀ x y : Fin 4, ¬(x = 0 ∨ x = 3) → ¬(y = 0 ∨ y = 3) → x = 1 → y ≠ 1 →
        x.val + 1 = y.val ∨ y.val + 1 = x.val := by decide
    refine not_preconnected (T := {1}) (a := 1) (b := 2) ?_ ?_ rfl ?_ ?_
    · exact (by decide : ¬((1 : Fin 4) = 0 ∨ (1 : Fin 4) = 3))
    · exact (by decide : ¬((2 : Fin 4) = 0 ∨ (2 : Fin 4) = 3))
    · exact (by decide : (2 : Fin 4) ≠ 1)
    · exact fun x hx y hy hT nT e => e.2 (pathGraph_adj.mpr (near x y hx hy hT nT))

-- The vertex `1` has no neighbour in the component of `3`.
private theorem path_isLooseSkewPartition :
    IsLooseSkewPartition (pathGraph 4) {0, 3} {0, 3}ᶜ where
  toIsSkewPartition := path_isSkewPartition
  loose := by
    have far : ∀ x y : Fin 4, x = 3 → y = 0 ∨ y = 3 →
        ¬(x.val + 1 = y.val ∨ y.val + 1 = x.val) := by decide
    let c : ({0, 3} : Set (Fin 4)) := ⟨3, Or.inr rfl⟩
    refine Or.inl ⟨1, (by decide : ¬((1 : Fin 4) = 0 ∨ (1 : Fin 4) = 3)),
      ((pathGraph 4).induce {0, 3}).connectedComponentMk c, fun a ha e => ?_⟩
    have last : a.1 = 3 := mem_of_mem_component (x := c) {3} rfl
      (fun x _ y hy hT _ e => far x y hT hy (pathGraph_adj.mp e)) ha
    rw [last] at e
    exact absurd (pathGraph_adj.mp e) (by decide)

-- Two nonadjacent vertices of `{1, 2}` are equal, and `0` and `3` are not adjacent.
example : IsBalancedSkewPartition (pathGraph 4) {0, 3} {0, 3}ᶜ where
  toIsSkewPartition := path_isSkewPartition
  even_path k p first last no _ := by
    have same : ∀ x y : Fin 4, ¬(x = 0 ∨ x = 3) → ¬(y = 0 ∨ y = 3) →
        ¬(x.val + 1 = y.val ∨ y.val + 1 = x.val) → x = y := by decide
    have e := congrArg Fin.val
      (p.injective (same _ _ first last fun h => no (pathGraph_adj.mpr h)))
    simp only [Fin.val_zero, Fin.val_last] at e
    rw [← e]
    exact Even.zero
  even_antipath k q first last e _ := by
    have far : ∀ x y : Fin 4, x = 0 ∨ x = 3 → y = 0 ∨ y = 3 →
        ¬(x.val + 1 = y.val ∨ y.val + 1 = x.val) := by decide
    exact (far _ _ first last (pathGraph_adj.mp e)).elim

-- The theorem on loose skew partitions applies.
example : ∃ A B, IsBalancedSkewPartition (pathGraph 4) A B :=
  path_isLooseSkewPartition.exists_isBalancedSkewPartition (isBerge_of_card_le_four (by simp))

/-! ### A graph with six vertices: loose, but not balanced -/

/-- The cycle `1 2 3 4`, a vertex `0` that sees `1` and `4`, and a vertex `5` without neighbours. -/
private def house : SimpleGraph (Fin 6) := fromRel fun i j =>
  (i.val + 1 = j.val ∧ j.val ≤ 4) ∨ (i.val ≤ 1 ∧ j.val = 4)

private instance house_decidable : DecidableRel house.Adj := by unfold house; infer_instance

-- One side consists of `1`, `2` and `5`, the other one of `0`, `3` and `4`.
example : IsLooseSkewPartition house {1, 2, 5} {1, 2, 5}ᶜ where
  isCompl := isCompl_compl
  disconnected := by
    have far : ∀ x y : Fin 6, x = 5 → y ≠ 5 → ¬house.Adj x y := by decide
    refine not_preconnected (T := {5}) (a := 5) (b := 1) (Or.inr (Or.inr rfl)) (Or.inl rfl) rfl
      ?_ ?_
    · exact (by decide : (1 : Fin 6) ≠ 5)
    · exact fun x _ y _ hT nT => far x y hT nT
  disconnected_compl := by
    have near : ∀ x y : Fin 6, ¬(x = 1 ∨ x = 2 ∨ x = 5) → ¬(y = 1 ∨ y = 2 ∨ y = 5) → x = 4 →
        y ≠ 4 → house.Adj x y := by decide
    refine not_preconnected (T := {4}) (a := 4) (b := 0) ?_ ?_ rfl ?_ ?_
    · exact (by decide : ¬((4 : Fin 6) = 1 ∨ (4 : Fin 6) = 2 ∨ (4 : Fin 6) = 5))
    · exact (by decide : ¬((0 : Fin 6) = 1 ∨ (0 : Fin 6) = 2 ∨ (0 : Fin 6) = 5))
    · exact (by decide : (0 : Fin 6) ≠ 4)
    · exact fun x hx y hy hT nT e => e.2 (near x y hx hy hT nT)
  loose := by
    have far : ∀ x y : Fin 6, x = 5 → y ≠ 5 → ¬house.Adj x y := by decide
    let c : ({1, 2, 5} : Set (Fin 6)) := ⟨5, Or.inr (Or.inr rfl)⟩
    refine Or.inl ⟨4, (by decide : ¬((4 : Fin 6) = 1 ∨ (4 : Fin 6) = 2 ∨ (4 : Fin 6) = 5)),
      (house.induce {1, 2, 5}).connectedComponentMk c, fun a ha e => ?_⟩
    have last : a.1 = 5 := mem_of_mem_component (x := c) {5} rfl
      (fun x _ y _ hT nT => far x y hT nT) ha
    rw [last] at e
    exact absurd e (by decide)

/-- The first four vertices. -/
private def low (i : Fin 4) : Fin 6 := ⟨i.val, by omega⟩

-- The induced path `0 1 2 3` has three edges, its ends on the second side and its other vertices
-- on the first one.
example : ¬IsBalancedSkewPartition house {1, 2, 5} {1, 2, 5}ᶜ := fun h => by
  have inj : ∀ a b : Fin 4, low a = low b → a = b := by decide
  have adj : ∀ a b : Fin 4,
      house.Adj (low a) (low b) ↔ a.val + 1 = b.val ∨ b.val + 1 = a.val := by decide
  have mid : ∀ i : Fin 4, i ≠ 0 → i ≠ Fin.last 3 → low i = 1 ∨ low i = 2 ∨ low i = 5 := by decide
  have ends : ∀ i : Fin 4, i = 0 ∨ i = Fin.last 3 → ¬(low i = 1 ∨ low i = 2 ∨ low i = 5) := by
    decide
  have odd : Even 3 := h.even_path 3
    ⟨⟨low, fun a b => inj a b⟩, fun {a b} => (adj a b).trans pathGraph_adj.symm⟩
    (ends 0 (Or.inl rfl)) (ends (Fin.last 3) (Or.inr rfl))
    (by decide : ¬house.Adj (low 0) (low (Fin.last 3))) mid
  exact absurd odd (by decide)

/-! ### A graph with eight vertices: not loose -/

/-- The two edges `0 1` and `2 3`, the four-cycle `4 6 5 7`, and an edge from a vertex below `4` to
a vertex from `4` on if both are even or both are odd. -/
private def eight : SimpleGraph (Fin 8) := fromRel fun i j =>
  (i.val < 4 ∧ j.val < 4 ∧ i.val / 2 = j.val / 2) ∨
    (4 ≤ i.val ∧ 4 ≤ j.val ∧ i.val / 2 ≠ j.val / 2) ∨
    (i.val < 4 ∧ 4 ≤ j.val ∧ i.val % 2 = j.val % 2)

private instance eight_decidable : DecidableRel eight.Adj := by unfold eight; infer_instance

-- The two halves form a skew partition.
example : IsSkewPartition eight {x | x.val < 4} {x | x.val < 4}ᶜ where
  isCompl := isCompl_compl
  disconnected := by
    have far : ∀ x y : Fin 8, x.val < 4 → y.val < 4 → x.val < 2 → ¬y.val < 2 → ¬eight.Adj x y := by
      decide +kernel
    refine not_preconnected (T := {x | x.val < 2}) (a := 0) (b := 2) ?_ ?_ ?_ ?_ ?_
    · exact (by decide : (0 : Fin 8).val < 4)
    · exact (by decide : (2 : Fin 8).val < 4)
    · exact (by decide : (0 : Fin 8).val < 2)
    · exact (by decide : ¬(2 : Fin 8).val < 2)
    · exact fun x hx y hy hT nT => far x y hx hy hT nT
  disconnected_compl := by
    have near : ∀ x y : Fin 8, ¬x.val < 4 → ¬y.val < 4 → x.val < 6 → ¬y.val < 6 →
        eight.Adj x y := by decide +kernel
    refine not_preconnected (T := {x | x.val < 6}) (a := 4) (b := 6) ?_ ?_ ?_ ?_ ?_
    · exact (by decide : ¬(4 : Fin 8).val < 4)
    · exact (by decide : ¬(6 : Fin 8).val < 4)
    · exact (by decide : (4 : Fin 8).val < 6)
    · exact (by decide : ¬(6 : Fin 8).val < 6)
    · exact fun x hx y hy hT nT e => e.2 (near x y hx hy hT nT)

-- It is not loose: every vertex of the second half sees one end of each of the two edges, and every
-- vertex of the first half misses one of `4` and `5` and one of `6` and `7`.
example : ¬IsLooseSkewPartition eight {x | x.val < 4} {x | x.val < 4}ᶜ := fun h => by
  rcases h.loose with ⟨b, hb, K, no⟩ | ⟨a, ha, K, all⟩
  · obtain ⟨x, hx⟩ := K.nonempty_supp
    have sees : ∀ b x : Fin 8, ¬b.val < 4 → x.val < 4 →
        eight.Adj b x ∨ ∃ y : Fin 8, y.val < 4 ∧ eight.Adj x y ∧ eight.Adj b y := by decide +kernel
    rcases sees b x hb x.2 with e | ⟨y, hy, e, e'⟩
    · exact no x hx e
    · exact no ⟨y, hy⟩ (K.mem_supp_of_adj_mem_supp hx (induce_adj.mpr e)) e'
  · obtain ⟨x, hx⟩ := K.nonempty_supp
    have misses : ∀ a x : Fin 8, a.val < 4 → ¬x.val < 4 →
        ¬eight.Adj a x ∨ ∃ y : Fin 8, ¬y.val < 4 ∧ (x ≠ y ∧ ¬eight.Adj x y) ∧ ¬eight.Adj a y := by
      decide +kernel
    rcases misses a x ha x.2 with n | ⟨y, hy, e, n⟩
    · exact n (all x hx)
    · exact n (all ⟨y, hy⟩ (K.mem_supp_of_adj_mem_supp hx (induce_adj.mpr e)))

end MathlibExtTest.BergeSkewPartition
