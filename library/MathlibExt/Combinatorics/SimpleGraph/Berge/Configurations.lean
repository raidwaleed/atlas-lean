/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.Berge.InducedSeq

/-! # Configurations excluded one after the other in a Berge graph

The strong perfect graph theorem is proved by excluding certain configurations one after the other,
in a Berge graph and in its complement. This file defines the following ones: the line graphs of
bipartite subdivisions of `K₄` (`HasTetraLine`, and `HasProperTetraLine` for those that the first
reference calls nondegenerate), long prisms, double diamonds, odd wheels, and the line graph of
`K₃,₃` minus an edge, which is a three by three rook without a corner. Even prisms and the whole
rook are defined in later files.

For the theorem of Chudnovsky and Seymour on even pairs we exclude just long prisms, double diamonds
and odd wheels, in the graph and in its complement. These are the three exclusions in the definition
of `Impoverished`. The remaining two line graph exclusions follow from them.

## References

* [M. Chudnovsky, N. Robertson, P. Seymour and R. Thomas, *The strong perfect graph theorem* (§§1,
  4, 5 and 16)][chudnovsky2006strong]
* M. Chudnovsky and P. Seymour, *Even pairs in Berge graphs*, §1 (2009; numbering of the revision of
  27 April 2007)
-/

@[expose] public section

namespace SimpleGraph.Berge

open SimpleGraph.Berge.Internal

variable {V : Type*}

/-- **Long prism.** Three disjoint induced paths of positive length, at least one with two or
more edges. The only edges between paths form a triangle on the first ends and another on the
last ends. -/
def HasLongPrism (G : SimpleGraph V) : Prop :=
  ∃ (d : Fin 3 → ℕ) (w : Fin 3 → ℕ → V), (∀ i, 0 < d i) ∧ (∃ i, 2 ≤ d i) ∧
    (∀ i, InducedSeq G (w i) (d i)) ∧
    ∀ i j, i ≠ j → ∀ s ≤ d i, ∀ t ≤ d j, w i s ≠ w j t ∧
      (G.Adj (w i s) (w j t) ↔ s = 0 ∧ t = 0 ∨ s = d i ∧ t = d j)

/-- **Double diamond.** Each half is a four-clique minus an edge. The only edges between halves
match corresponding vertices, including the two pairs of endpoints of the deleted edges. -/
def HasDoubleDiamond (G : SimpleGraph V) : Prop :=
  ∃ w : Bool × Fin 4 ↪ V, ∀ i j : Bool × Fin 4, G.Adj (w i) (w j) ↔
    i.1 = j.1 ∧ i.2 ≠ j.2 ∧ (i.2.val < 2 ∨ j.2.val < 2) ∨ i.1 ≠ j.1 ∧ i.2 = j.2

/-- Renames the vertices of a double diamond such that adjacent and nonadjacent pairs are
exchanged. -/
private def turn (x : Bool × Fin 4) : Bool × Fin 4 :=
  cond x.1 (decide (x.2 < 2), 3 - x.2) (decide (2 ≤ x.2), x.2 + 2)

/- The complement of a double diamond is a double diamond. So a graph contains one exactly when its
complement does. -/
theorem HasDoubleDiamond.compl {G : SimpleGraph V} (h : HasDoubleDiamond G) :
    HasDoubleDiamond Gᶜ := by
  obtain ⟨w, hw⟩ := h
  have inj : Function.Injective turn := by decide
  have key : ∀ i j : Bool × Fin 4, (turn i ≠ turn j ∧
      ¬((turn i).1 = (turn j).1 ∧ (turn i).2 ≠ (turn j).2 ∧
        ((turn i).2.val < 2 ∨ (turn j).2.val < 2) ∨
          (turn i).1 ≠ (turn j).1 ∧ (turn i).2 = (turn j).2)) ↔
      i.1 = j.1 ∧ i.2 ≠ j.2 ∧ (i.2.val < 2 ∨ j.2.val < 2) ∨ i.1 ≠ j.1 ∧ i.2 = j.2 := by decide
  refine ⟨⟨fun i => w (turn i), w.injective.comp inj⟩, fun i j => ?_⟩
  rw [← key i j, compl_adj]
  exact and_congr w.injective.ne_iff (not_congr (hw _ _))

/- **Rook without a corner.** In an induced copy of the board on cells `0` through `7`,
distinct cells are adjacent precisely when their row indices `i / 3` or their column indices
`i % 3` agree. -/
def Internal.HasRookCorner (G : SimpleGraph V) : Prop :=
  ∃ w : Fin 8 ↪ V, ∀ i j : Fin 8,
    G.Adj (w i) (w j) ↔ i ≠ j ∧ (i.val / 3 = j.val / 3 ∨ i.val % 3 = j.val % 3)

/-- The pairs `(i, j)` with `i < j`, naming the six edges of the complete graph on four vertices. -/
abbrev Branch := {e : Fin 4 × Fin 4 // e.1 < e.2}

/-- With `d e` edges on branch `e`, its edge number `i` has the corner `v` of the four as an end. -/
def Branch.AtCorner (d : Branch → ℕ) (e : Branch) (i : ℕ) (v : Fin 4) : Prop :=
  i = 0 ∧ v = e.val.1 ∨ i + 1 = d e ∧ v = e.val.2

/-- Replace every edge `e` of the complete graph on four vertices by a path with `d e ≥ 1` edges, so
that a bipartite graph arises; `side` colours its four corners. The vertices `w e i` with `i < d e`
stand for its edges and form its line graph inside `G`. -/
def TetraLine (G : SimpleGraph V) (d : Branch → ℕ) (w : Branch → ℕ → V) : Prop :=
  (∃ side : Fin 4 → Bool, ∀ e, 0 < d e ∧ (Odd (d e) ↔ side e.val.1 ≠ side e.val.2)) ∧
    ∀ e i, i < d e → ∀ f j, j < d f → (w e i = w f j ↔ e = f ∧ i = j) ∧
      (G.Adj (w e i) (w f j) ↔ e = f ∧ (i + 1 = j ∨ j + 1 = i) ∨
        e ≠ f ∧ ∃ v, Branch.AtCorner d e i v ∧ Branch.AtCorner d f j v)

/-- **Line graph of a subdivided tetrahedron.** Some bipartite subdivision of the complete graph on
four vertices has its line graph induced in `G`. -/
def HasTetraLine (G : SimpleGraph V) : Prop := ∃ d w, TetraLine G d w

/-- Two branches have a corner in common. -/
def Branch.Meet (e f : Branch) : Prop :=
  e.val.1 = f.val.1 ∨ e.val.1 = f.val.2 ∨ e.val.2 = f.val.1 ∨ e.val.2 = f.val.2

/-- **Nondegenerate line graph of a subdivided tetrahedron.** The graph contains a `TetraLine` in
which every branch has a common corner with another branch of length at least two. Equivalently,
every cycle through all four corners has a branch of length at least two. -/
def HasProperTetraLine (G : SimpleGraph V) : Prop :=
  ∃ d w, TetraLine G d w ∧ ∀ e : Branch, ∃ f : Branch, f ≠ e ∧ Branch.Meet e f ∧ 2 ≤ d f

/- A nondegenerate appearance is an appearance. -/
theorem HasProperTetraLine.tetraLine {G : SimpleGraph V} (h : HasProperTetraLine G) :
    HasTetraLine G := by
  obtain ⟨d, w, t, -⟩ := h
  exact ⟨d, w, t⟩

/-- **Odd wheel.** A hole of length at least six has a nonempty hub disjoint from the rim and
connected in the complement. At least three rim vertices are complete to the hub. A run of complete
vertices spans an odd number of edges, flanked by two distinct noncomplete vertices. The flanks are
not required to be nonadjacent. Section 16 of *The strong perfect graph theorem* also asks for two
disjoint complete edges; in a finite Berge graph they follow by parity. -/
def HasOddWheel (G : SimpleGraph V) : Prop :=
  ∃ (n : ℕ) (c : ℕ → V) (T : Set V) (k : ℕ), InducedHole G c n ∧ 6 ≤ n ∧ T.Nonempty ∧
    ((Gᶜ).induce T).Preconnected ∧ (∀ i, c i ∉ T) ∧ Odd k ∧ k + 2 < n ∧
    ¬CompleteTo G T (c 0) ∧ (∀ i, 1 ≤ i → i ≤ k + 1 → CompleteTo G T (c i)) ∧
    ¬CompleteTo G T (c (k + 2)) ∧ (3 ≤ k ∨ ∃ j, k + 2 < j ∧ j < n ∧ CompleteTo G T (c j))

/-- **Three exclusions for one graph.** The graph contains no long prism, no double diamond and no
odd wheel. There is no condition on its complement. -/
structure Poor (G : SimpleGraph V) : Prop where
  /-- There is no long prism. -/
  prism : ¬HasLongPrism G
  /-- There is no double diamond. -/
  diamond : ¬HasDoubleDiamond G
  /-- There is no odd wheel. -/
  wheel : ¬HasOddWheel G

/-- **Impoverished graph** (Section 1 of the reference). A Berge graph is impoverished when neither
it nor its complement has a long prism, a double diamond or an odd wheel.

Source: M. Chudnovsky and P. Seymour, *Even pairs in Berge graphs*, Section 1 (2009; numbering of
the revision of 27 April 2007). -/
structure Impoverished (G : SimpleGraph V) : Prop where
  /-- The graph is Berge. -/
  berge : IsBerge G
  /-- The three exclusions hold in the graph. -/
  poor : Poor G
  /-- The three exclusions hold in the complement. -/
  poor_compl : Poor Gᶜ

/- The complement of an impoverished graph is impoverished. -/
theorem Impoverished.compl {G : SimpleGraph V} (h : Impoverished G) : Impoverished Gᶜ :=
  ⟨h.berge.compl, h.poor_compl, by rw [compl_compl]; exact h.poor⟩

end SimpleGraph.Berge
