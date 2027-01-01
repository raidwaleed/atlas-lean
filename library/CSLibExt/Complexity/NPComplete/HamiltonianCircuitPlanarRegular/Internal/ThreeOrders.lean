/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.Planarity
import MathlibExt.Combinatorics.SimpleGraph.VisibleOrder
import Mathlib.Data.Fin.VecNotation
import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Planar graphs from three vertex orders

Suppose that the vertices of a finite graph have three orders such that

* of any two different vertices, each is below the other in one of the orders, and
* every vertex other than the two ends of an edge is above both ends in one of them.

Then the graph is planar (`IsThreeOrder.isPlanar`). This follows from the criterion
`SimpleGraph.VisibleOrder.planar`: insert the vertices in the first order, and place `u` to the left
of `v` whenever `u` is below `v` in the second order and above `v` in the third.

`exists_isThreeOrder_of_columns` obtains such orders from a layout, an integer column and an integer
depth for every vertex, with one condition for each edge and each third vertex.

The criterion is closely related to Schnyder's theorem on planar graphs and order dimension:
W. Schnyder, *Planar graphs and poset dimension*, Order 5 (1989) (not read; unverified).
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitPlanarRegular.Internal

open SimpleGraph

variable {V P : Type*} [Preorder P] {G : SimpleGraph V}

/- The two conditions on three orders, which are given by maps to a preordered set. -/
structure IsThreeOrder (G : SimpleGraph V) (r : Fin 3 → V → P) : Prop where
  incomparable : ∀ ⦃u v⦄, u ≠ v → ∃ i, r i u < r i v
  separated : ∀ ⦃u v w⦄, G.Adj u v → w ≠ u → w ≠ v → ∃ i, r i u < r i w ∧ r i v < r i w

/- The vertices can be numbered in accordance with a map to a preordered set. -/
private theorem exists_rank [Finite V] (f : V → P) :
    ∃ x : V → ℕ, Function.Injective x ∧ ∀ ⦃u v⦄, f u < f v → x u < x v := by
  let e := Finite.equivFin V
  let c v := {w | f w < f v}.ncard
  refine ⟨fun v => c v * Nat.card V + e v, fun u v h => e.injective (Fin.ext ?_), fun u v h => ?_⟩
  · simpa [Nat.mod_eq_of_lt (e _).isLt] using congrArg (· % Nat.card V) h
  · have hc : c u + 1 ≤ c v :=
      Set.ncard_lt_ncard ⟨fun _ hw => lt_trans hw h, fun hs => lt_irrefl _ (hs h)⟩
    have := Nat.mul_le_mul_right (Nat.card V) hc
    have := (e u).isLt
    grind

private theorem IsThreeOrder.exists_nat [Finite V] {r : Fin 3 → V → P} (h : IsThreeOrder G r) :
    ∃ k : Fin 3 → V → ℕ, (∀ i, Function.Injective (k i)) ∧ IsThreeOrder G k := by
  choose k hk hr using fun i => exists_rank (r i)
  exact ⟨k, hk, fun _ _ huv => (h.incomparable huv).imp fun _ => @hr _ _ _,
    fun _ _ _ huv hu hv => (h.separated huv hu hv).imp fun _ => .imp (@hr _ _ _) (@hr _ _ _)⟩

theorem IsThreeOrder.isPlanar [Finite V] {r : Fin 3 → V → P} (h : IsThreeOrder G r) :
    G.IsPlanar := by
  obtain ⟨k, hk, h⟩ := h.exists_nat
  obtain ⟨x, hx, hlt⟩ := exists_rank fun v => (k 1 v, OrderDual.toDual (k 2 v))
  have left {u v} (h₁ : k 1 u < k 1 v) (h₂ : k 2 v < k 2 u) : x u < x v :=
    hlt (Prod.mk_lt_mk.mpr (.inl ⟨h₁, h₂.le⟩))
  have sep {u v w} (huv : G.Adj u v) (hu : w ≠ u) (hv : w ≠ v) : (k 0 u < k 0 w ∧ k 0 v < k 0 w) ∨
      (k 1 u < k 1 w ∧ k 1 v < k 1 w) ∨ k 2 u < k 2 w ∧ k 2 v < k 2 w := by
    simpa [Fin.exists_fin_succ] using h.separated huv hu hv
  refine VisibleOrder.planar ⟨hx, hk 0, fun a b c d hab hcd hac hcb hc => ?_⟩
  by_contra! hd
  -- `c` is on the same side of `a` and `b`
  have h₁ := sep hab (by rintro rfl; omega : c ≠ a) (by rintro rfl; omega)
  have h₂ := sep hcd (by rintro rfl; omega : a ≠ c) (by rintro rfl; omega)
  have h₃ := sep hcd (by rintro rfl; omega : b ≠ c) (by rintro rfl; omega)
  have h₄ := @left b c
  have h₅ := @left c a
  omega

/- Every vertex `v` has a column `c v` and a depth `d v`. A vertex `w` is on the right of `u` if its
column is further to the right, or if it is below `u` in the same column, and similarly on the left.
A vertex that is not an end of an edge must be above both ends, on the right of both or on the left
of both. -/
theorem exists_isThreeOrder_of_columns [Finite V] (c d : V → ℤ)
    (hinj : ∀ ⦃u v⦄, c u = c v → d u = d v → u = v)
    (hsep : ∀ ⦃u v w⦄, G.Adj u v → w ≠ u → w ≠ v → (d w < d u ∧ d w < d v) ∨
      ((c u < c w ∨ c u = c w ∧ d u < d w) ∧ (c v < c w ∨ c v = c w ∧ d v < d w)) ∨
      ((c w < c u ∨ c u = c w ∧ d u < d w) ∧ (c w < c v ∨ c v = c w ∧ d v < d w))) :
    ∃ r : Fin 3 → V → ℕ, IsThreeOrder G r := by
  let r : Fin 3 → V → ℤ ×ₗ ℤ :=
    ![fun v => toLex (-d v, 0), fun v => toLex (c v, d v), fun v => toLex (-c v, d v)]
  have r0 {u v : V} : r 0 u < r 0 v ↔ d v < d u := by simp [r, Prod.Lex.toLex_lt_toLex]
  have r1 {u v : V} : r 1 u < r 1 v ↔ c u < c v ∨ c u = c v ∧ d u < d v := by
    simp [r, Prod.Lex.toLex_lt_toLex]
  have r2 {u v : V} : r 2 u < r 2 v ↔ c v < c u ∨ c u = c v ∧ d u < d v := by
    simp [r, Prod.Lex.toLex_lt_toLex]
  have h : IsThreeOrder G r := by
    refine ⟨fun u v huv => ?_, fun u v w huv hu hv => ?_⟩
    · have := @hinj u v
      simp only [Fin.exists_fin_succ, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, r0, r1, r2]
      grind
    · rcases hsep huv hu hv with h | h | h
      exacts [⟨0, r0.mpr h.1, r0.mpr h.2⟩, ⟨1, r1.mpr h.1, r1.mpr h.2⟩,
        ⟨2, r2.mpr h.1, r2.mpr h.2⟩]
  exact h.exists_nat.imp fun _ => And.right

end MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitPlanarRegular.Internal
