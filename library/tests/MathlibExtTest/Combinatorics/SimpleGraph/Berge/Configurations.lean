/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SimpleGraph.Berge.Prism
import MathlibExt.Combinatorics.SimpleGraph.Berge.RookOutcome
import MathlibExt.Combinatorics.SimpleGraph.Berge.TetraLine

/-! # Small induced configurations in the decomposition of Berge graphs -/

namespace MathlibExtTest.BergeConfigurations

open SimpleGraph SimpleGraph.Berge SimpleGraph.Berge.Internal

-- The two end triangles of the nine-vertex prism are joined by paths of length two.
private def prism : SimpleGraph (Fin 3 × Fin 3) where
  Adj x y := x ≠ y ∧ ((x.1 = y.1 ∧ (x.2.val + 1 = y.2.val ∨ y.2.val + 1 = x.2.val)) ∨
    (x.2 = y.2 ∧ x.2 ≠ 1))
  symm := ⟨by decide +kernel⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private def rung (i : Fin 3) (j : ℕ) : Fin 3 × Fin 3 := (i, ⟨j % 3, Nat.mod_lt _ (by decide)⟩)

private theorem prism_rungs : Prism prism (fun _ => 2) rung := by
  have path : ∀ i a b : Fin 3, a < b → rung i a.val ≠ rung i b.val ∧
      (prism.Adj (rung i a.val) (rung i b.val) ↔ b.val = a.val + 1) := by
    unfold prism
    decide +kernel
  have cross : ∀ i j : Fin 3, i ≠ j → ∀ a b : Fin 3, rung i a.val ≠ rung j b.val ∧
      (prism.Adj (rung i a.val) (rung j b.val) ↔
        a.val = 0 ∧ b.val = 0 ∨ a.val = 2 ∧ b.val = 2) := by
    unfold prism
    decide +kernel
  refine ⟨fun _ => by decide, ?_, ?_⟩
  · intro i a b ab hb
    exact path i ⟨a, by omega⟩ ⟨b, by omega⟩ ab
  · intro i j ij a ha b hb
    exact cross i j ij ⟨a, by omega⟩ ⟨b, by omega⟩

example : HasEvenPrism prism := ⟨_, _, prism_rungs, ⟨1, rfl⟩⟩

example : HasLongPrism prism := hasLongPrism_iff.mpr ⟨_, _, prism_rungs, 0, le_rfl⟩

-- Delete the edge 2–3 from both four-cliques, then add the matching between the copies.
private def diamonds : SimpleGraph (Bool × Fin 4) where
  Adj x y := x ≠ y ∧ (x.2 = y.2 ∨ (x.1 = y.1 ∧ x.2.val + y.2.val ≠ 5))
  symm := ⟨by decide +kernel⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

example : HasDoubleDiamond diamonds := by
  refine ⟨Function.Embedding.refl _, ?_⟩
  unfold diamonds
  decide +kernel

-- For the subdivision of K₄ with every branch of length two, a line vertex is an incidence.
private def corner (x : Branch × Fin 2) : Fin 4 :=
  if x.2 = 0 then x.1.val.1 else x.1.val.2

private def tetra : SimpleGraph (Branch × Fin 2) where
  Adj x y := x ≠ y ∧ (x.1 = y.1 ∨ corner x = corner y)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.imp Eq.symm Eq.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private def incidence (e : Branch) (i : ℕ) : Branch × Fin 2 :=
  (e, ⟨i % 2, Nat.mod_lt _ (by decide)⟩)

private theorem tetra_line : TetraLine tetra (fun _ => 2) incidence := by
  refine ⟨⟨fun _ => false, fun _ => ⟨Nat.zero_lt_succ 1, by simp⟩⟩, ?_⟩
  have atCorner (e : Branch) (i : ℕ) (hi : i < 2) (v : Fin 4) :
      Branch.AtCorner (fun _ => 2) e i v ↔ v = corner (incidence e i) := by
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;>
      simp [Branch.AtCorner, corner, incidence]
  intro e i hi f j hj
  change i < 2 at hi
  change j < 2 at hj
  have eq : incidence e i = incidence f j ↔ e = f ∧ i = j := by
    simp [incidence, Fin.ext_iff, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj]
  refine ⟨eq, ?_⟩
  simp only [atCorner e i hi, atCorner f j hj, exists_eq_left]
  change (incidence e i ≠ incidence f j ∧
    (e = f ∨ corner (incidence e i) = corner (incidence f j))) ↔ _
  by_cases ef : e = f
  · subst f
    simp [ne_eq, eq]
    omega
  · simp [ne_eq, eq, ef]

example : HasProperTetraLine tetra := by
  refine ⟨_, _, tetra_line, ?_⟩
  unfold Branch.Meet
  decide +kernel

example : HasLongPrism tetra ∨ HasOddWheel tetra :=
  HasTetraLine.longPrism_or_oddWheel ⟨_, _, tetra_line⟩

-- Deleting one cell of the rook graph still leaves an odd wheel.
private def board : SimpleGraph (Fin 8) where
  Adj x y := x ≠ y ∧ (x.val / 3 = y.val / 3 ∨ x.val % 3 = y.val % 3)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.imp Eq.symm Eq.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private theorem rook : HasRookCorner board := ⟨Function.Embedding.refl _, fun _ _ => Iff.rfl⟩

example : HasOddWheel board := rook.oddWheel

-- Six vertices can accommodate the rim, but leave no vertex for the hub.
example : ¬HasOddWheel (cycleGraph 6) := by
  rintro ⟨n, c, T, k, hole, hn, ⟨z, hz⟩, _, off, _⟩
  let f : Fin 6 → Fin 6 := fun i => c i.val
  have inj : Function.Injective f := by
    intro i j eq
    rcases lt_trichotomy i.val j.val with lt | same | gt
    · exact (hole.ne _ _ lt (by omega) eq).elim
    · exact Fin.ext same
    · exact (hole.ne _ _ gt (by omega) eq.symm).elim
  obtain ⟨i, rfl⟩ := Finite.surjective_of_injective inj z
  exact off i.val hz

example : ¬Poor board := fun h => h.wheel rook.oddWheel

-- With more than nine vertices, a graph that contains the whole rook is not the rook itself.
example {V : Type*} [Finite V] {G : SimpleGraph V} (hG : IsBerge G) (r : rookGraph 3 3 ↪g G)
    (large : 9 < Nat.card V) (h : ¬HasProperTetraLine G) (h' : ¬HasProperTetraLine Gᶜ) :
    HasBalancedSkewPartition G := by
  rcases hG.outcome_of_rook r with e | k | k | k
  · rw [← Nat.card_congr e.some.toEquiv, Nat.card_eq_fintype_card] at large
    exact absurd large (by decide)
  · exact (h k).elim
  · exact (h' k).elim
  · exact k

end MathlibExtTest.BergeConfigurations
