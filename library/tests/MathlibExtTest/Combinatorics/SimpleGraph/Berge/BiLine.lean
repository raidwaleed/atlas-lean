/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SimpleGraph.Berge.Outcomes

/-! # Line graphs of simple bipartite graphs -/

namespace MathlibExtTest.BergeBiLine

open SimpleGraph SimpleGraph.Berge SimpleGraph.Berge.Internal

-- Taking the line graph of C₄ gives the two-by-two rook board.
private def square : SimpleGraph (Bool × Bool) where
  Adj x y := x ≠ y ∧ (x.1 = y.1 ∨ x.2 = y.2)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.imp Eq.symm Eq.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private theorem square_biLine : BiLine square := by
  refine ⟨fun x => (x.1, false), fun x => (false, x.2), ?_, ?_⟩
  · intro x y
    simp [square]
  · intro x y h k
    simp only [Prod.mk.injEq] at h k
    exact Prod.ext h.1 k.2

-- So the four-cycle is perfect.
example : MathlibExt.Combinatorics.SimpleGraph.PerfectGraphWanted.IsPerfect square :=
  square_biLine.perfect

-- The diamond would need two parallel root edges. Its central vertices are 0 and 1.
private def diamond : SimpleGraph (Fin 4) where
  Adj x y := x ≠ y ∧ (x.val < 2 ∨ y.val < 2)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

-- If equal pairs of labels were allowed, both central vertices could have labels (0, 0).
example : ∃ l r : Fin 4 → Fin 4, ∀ x y,
    diamond.Adj x y ↔ x ≠ y ∧ (l x = l y ∨ r x = r y) := by
  refine ⟨fun x => if x = 2 then 1 else 0, fun x => if x = 3 then 1 else 0, ?_⟩
  unfold diamond
  decide +kernel

example : ¬BiLine diamond := by
  rintro ⟨l, r, adj, unique⟩
  have edge (i j : Fin 4) (hi : i.val < 2) (ij : i ≠ j) : l i = l j ∨ r i = r j :=
    ((adj i j).mp ⟨ij, .inl hi⟩).2
  have h01 := edge 0 1 (by decide) (by decide)
  have h02 := edge 0 2 (by decide) (by decide)
  have h03 := edge 0 3 (by decide) (by decide)
  have h12 := edge 1 2 (by decide) (by decide)
  have h13 := edge 1 3 (by decide) (by decide)
  have distinct : ¬(l 0 = l 1 ∧ r 0 = r 1) := fun h =>
    (by decide : (0 : Fin 4) ≠ 1) (unique _ _ h.1 h.2)
  have far : ¬(l 2 = l 3 ∨ r 2 = r 3) := fun h =>
    (by decide : ¬(2 < 2 ∨ 3 < 2)) ((adj 2 3).mpr ⟨by decide, h⟩).2
  grind only

end MathlibExtTest.BergeBiLine
