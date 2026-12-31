/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.HPFolding3DHardness
import CSLibExt.Complexity.NPComplete.HPFolding3D.Internal.Pack
import CSLibExt.Complexity.NPComplete.HPFolding3D.Internal.Reduction
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Tests for cubic-lattice HP hardness
-/

namespace CSLibExtTest.Complexity.NPComplete.HPFolding3DHardness

open MetaMathlibExt.Complexity.NPComplete
open MetaMathlibExt.Complexity.NPComplete.HPFolding
open MetaMathlibExt.Complexity.NPComplete.HPFolding3D
open MetaMathlibExt.Complexity.NPComplete.HPFolding3D.Internal

example : Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec (hpFoldingDec 3) :=
  satDec_polyManyOneRed_hpFolding3D

example : beads 2 = [false, true, false, false, true, false] := rfl

example : Data.word [(1, 2), (2, 0)] =
    [false, true, false, false, false, false, true, false, false, true, false] := rfl

-- One bin and one item. The hydrophobic residues fill a cube of side 30.
private def sample : Data := ⟨1, 1, [1]⟩

example : sample.depth = 10 ∧ sample.scale = 24 ∧ sample.inner = 28 ∧ sample.side = 30 := by decide

example : sample.blocks =
    [(24, 140), (86, 48), (2, 42), (2, 48), (86, 28), (144, 1)] := by decide

example : (sample.blocks.map Prod.fst).sum + sample.solid = 30 ^ 3 := by decide

example : HPFoldingFeasible 3 sample.problem :=
  (feasible_iff_traces _).mpr
    (pack ⟨by decide, by decide, by decide, by decide⟩ ⟨fun _ => 0, by decide, by decide⟩)

-- A solvable 3-PARTITION instance gives a string with the required number of contacts.
example : HPFoldingFeasible 3 (build ([true, true, true], ([1, 0, 1, 0, 1, 1], 2))) :=
  (build_spec [true, true, true] (by decide) (by decide)).mp
    ⟨rfl, [0, 0, 0, 1, 1, 1], rfl, by decide, by decide⟩

-- The numbers have the right sum, but `3` does not fit into a bin.
example : ¬ HPFoldingFeasible 3 (build ([true, true, true], ([3, 0, 0, 0, 0, 1], 2))) := by
  rw [← build_spec [true, true, true] (by decide) (by decide)]
  rintro ⟨-, g, -, hg, hs⟩
  have h := (hs _ (hg 0 (by decide))).2
  have := Finset.single_le_sum
    (f := fun j => if g.getD j 0 = g.getD 0 0 then [3, 0, 0, 0, 0, 1].getD j 0 else 0)
    (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (show 0 < 6 by decide))
  rw [ite_eq_left rfl] at this
  exact absurd (this.trans h.le) (by decide)

-- The numbers have the wrong sum, or their count is not a multiple of three.
example : build ([true, true], ([1, 1, 1], 2)) = ([], 1) := by decide
example : build ([true, true], ([1, 1], 2)) = ([], 1) := by decide

example : build ([], ([], 0)) = ([], 0) := by decide
example : HPFoldingFeasible 3 ([], 0) := (empty_feasible_iff 0).mpr rfl
example : ¬ HPFoldingFeasible 3 ([], 1) := fun h => one_ne_zero ((empty_feasible_iff 1).mp h)

end CSLibExtTest.Complexity.NPComplete.HPFolding3DHardness
