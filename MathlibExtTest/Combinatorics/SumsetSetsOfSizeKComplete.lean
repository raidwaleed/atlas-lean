/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Data.ZMod.Basic
import MathlibExt.Combinatorics.SumsetSetsOfSizeKComplete

open scoped Pointwise

namespace MetaMathlibExtTest

/-- Positive nonzero test (`h = 4, k = 4, ℓ = 1` on `ℤ`): no 4-element subset of `ℤ` has
4-fold sumset of cardinality `18`. -/
example (A : Finset ℤ) (hA : A.card = 4) : (4 • A).card ≠ 18 := by
  have h := MetaMathlibExt.card_nsmul_notMem_Icc_add_mul_of_isAddTorsionFree
    4 4 1 (by decide) A hA
  intro heq
  exact h ⟨by omega, by omega⟩

/-- Positive nonzero test at the `k = 3` boundary (`h = 3, k = 3, ℓ = 0` on `ℤ`): no 3-element
subset of `ℤ` has 3-fold sumset of cardinality `8`. -/
example (A : Finset ℤ) (hA : A.card = 3) : (3 • A).card ≠ 8 := by
  have h := MetaMathlibExt.card_nsmul_notMem_Icc_add_mul_of_isAddTorsionFree
    3 3 0 (by decide) A hA
  intro heq
  exact h ⟨by omega, by omega⟩

/-- Negative boundary test dropping `IsAddTorsionFree G`: in `ZMod 18` (which has torsion),
the 4-element set `A = {0, 1, 2, 5}` satisfies `h = 4, k = 4, ℓ = 1` (`ℓ + 3 ≤ min h k`),
yet `(4 • A).card = 18 ∈ Set.Icc 18 18`. -/
example :
    ∃ A : Finset (ZMod 18), A.card = 4 ∧
      (4 • A).card ∈
        Set.Icc (4 * 4 - 4 + 1 + 1 * 4 + 1) (4 * 4 - 4 + 1 + 1 * 4 + (4 - 2 - 1)) := by
  refine ⟨{0, 1, 2, 5}, by decide, ?_⟩
  have hcard : (4 • ({0, 1, 2, 5} : Finset (ZMod 18))).card = 18 := by decide
  rw [hcard]
  exact ⟨by decide, by decide⟩

end MetaMathlibExtTest
