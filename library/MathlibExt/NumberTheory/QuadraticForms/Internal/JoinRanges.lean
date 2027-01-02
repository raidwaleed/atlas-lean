/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticForms.Internal.RangeCoverage
public import MathlibExt.NumberTheory.QuadraticForms.Internal.LocalBlocks

/-!
# Combining checks on consecutive families of pairings

Each interval uses the same local and auxiliary tables. Its endpoints need not be
searched for at verification time.
-/

@[expose] public section

namespace NumberTheory.QuadraticForms.Internal.Sieve.RangeData

theorem join {D : RangeData} {B : LocalBlock} {lo a b : ℕ}
    (h : D.check B lo a = true) (k : D.check B (lo + a) b = true) :
    D.check B lo (a + b) = true := by
  apply List.all_eq_true.mpr
  intro j hj
  have hj' := List.mem_range.mp hj
  by_cases hja : j < a
  · exact row_of_check h (Nat.le_add_right _ _) (by omega)
  · exact row_of_check k (by omega) (by omega)

end NumberTheory.QuadraticForms.Internal.Sieve.RangeData
