/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticForms.Internal.DivisorInterval
public import MathlibExt.NumberTheory.QuadraticForms.Internal.RangeRows20

/-!
# Divisibility tests for ternary step 20

A schedule is needed only for rows without an unconditional periodic cover.
-/

@[expose] public section

namespace NumberTheory.QuadraticForms.Internal.Sieve.BranchData

open LocalBlock RangeData

theorem cases20 : Covers block20 data20 0 347 := by
  apply scan_sound (lo := 0) (k := 347) (n := 0x19dc223b0824533b844761048a)
  decide +kernel

end NumberTheory.QuadraticForms.Internal.Sieve.BranchData
