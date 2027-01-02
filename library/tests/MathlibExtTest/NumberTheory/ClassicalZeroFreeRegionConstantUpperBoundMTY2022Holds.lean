/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ClassicalZeroFreeRegionConstantUpperBoundMTY2022Holds
import MathlibExt.NumberTheory.PrimeCounting.KadiriZeroFreeRegionRefined

/-!
# Checks for the bound `C₈ ≤ 5.558691`
-/

open MathlibExt.NumberTheory.ClassicalZeroFreeRegionConstantWanted

namespace MathlibExtTest.NumberTheory.ClassicalZeroFreeRegionConstantUpperBoundMTY2022Holds

-- The proved statement is the bound on the infimum of the admissible constants.
example : sInf admissibleConstants ≤ 5.558691 := upperBound_MTY2022_holds

-- The family of admissible constants is nonempty: Kadiri's region gives `5.69693`, so the
-- infimum is a genuine one and the bound is not an artefact of `sInf ∅ = 0`.
example : (5.69693 : ℝ) ∈ admissibleConstants :=
  ⟨by norm_num, fun s hs => MetaMathlibExt.kadiri_zero_free_region_refined s hs.1 hs.2.le⟩

-- Hence `C₈` lies in `[0, 5.558691]`.
example : 0 ≤ classicalZeroFreeRegionConstant ∧ classicalZeroFreeRegionConstant ≤ 5.558691 :=
  ⟨Real.sInf_nonneg fun _ hR => hR.1.le, upperBound_MTY2022_holds⟩

-- The bound strictly improves the constant `5.69693` and implies the constant `5.5666305`.
example : classicalZeroFreeRegionConstant < 5.69693 :=
  upperBound_MTY2022_holds.trans_lt (by norm_num)

example : classicalZeroFreeRegionConstant ≤ 5.5666305 :=
  upperBound_MTY2022_holds.trans (by norm_num)

-- It also implies the `34.82` bound proved earlier.
example : classicalZeroFreeRegionConstant ≤ 34.82 :=
  upperBound_MTY2022_holds.trans (by norm_num)

end MathlibExtTest.NumberTheory.ClassicalZeroFreeRegionConstantUpperBoundMTY2022Holds
