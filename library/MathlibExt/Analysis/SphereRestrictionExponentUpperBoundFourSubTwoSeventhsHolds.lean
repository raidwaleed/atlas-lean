/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.SphereRestrictionExponentLowerBoundThreeHolds

import MathlibExt.Analysis.SphereRestrictionExponentUpperBoundTenThirdsHolds

/-!
# Tao--Vargas's upper bound for the unit two-sphere restriction exponent

This file defines the bound `C₄₆ ≤ 4 - 2/7` for the restriction exponent `C₄₆` of the unit
two-sphere, and proves it. It follows from the stronger bound `10/3` (`upperBoundTenThirds_holds`).
The bilinear argument of Tao and Vargas is not formalized here.

## Main results

* `MathlibExt.Analysis.SphereRestrictionExponentWanted.upperBoundFourSubTwoSevenths`: the bound.
* `MathlibExt.Analysis.SphereRestrictionExponentWanted.upperBoundFourSubTwoSevenths_holds`: the
  bound holds.

## References

* T. Tao and A. Vargas, A bilinear approach to cone multipliers I. Restriction estimates, Geom.
  Funct. Anal. 10 (2000), no. 1, 185–215.

Frozen source: Optimization Problems `constants/46a.md` at commit
`2c1968cd520b60f1cf3cf50749f7285e800e4e15`.
-/

open scoped ENNReal

namespace MathlibExt.Analysis.SphereRestrictionExponentWanted

@[expose] public section

/-- Tao--Vargas's row: `C₄₆ ≤ 4 - 2/7`. -/
def upperBoundFourSubTwoSevenths : Prop :=
  restrictionExponent ≤ (4 : ENNReal) - 2 / 7

/--
The statement that Tao--Vargas's row holds: `C₄₆ ≤ 4 - 2/7`.

Source: Optimization Problems `constants/46a.md` at `f2042cd6e5b4b70634ebd41b9e45282ae982ee6c`,
upper-bound row `4 - 2/7`: T. Tao and A. Vargas, A bilinear approach to cone multipliers I.
Restriction estimates, Geom. Funct. Anal. 10 (2000), no. 1, 185–215.
-/
theorem upperBoundFourSubTwoSevenths_holds : upperBoundFourSubTwoSevenths := by
  refine upperBoundTenThirds_holds.trans ?_
  have h₁ : (10 : ℝ≥0∞) / 3 = ENNReal.ofReal (10 / 3) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]
    norm_num
  have h₂ : (4 : ℝ≥0∞) - 2 / 7 = ENNReal.ofReal (4 - 2 / 7) := by
    rw [ENNReal.ofReal_sub _ (by norm_num), ENNReal.ofReal_div_of_pos (by norm_num)]
    norm_num
  rw [h₁, h₂]
  exact ENNReal.ofReal_le_ofReal (by norm_num)

end

end MathlibExt.Analysis.SphereRestrictionExponentWanted
