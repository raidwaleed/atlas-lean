/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.SphereRestrictionExponentUpperBoundFourSubTwoEleventhsHolds

/-!
# Tests for the upper bound `4 - 2/11` for the unit two-sphere restriction exponent

The tests use
`MathlibExt.Analysis.SphereRestrictionExponentWanted.upperBoundFourSubTwoElevenths_holds` to improve
on the Stein–Tomas exponent `4`. They place the restriction exponent in `[3, 4 - 2/11]` and derive
the weaker bound `4 - 2/15`.
-/

open MathlibExt.Analysis.SphereRestrictionExponentWanted

namespace MathlibExtTest.Analysis.SphereRestrictionExponentUpperBoundFourSubTwoEleventhsHolds

/-- With the lower bound `3`, the restriction exponent lies in `[3, 4 - 2/11]`. -/
example : restrictionExponent ∈ Set.Icc (3 : ENNReal) (4 - 2 / 11) :=
  ⟨lowerBoundThree_holds, upperBoundFourSubTwoElevenths_holds⟩

/-- The restriction exponent is strictly below the Stein–Tomas exponent `4`. -/
example : restrictionExponent < 4 :=
  upperBoundFourSubTwoElevenths_holds.trans_lt
    (ENNReal.sub_lt_self (by norm_num) (by norm_num) (by norm_num))

/-- The weaker bound `4 - 2/15` follows. -/
example : restrictionExponent ≤ (4 : ENNReal) - 2 / 15 :=
  upperBoundFourSubTwoElevenths_holds.trans
    (tsub_le_tsub_left (ENNReal.div_le_div_left (by norm_num) 2) 4)

end MathlibExtTest.Analysis.SphereRestrictionExponentUpperBoundFourSubTwoEleventhsHolds
