/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.SphereRestrictionExponentLowerBoundThreeHolds

import MathlibExt.Analysis.SphereRestrictionExponentUpperBoundFourSubTwoNinthsHolds

/-!
# Bourgain's upper bound for the unit two-sphere restriction exponent

This file defines the bound `C₄₆ ≤ 4 - 2/15` for the restriction exponent `C₄₆` of the unit
two-sphere, and proves it. It follows from the stronger bound `4 - 2/9`
(`upperBoundFourSubTwoNinths_holds`). Bourgain's own argument is not formalized here.

## Main results

* `MathlibExt.Analysis.SphereRestrictionExponentWanted.upperBoundFourSubTwoFifteenths`: the bound.
* `MathlibExt.Analysis.SphereRestrictionExponentWanted.upperBoundFourSubTwoFifteenths_holds`: the
  bound holds.

## References

Source of the statement: Optimization Problems `constants/46a.md` upper-bound row `4 - 2/15`
(not read; unverified); J. Bourgain, "On the restriction and multiplier problems in ℝ³", Geometric
Aspects of Functional Analysis (Israel Seminar 1989–90), Lecture Notes in Math. 1469, Springer,
1991, 179–191 (not read; unverified).
-/

open scoped ENNReal

namespace MathlibExt.Analysis.SphereRestrictionExponentWanted

@[expose] public section

/-- Bourgain's row: `C₄₆ ≤ 4 - 2/15`. -/
def upperBoundFourSubTwoFifteenths : Prop :=
  restrictionExponent ≤ (4 : ENNReal) - 2 / 15

/--
The statement that Bourgain's row holds: `C₄₆ ≤ 4 - 2/15`.

Source: Optimization Problems `constants/46a.md` at `f2042cd6e5b4b70634ebd41b9e45282ae982ee6c`,
upper-bound row `4 - 2/15`: J. Bourgain, On the restriction and multiplier problems in ℝ³, in
Geometric Aspects of Functional Analysis (Israel Seminar 1989–90), Lecture Notes in Math. 1469,
Springer, 1991, 179–191; Proposition 2.15 of its IHES preprint M/90/74 (1990) proves the extension
bound for every `p > 58/15`.
-/
theorem upperBoundFourSubTwoFifteenths_holds : upperBoundFourSubTwoFifteenths := by
  refine upperBoundFourSubTwoNinths_holds.trans (tsub_le_tsub_left ?_ 4)
  exact ENNReal.div_le_div_left (by norm_num) 2

end

end MathlibExt.Analysis.SphereRestrictionExponentWanted
