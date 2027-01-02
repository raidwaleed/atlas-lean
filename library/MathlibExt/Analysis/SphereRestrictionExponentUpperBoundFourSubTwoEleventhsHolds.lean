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
# The upper bound `4 - 2/11` for the unit two-sphere restriction exponent

This file defines the bound `C₄₆ ≤ 4 - 2/11` for the restriction exponent `C₄₆` of the unit
two-sphere, and proves it. It follows from the stronger bound `4 - 2/9`
(`upperBoundFourSubTwoNinths_holds`). The arguments of Wolff and of Moyua, Vargas and Vega are not
formalized here.

## Main results

* `MathlibExt.Analysis.SphereRestrictionExponentWanted.upperBoundFourSubTwoElevenths`: the bound.
* `MathlibExt.Analysis.SphereRestrictionExponentWanted.upperBoundFourSubTwoElevenths_holds`: the
  bound holds.

## References

Frozen source: Optimization Problems `constants/46a.md` at commit
`2c1968cd520b60f1cf3cf50749f7285e800e4e15`.
-/

open scoped ENNReal

namespace MathlibExt.Analysis.SphereRestrictionExponentWanted

@[expose] public section

/-- Wolff and Moyua--Vargas--Vega's row: `C₄₆ ≤ 4 - 2/11`. -/
def upperBoundFourSubTwoElevenths : Prop :=
  restrictionExponent ≤ (4 : ENNReal) - 2 / 11

/--
The statement that Wolff and Moyua--Vargas--Vega's row holds: `C₄₆ ≤ 4 - 2/11`.

Source: Optimization Problems `constants/46a.md` at `f2042cd6e5b4b70634ebd41b9e45282ae982ee6c`,
upper-bound row `4 - 2/11`: T. Wolff, An improved bound for Kakeya type maximal functions, Rev. Mat.
Iberoam. 11 (1995), no. 3, 651–674; A. Moyua, A. Vargas and L. Vega, Schrödinger maximal function
and restriction properties of the Fourier transform, Int. Math. Res. Not. 1996, no. 16, 793–815.
-/
theorem upperBoundFourSubTwoElevenths_holds : upperBoundFourSubTwoElevenths := by
  refine upperBoundFourSubTwoNinths_holds.trans (tsub_le_tsub_left ?_ 4)
  exact ENNReal.div_le_div_left (by norm_num) 2

end

end MathlibExt.Analysis.SphereRestrictionExponentWanted
