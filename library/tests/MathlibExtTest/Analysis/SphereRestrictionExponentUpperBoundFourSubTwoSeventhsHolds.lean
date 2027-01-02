/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.SphereRestrictionExponentUpperBoundFourSubTwoSeventhsHolds

/-!
# Consequences of the `4 - 2/7` upper bound for the unit two-sphere

The theorem `upperBoundFourSubTwoSevenths_holds` bounds `restrictionExponent` above by `4 - 2/7`,
strictly below the Stein–Tomas exponent `4` and below `15/4`. It gives a finite admissible exponent
below every `q > 4 - 2/7`, and implies the earlier bound `4 - 2/9`.
-/

open scoped ENNReal
open MathlibExt.Analysis.SphereRestrictionExponentWanted

namespace MathlibExtTest.Analysis.SphereRestrictionExponentUpperBoundFourSubTwoSeventhsHolds

example : restrictionExponent < 4 :=
  lt_of_le_of_lt upperBoundFourSubTwoSevenths_holds
    (ENNReal.sub_lt_self (by norm_num) (by norm_num) (by norm_num))

example (q : ℝ≥0∞) (hq : 4 - 2 / 7 < q) : ∃ p < q, FiniteAdmissibleExponent p := by
  obtain ⟨p, hp, hpq⟩ := sInf_lt_iff.1 (lt_of_le_of_lt upperBoundFourSubTwoSevenths_holds hq)
  exact ⟨p, hpq, hp⟩

example : ∃ p < (15 / 4 : ℝ≥0∞), FiniteAdmissibleExponent p := by
  have h : (4 : ℝ≥0∞) - 2 / 7 < 15 / 4 := by
    rw [← ENNReal.toReal_lt_toReal (by finiteness) (by finiteness),
      ENNReal.toReal_sub_of_le ?_ (by norm_num)]
    · norm_num
    · exact ENNReal.div_le_of_le_mul (by norm_num)
  obtain ⟨p, hp, hpq⟩ := sInf_lt_iff.1 (lt_of_le_of_lt upperBoundFourSubTwoSevenths_holds h)
  exact ⟨p, hpq, hp⟩

example : restrictionExponent ≤ (4 : ℝ≥0∞) - 2 / 9 := by
  refine upperBoundFourSubTwoSevenths_holds.trans (tsub_le_tsub_left ?_ 4)
  exact ENNReal.div_le_div_left (by norm_num) 2

end MathlibExtTest.Analysis.SphereRestrictionExponentUpperBoundFourSubTwoSeventhsHolds
