/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.SphereRestrictionExponentUpperBoundFourSubTwoFifteenthsHolds

import Mathlib.Tactic.NormNum

/-!
# Tests for Bourgain's upper bound for the unit two-sphere restriction exponent

The tests derive consequences of the bound: the infimum is finite and strictly below four, and
some admissible finite exponent lies strictly below four.
-/

open MathlibExt.Analysis.SphereRestrictionExponentWanted

namespace MathlibExtTest.Analysis.SphereRestrictionExponentUpperBoundFourSubTwoFifteenthsHolds

private theorem bound_lt_four : (4 : ENNReal) - 2 / 15 < 4 := by
  refine ENNReal.sub_lt_self (by norm_num) (by norm_num) ?_
  exact (ENNReal.div_pos (by norm_num) (by norm_num)).ne'

/-- The infimum is strictly below the exponent four. -/
example : restrictionExponent < 4 :=
  upperBoundFourSubTwoFifteenths_holds.trans_lt bound_lt_four

/-- The family of admissible exponents is not empty, so its infimum is finite. -/
example : restrictionExponent ≠ ⊤ :=
  (upperBoundFourSubTwoFifteenths_holds.trans_lt (bound_lt_four.trans_le le_top)).ne

/-- Some finite exponent strictly below four satisfies the extension estimate. -/
example : ∃ p : ENNReal, p < 4 ∧ p ≠ ⊤ ∧ ExtensionEstimate p := by
  have h := upperBoundFourSubTwoFifteenths_holds.trans_lt bound_lt_four
  obtain ⟨p, hp, hp4⟩ := sInf_lt_iff.1 h
  exact ⟨p, hp4, hp.1, hp.2.2⟩


end MathlibExtTest.Analysis.SphereRestrictionExponentUpperBoundFourSubTwoFifteenthsHolds
