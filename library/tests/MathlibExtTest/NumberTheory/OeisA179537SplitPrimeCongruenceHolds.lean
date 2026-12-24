/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.OeisA179537SplitPrimeCongruenceHolds
import Mathlib.Tactic.NormNum.LegendreSymbol

namespace MathlibExtTest.NumberTheory.OeisA179537SplitPrimeCongruenceHolds

open MathlibExt.NumberTheory.OeisA179537Wanted

example : (∑ k ∈ Finset.range 11, (-1 : ℤ) ^ k * a k) ≡ -6 [ZMOD 121] := by
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  have h := splitPrimeCongruence_holds 11 (by norm_num) (-2) 1 (by norm_num)
  norm_num at h
  exact h

end MathlibExtTest.NumberTheory.OeisA179537SplitPrimeCongruenceHolds
