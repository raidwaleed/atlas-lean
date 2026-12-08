/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.CRecursiveModularRepresentationsComplete

/-!
# Tests for `MathlibExt.NumberTheory.CRecursiveModularRepresentationsComplete`

Positive nonzero instantiations (including a case where `A / B ≥ C`) and a sharp negative boundary
test showing that the bound hypothesis `|a| * ((A / B) % C) < C` is necessary.
-/

namespace MathlibExtTest.NumberTheory.CRecursiveModularRepresentationsComplete

open MetaMathlibExt

/-- Positive nonzero test: `a = -2`, `A = 14`, `B = 5`, `C = 7` gives `(14 % 5) % 7 = 4`. -/
example : ((14 : ℤ) % 5) % 7 = |(-2 : ℤ)| * (((14 : ℤ) / 5) % 7) :=
  emod_emod_eq_abs_mul_ediv_emod_of_neg (-2) 14 5 7
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Positive nonzero test with `A / B ≥ C`: `a = -2`, `A = 49`, `B = 5`, `C = 7`, where
`49 / 5 = 9` wraps modulo `7` to `2`, giving `(49 % 5) % 7 = 4 = |-2| * (9 % 7)`. -/
example : ((49 : ℤ) % 5) % 7 = |(-2 : ℤ)| * (((49 : ℤ) / 5) % 7) :=
  emod_emod_eq_abs_mul_ediv_emod_of_neg (-2) 49 5 7
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Negative boundary test: dropping only `hbound : |a| * ((A / B) % C) < C` causes the identity
to fail. For `a = -2`, `A = 21`, `B = 5`, `C = 7`, all other hypotheses hold (`0 < 21`, `0 < 5`,
`2 ≤ 7`, `7 ∣ 21`, `¬ 5 ∣ 21`, `5 % 7 = (-2) % 7`, `-2 < 0`), while
`|-2| * ((21 / 5) % 7) = 8 ≥ 7` and `(21 % 5) % 7 = 1 ≠ 8`. -/
example :
    (0 : ℤ) < 21 ∧ (0 : ℤ) < 5 ∧ (2 : ℤ) ≤ 7 ∧
    ((7 : ℤ) ∣ 21) ∧ ¬ ((5 : ℤ) ∣ 21) ∧
    (5 : ℤ) % 7 = (-2 : ℤ) % 7 ∧ (-2 : ℤ) < 0 ∧
    ((21 : ℤ) % 5) % 7 ≠ |(-2 : ℤ)| * (((21 : ℤ) / 5) % 7) := by
  decide

end MathlibExtTest.NumberTheory.CRecursiveModularRepresentationsComplete
