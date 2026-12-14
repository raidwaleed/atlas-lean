/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Crypto.Protocols.LatticeFolding.NegacyclicExponentExtraction
import Mathlib.Tactic.NormNum

/-!
# Tests for `CSLibExt.Crypto.Protocols.LatticeFolding.NegacyclicExponentExtraction`

Positive nonzero tests on `q = 17, j = 3` (`d = 8`, `d' = 4`) for both forward extraction
(`a = 3` and `a = -2`) and converse recovery (`b = root^6`, `a = 15`), plus a genuine negative
boundary test dropping only `a < (2 ^ j / 2 : ℤ)` (`a = 4`, where extraction yields `0 ≠ 4`).
-/

namespace CSLibExtTest.Crypto.Protocols.LatticeFolding.NegacyclicExponentExtraction

open Polynomial
open Cslib.Crypto.Protocols.LatticeFolding

example :
    negacyclicConstantTerm 17 3
        (negacyclicExp 17 3 3 * negacyclicExtractionElement 17 3) = (3 : ZMod 17) ∧
      (3 : ZMod 17) ≠ 0 ∧
      negacyclicConstantTerm 17 3
        (negacyclicExp 17 3 (-2) * negacyclicExtractionElement 17 3) = (-2 : ZMod 17) ∧
      ∃ t : ℤ, -(↑(2 ^ 3 / 2) : ℤ) < t ∧ t < (↑(2 ^ 3 / 2) : ℤ) ∧
        (t : ZMod 17) = (15 : ZMod 17) ∧
        (AdjoinRoot.root (X ^ (2 ^ 3) + 1 : (ZMod 17)[X]) ^ 6) ∈
          negacyclicExpSet 17 3 t := by
  have h := constantTerm_exp_and_converse 17 3 (by decide)
  refine ⟨?_, by decide, ?_, ?_⟩
  · refine h.1 3 (negacyclicExp 17 3 3) (by decide) (by decide) ?_
    simp [negacyclicExpSet]
  · refine h.1 (-2) (negacyclicExp 17 3 (-2)) (by decide) (by decide) ?_
    simp [negacyclicExpSet]
  · have hct : negacyclicConstantTerm 17 3
        (AdjoinRoot.root (X ^ (2 ^ 3) + 1 : (ZMod 17)[X]) ^ 6 *
          negacyclicExtractionElement 17 3) = (15 : ZMod 17) := by
      have h6 : AdjoinRoot.root (X ^ (2 ^ 3) + 1 : (ZMod 17)[X]) ^ 6 =
          negacyclicExp 17 3 (-2) := by
        simp [negacyclicExp]
      rw [h6]
      have h2 := h.1 (-2) (negacyclicExp 17 3 (-2)) (by decide) (by decide) (by
        simp [negacyclicExpSet])
      simpa using h2.trans (by decide : (-2 : ZMod 17) = 15)
    exact h.2 (by decide) (15 : ZMod 17) _
      (Or.inr ⟨6, by decide, rfl⟩) hct

/-- Genuine negative boundary test: dropping only `a < (2 ^ j / 2 : ℤ)` (`q = 17, j = 3`,
`a = 4 = 2 ^ 3 / 2`, `b = negacyclicExp 17 3 4 = root^4`) gives constant term `0 ≠ 4`. -/
example :
    negacyclicConstantTerm 17 3
      (negacyclicExp 17 3 4 * negacyclicExtractionElement 17 3) ≠ (4 : ZMod 17) := by
  have h := constantTerm_exp_and_converse 17 3 (by decide)
  have h4 : negacyclicExp 17 3 4 ∈ negacyclicExpSet 17 3 0 := by
    simp [negacyclicExp, negacyclicExpSet]
  have h0 := h.1 0 (negacyclicExp 17 3 4) (by decide) (by decide) h4
  rw [h0]
  decide

end CSLibExtTest.Crypto.Protocols.LatticeFolding.NegacyclicExponentExtraction
