/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.KeyTheorems.LTLPSPACE.TokenScan

/-! Tests for the scan of token lists. -/

namespace CSLibExtTest.Complexity.KeyTheorems.LTLPSPACEComplete

open MetaMathlibExt.Complexity.KeyTheorems.LTLPSPACEComplete
open Cslib.LTL

private def example₁ : Formula ℕ := .until (.not (.atom 3)) (.and .top (.next (.atom 0)))

example : example₁.tokens = [30, 6, 9, 12, 2, 20, 0] := by
  simp [example₁, Formula.tokens, Nat.pair]

example : isFormula example₁.tokens = true := (isFormula_iff _).mpr ⟨example₁, rfl⟩

example : firstLength (example₁.tokens ++ [6, 7]) = 7 := by
  rw [firstLength_tokens, Formula.length_tokens]; rfl

-- A negation without its argument, and the empty list.
example : isFormula [6] = false ∧ isFormula [] = false := by
  simp only [← Bool.not_eq_true, isFormula_iff]
  constructor <;> rintro ⟨φ, h⟩
  · cases φ with
    | not φ => cases φ <;> simp [Formula.tokens] at h
    | atom a => simp [Formula.tokens, pair_zero, (mul_self_ne a).2.1] at h
    | _ => simp [Formula.tokens, Nat.pair] at h
  · cases φ <;> simp [Formula.tokens] at h

end CSLibExtTest.Complexity.KeyTheorems.LTLPSPACEComplete
