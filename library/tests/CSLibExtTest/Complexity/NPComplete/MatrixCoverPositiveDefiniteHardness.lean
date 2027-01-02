/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MatrixCoverPositiveDefiniteHardness
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# Tests for the reduction from SAT to MATRIX COVER with a positive definite matrix

A single polynomial-time many-one reduction from SAT has the following outcomes.

* For every variable `n` and all polarities `a` and `b`, the formula with the two unit clauses
  `(n, a)` and `(n, b)` is sent to a yes-instance exactly when `a = b`.
* The formula without clauses is sent to a yes-instance.
* The formula that consists of one empty clause is sent to a no-instance.
* The bit string `[true]`, which encodes no formula, is sent to a no-instance.
-/

namespace CSLibExtTest.Complexity.NPComplete.MatrixCoverPositiveDefiniteHardness

open Cslib.CookLevin
open Cslib.Complexity.DenseSAT.ToBinary
open MetaMathlibExt.Complexity.NPComplete.MatrixCoverPositiveDefinite

example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    (∀ x, satDec x = matrixCoverPositiveDefiniteDec (f x)) ∧
    -- Two unit clauses on one variable are consistent exactly when their polarities agree.
    (∀ (n : ℕ) (a b : Bool),
      matrixCoverPositiveDefiniteDec (f (encodeCNF [[(n, a)], [(n, b)]])) = true ↔ a = b) ∧
    -- The empty formula is satisfiable.
    matrixCoverPositiveDefiniteDec (f (encodeCNF [])) = true ∧
    -- An empty clause is not satisfiable.
    matrixCoverPositiveDefiniteDec (f (encodeCNF [[]])) = false ∧
    -- An unterminated length does not decode.
    matrixCoverPositiveDefiniteDec (f [true]) = false := by
  obtain ⟨f, htime, hdec⟩ := satDec_polyManyOneRed_matrixCoverPositiveDefinite
  refine ⟨f, htime, hdec, ?_, ?_, ?_, ?_⟩
  · intro n a b
    rw [← hdec, satDec_encodeCNF]
    constructor
    · rintro ⟨v, hv⟩
      have ha : v n = a := by simpa using hv [(n, a)] (by simp)
      have hb : v n = b := by simpa using hv [(n, b)] (by simp)
      exact ha.symm.trans hb
    · rintro rfl
      exact ⟨fun _ => a, by simp⟩
  · rw [← hdec, satDec_encodeCNF]
    exact ⟨fun _ => true, by simp⟩
  · rw [← hdec, ← Bool.not_eq_true, satDec_encodeCNF]
    rintro ⟨v, hv⟩
    simpa using hv [] (by simp)
  · rw [← hdec]
    exact satDec_of_decodeCNF_eq_none rfl

end CSLibExtTest.Complexity.NPComplete.MatrixCoverPositiveDefiniteHardness
