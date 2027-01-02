/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.KeyTheorems.QSATKComplete
import CSLibExt.Complexity.KeyTheorems.QSATKComplete.Verifier

/-!
# QSAT completeness tests

Check both clauses, including a reduction with zero witness bound and a final universal
block, and distinguish the evaluation and reference checks on malformed gates.
-/

namespace CSLibExtTest.Complexity.KeyTheorems.QSATKComplete

open Cslib.Complexity.Classes Cslib.Complexity.PolynomialEncoding
open MetaMathlibExt.Complexity.KeyTheorems.QSATKComplete

example : qsatKDec 1 ∈ SigmaK 1 := (qsat_k_sigma_k_complete 0).1

example : Cslib.CookLevin.PolyManyOneRed (fun _ => true) (qsatKDec 2) := by
  refine (qsat_k_sigma_k_complete 1).2 _ ⟨0, fun _ => true, isPolyTime_fun_const _, ?_⟩
  intro x
  simp [AltQuant]

-- The last quantifier does not overwrite the first when the labels are permuted.
example : EvalQBFK [(true, 1), (false, 0)] [(0, [1])] (fun _ => false) := by
  simp [EvalQBFK, qbfCircuitEval, qbfGateEval, Function.update_apply]

-- An empty negation evaluates to false. An empty conjunction after it still yields true.
example : qbfCircuitEval [(2, []), (3, [])] (fun _ => false) = [false, true] := rfl

-- A negation with too many arguments must still refer only to earlier gates.
example : ¬qbfCircuitWellFormed [(2, [0, 0])] := by
  intro h
  exact Nat.lt_irrefl 0 (h 0 (by decide) 0 (by decide) (Or.inl rfl))

end CSLibExtTest.Complexity.KeyTheorems.QSATKComplete
