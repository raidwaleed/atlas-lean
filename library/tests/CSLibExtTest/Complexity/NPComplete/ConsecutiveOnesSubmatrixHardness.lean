/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.ConsecutiveOnesSubmatrixHardness
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# Tests for the reduction to consecutive ones submatrix
-/

namespace CSLibExtTest.Complexity.NPComplete.ConsecutiveOnesSubmatrix

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.ConsecutiveBlockMinimization
open MetaMathlibExt.Complexity.NPComplete.ConsecutiveOnesSubmatrix

-- Select three columns and bring the two ones together by moving the last column.
example : consecutiveOnesSubmatrixDec (bitEncode
    ((4, [[true, false, false, true], [false, true, false, true]], 3) :
      ConsecutiveBlockMinimizationInstance)) = true := by
  simp only [consecutiveOnesSubmatrixDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨by simp [WellFormed], fun i => if i = 0 then 0 else if i = 1 then 3 else 1, ?_, ?_⟩
  · unfold Function.Injective
    decide
  · decide

-- Three pair rows would force every two of three columns to be neighbours.
example : consecutiveOnesSubmatrixDec (bitEncode
    ((3, [[true, true, false], [true, false, true], [false, true, true]], 3) :
      ConsecutiveBlockMinimizationInstance)) = false := by
  rw [consecutiveOnesSubmatrixDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨_, f, hf, h⟩
  have bad : ∀ a b c : Fin 3, a ≠ b → a ≠ c → b ≠ c →
      ∃ r ∈ [[true, true, false], [true, false, true], [false, true, true]],
        r.getD a.val false = true ∧ r.getD b.val false = false ∧ r.getD c.val false = true := by
    decide
  obtain ⟨r, hr, ha, hb, hc⟩ := bad (f 0) (f 1) (f 2) (hf.ne (by decide)) (hf.ne (by decide))
    (hf.ne (by decide))
  exact Bool.false_ne_true (hb.symm.trans (h r hr 0 1 2 (by decide) (by decide) ha hc))

-- Empty row lists preserve the explicit width; zero requests and ragged rows are invalid.
example : WellFormed (2, [], 2) ∧ ¬WellFormed (2, [], 0) ∧ ¬WellFormed (2, [[true]], 1) := by
  simp [WellFormed]

example : consecutiveOnesSubmatrixDec [] = false := rfl

-- Even undecodable SAT inputs must be mapped to no-instances by the same reduction.
example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    (∀ x, Cslib.CookLevin.satDec x = consecutiveOnesSubmatrixDec (f x)) ∧
    consecutiveOnesSubmatrixDec (f []) = false := by
  obtain ⟨f, ht, h⟩ := satDec_polyManyOneRed_consecutiveOnesSubmatrix
  exact ⟨f, ht, h, (h []).symm.trans
    (Cslib.Complexity.DenseSAT.ToBinary.satDec_of_decodeCNF_eq_none rfl)⟩

end CSLibExtTest.Complexity.NPComplete.ConsecutiveOnesSubmatrix
