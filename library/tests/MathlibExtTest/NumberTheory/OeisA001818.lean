/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.NumberTheory.OeisA001818
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases

open MathlibExt.NumberTheory.OeisA001818Wanted

-- The smallest odd prime: the matrix is `!![1, -3; 3, 1]` modulo `9`.
example : Matrix.permanent !![(1 : ZMod (3 ^ 2)), -3; 3, 1] = 1 := by
  have h : Matrix.permanent (fun i j : Fin 2 => (fEntry (i.val + 1) (j.val + 1) : ZMod (3 ^ 2))) =
      (a 1 : ZMod (3 ^ 2)) := conjecture2_holds 3 (by decide) (by decide)
  rw [show (a 1 : ZMod (3 ^ 2)) = 1 by decide] at h
  refine (congrArg Matrix.permanent (Matrix.ext fun i j => ?_)).trans h
  fin_cases i <;> fin_cases j <;> decide +kernel

-- For `p = 5` the entries `±5 / 3` are nonzero multiples of `5`, so the modulus `p ^ 2` matters.
example : Matrix.permanent !![(1 : ZMod (5 ^ 2)), -3, -2, 15; 3, 1, -5, -3; 2, 5, 1, -7;
    10, 3, 7, 1] = 9 := by
  have h : Matrix.permanent (fun i j : Fin 4 => (fEntry (i.val + 1) (j.val + 1) : ZMod (5 ^ 2))) =
      (a 2 : ZMod (5 ^ 2)) := conjecture2_holds 5 (by decide) (by decide)
  rw [show (a 2 : ZMod (5 ^ 2)) = 9 by decide] at h
  refine (congrArg Matrix.permanent (Matrix.ext fun i j => ?_)).trans h
  fin_cases i <;> fin_cases j <;> decide +kernel

-- At `p = 7` the value `(5!!) ^ 2 = 225` is reduced modulo `49`.
example : Matrix.permanent (fun i j : Fin 6 =>
    (fEntry (i.val + 1) (j.val + 1) : ZMod (7 ^ 2))) = 29 := by
  have h : _ = (a 3 : ZMod (7 ^ 2)) := conjecture2_holds 7 (by decide) (by decide)
  exact h.trans (by decide)
