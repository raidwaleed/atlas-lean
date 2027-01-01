/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.ReducedComplexities

open MathlibExt.Combinatorics.ReducedComplexitiesWanted

example : muWord [] = [] ∧ alternations [] = 0 := by decide

example (a : Bool) : alternations (muWord [a]) = 1 := by
  cases a <;> decide

-- Equal letters give an extra alternation between blocks; different letters give none.
example : alternations (muWord [true, true]) = 3 := by decide
example : alternations (muWord [true, false]) = 2 := by decide

example : muWord [false, true, true] = [false, true, true, false, true, false] := rfl

example : redWord [false, false, true, true, false] = [false, true, false] := by decide

-- The public rules from another file: between opposite letters the middle one doesn't count,
-- and a prepended letter adds one letter to the reduction exactly when it differs from the next.
example (b : Bool) (w : List Bool) :
    redWord (false :: b :: true :: w) = false :: redWord (true :: w) :=
  redWord_skip_middle false b true w rfl

example (w : List Bool) (k : ℕ) (h : redWord (false :: w) = List.iterate Bool.not false k) :
    redWord (true :: false :: w) = List.iterate Bool.not true (k + 1) := by
  simpa using redWord_cons_iterate true false w k h

-- Neighbouring even indices have opposite letters.
example (j : ℕ) : paperfoldingSeq (2 * (j + 1)) = !paperfoldingSeq (2 * j) :=
  paperfoldingSeq_even_add j 1 rfl

example : (List.range 8).map paperfoldingSeq =
    [false, false, true, false, false, true, true, false] := by decide +kernel
