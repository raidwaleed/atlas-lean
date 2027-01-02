/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Coding.SyndromeInjectivity
import Mathlib.Algebra.Field.ZMod

/-!
# Test for distinct syndromes below half the minimum weight

* The repetition code of length `3` over the field with two elements has minimum weight `3`, so the
  words of weight at most `1` have distinct syndromes under its parity-check matrix.
-/

open Cslib.CodingTheory Cslib.CodingTheory.LinearCode

example : Set.InjOn (syndrome (!![1, 1, 0; 0, 1, 1] : Matrix (Fin 2) (Fin 3) (ZMod 2)))
    {e | hammingNorm e ≤ 1} := by
  refine injOn_syndrome_of_two_mul_add_one_le _ 1 fun c hc hne => ?_
  rw [mem_ofParityCheck] at hc
  revert c
  decide
