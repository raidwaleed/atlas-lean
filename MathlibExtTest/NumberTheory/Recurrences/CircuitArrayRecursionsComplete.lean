/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Recurrences.CircuitArrayRecursionsComplete
import Mathlib.Tactic.NormNum

open Polynomial MetaMathlibExt

namespace MathlibExtTest.NumberTheory.Recurrences.CircuitArrayRecursionsComplete

/-- Positive test for `annihilatesSeq_X_sub_C_pow`: `X - C 3` annihilates `s ↦ 3 ^ s` over `ℚ`. -/
example : AnnihilatesSeq (X - C (3 : ℚ)) (fun s => (3 : ℚ) ^ s) :=
  annihilatesSeq_X_sub_C_pow (3 : ℚ)

/-- Positive test for `annihilatesSeq_X_sub_C_pow` with a negative rational base `-5 / 2`. -/
example : AnnihilatesSeq (X - C (-5 / 2 : ℚ)) (fun s => (-5 / 2 : ℚ) ^ s) :=
  annihilatesSeq_X_sub_C_pow (-5 / 2 : ℚ)

/-- Negative boundary test: `X - C c` does NOT annihilate `s ↦ d ^ s` when `c ≠ d`.
For `c = 3` and `d = 2` over `ℚ`, `(E - 3)(2 ^ s)` at `s = 0` equals `2 - 3 = -1 ≠ 0`. -/
example : ¬ AnnihilatesSeq (X - C (3 : ℚ)) (fun s => (2 : ℚ) ^ s) := by
  intro h
  have h0 := h 0
  have hsupp : (X - C (3 : ℚ)).support = {0, 1} := by
    ext n
    simp only [Polynomial.mem_support_iff, Finset.mem_insert, Finset.mem_singleton]
    rcases n with _ | _ | n
    · norm_num
    · norm_num
    · simp [Polynomial.coeff_X]
  rw [Polynomial.sum_def, hsupp, Finset.sum_pair (by decide)] at h0
  norm_num [Polynomial.coeff_X, Polynomial.coeff_C] at h0

end MathlibExtTest.NumberTheory.Recurrences.CircuitArrayRecursionsComplete
