/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Tactic.NormNum.Prime
import MathlibExt.NumberTheory.LucasLehmerSixFifthSeed

/-! # Tests for `MathlibExt.NumberTheory.LucasLehmerSixFifthSeed` -/

namespace MathlibExtTest.NumberTheory.LucasLehmerSixFifthSeed

open MetaMathlibExt

-- Positive test (`n % 4 = 3`): certify `M_3 = 7` is prime via `n - 2 = 1` iteration from `6/5`.
example : (mersenne 3).Prime :=
  ((mersenne_prime_iff_lucasLehmer_six_div_five (n := 3) (by decide)).1 (by decide)).mpr (by
    decide)

-- Positive test (`n % 4 = 1`): certify `M_5 = 31` is prime via `n - 3 = 2` iterations from `6/5`.
example : (mersenne 5).Prime :=
  ((mersenne_prime_iff_lucasLehmer_six_div_five (n := 5) (by decide)).2 (by decide)).mpr (by
    decide)

-- Positive test (`n % 4 = 3`): certify `M_7 = 127` is prime via `n - 2 = 5` iterations from `6/5`.
example : (mersenne 7).Prime :=
  ((mersenne_prime_iff_lucasLehmer_six_div_five (n := 7) (by decide)).1 (by decide)).mpr (by
    decide)

-- Positive test: forward direction for `M_5 = 31` (`n % 4 = 1`).
example : (fun x : ZMod (mersenne 5) => x ^ 2 - 2)^[5 - 3] (6 * 5⁻¹) = 0 :=
  ((mersenne_prime_iff_lucasLehmer_six_div_five (n := 5) (by decide)).2 (by decide)).mp (by
    norm_num [mersenne])

-- Positive test: exercise the carried-over companion sequence values `lehmerV_two_neg_one`.
example : lehmerV 2 (-1) 2 = 4 ∧ lehmerV 2 (-1) 4 = 14 ∧ lehmerV 2 (-1) 8 = 194 :=
  lehmerV_two_neg_one

-- Negative test (`n % 4 = 1` composite): `M_9 = 511` is composite, so the `n - 3` iterate is ≠ 0.
example : (fun x : ZMod (mersenne 9) => x ^ 2 - 2)^[9 - 3] (6 * 5⁻¹) ≠ 0 := by
  have hcomp : ¬ (mersenne 9).Prime := by norm_num [mersenne]
  exact mt ((mersenne_prime_iff_lucasLehmer_six_div_five (n := 9) (by decide)).2 (by decide)).mpr
    hcomp

-- Negative test (`n % 4 = 3` composite): `M_11 = 2047` is composite, so the `n - 2` iterate is ≠ 0.
example : (fun x : ZMod (mersenne 11) => x ^ 2 - 2)^[11 - 2] (6 * 5⁻¹) ≠ 0 := by
  have hcomp : ¬ (mersenne 11).Prime := by norm_num [mersenne]
  exact mt ((mersenne_prime_iff_lucasLehmer_six_div_five (n := 11) (by decide)).1 (by decide)).mpr
    hcomp

-- Negative / shift test: at `n = 5` (`n % 4 = 1`), `n - 2` iterations do not vanish.
example : (fun x : ZMod (mersenne 5) => x ^ 2 - 2)^[5 - 2] (6 * 5⁻¹) ≠ 0 := by
  decide

-- Negative / shift test: at `n = 7` (`n % 4 = 3`), `n - 3` iterations do not vanish.
example : (fun x : ZMod (mersenne 7) => x ^ 2 - 2)^[7 - 3] (6 * 5⁻¹) ≠ 0 := by
  decide

-- Edge case (`3 ≤ n` hypothesis necessity): `n = 1` gives `1 % 4 = 1` and `0` in `ZMod 1`,
-- yet `M_1 = 1` is not prime.
example : ¬ (mersenne 1).Prime ∧
    (fun x : ZMod (mersenne 1) => x ^ 2 - 2)^[1 - 3] (6 * 5⁻¹) = 0 := by
  decide

-- Edge case (`n % 4` oddness): at `n = 4` (`n % 4 = 0`), `5` divides `M_4 = 15` and is not a unit.
example : (5 : ZMod (mersenne 4)) * 5⁻¹ ≠ 1 := by
  decide

end MathlibExtTest.NumberTheory.LucasLehmerSixFifthSeed
