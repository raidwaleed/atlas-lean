/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Recurrences.FibonacciIntegerFactorialComplete
import Mathlib.Tactic.NormNum

/-!
# Tests for `MathlibExt.NumberTheory.Recurrences.FibonacciIntegerFactorialComplete`
-/

set_option autoImplicit false

namespace MathlibExtTest.NumberTheory.Recurrences.FibonacciIntegerFactorialComplete

open MetaMathlibExt

/-- Positive test for `factorial_mem_fibonacciIntegers_iff` at the sharp boundary `n = 36`. -/
example : ∃ u ∈ Subgroup.closure {u : ℚˣ | ∃ m : ℕ, 0 < m ∧ (u : ℚ) = Nat.fib m},
    (u : ℚ) = Nat.factorial 36 :=
  (factorial_mem_fibonacciIntegers_iff 36).mpr (by omega)

/-- Positive nonzero test for `factorial_mem_fibonacciIntegers_iff` at `n = 10`. -/
example : ∃ u ∈ Subgroup.closure {u : ℚˣ | ∃ m : ℕ, 0 < m ∧ (u : ℚ) = Nat.fib m},
    (u : ℚ) = Nat.factorial 10 :=
  (factorial_mem_fibonacciIntegers_iff 10).mpr (by omega)

/-- Boundary test for `factorial_mem_fibonacciIntegers_iff` at `n = 37`:
`37!` is not a Fibonacci integer. -/
example : ¬ ∃ u ∈ Subgroup.closure {u : ℚˣ | ∃ m : ℕ, 0 < m ∧ (u : ℚ) = Nat.fib m},
    (u : ℚ) = Nat.factorial 37 := by
  rw [factorial_mem_fibonacciIntegers_iff]
  omega

/-- Positive test for `card_padicValRat_fibDelta_eq_one_lt` at `p = 37` (`z(37) = 19 > 12`). -/
example {n : ℕ} (hn : 37 ≤ n) (I J : Multiset ℕ)
    (hI : ∀ a ∈ I, 3 ≤ a ∧ a ≠ 6 ∧ a ≠ 12) (hJ : ∀ b ∈ J, 3 ≤ b ∧ b ≠ 6 ∧ b ≠ 12)
    (hIJ : ∀ a ∈ I, ∀ b ∈ J, a ≠ b)
    (hfact : (n.factorial : ℚ) =
      (I.map fibCyclotomicValue).prod / (J.map fibCyclotomicValue).prod)
    (hz37 : 12 < fibEntryPoint 37) :
    ((J.filter fun m => padicValRat 37 (fibCyclotomicValue m / fibPrimitivePart m) = 1).card : ℚ) <
      2 * n / (fibEntryPoint 37 * 37 * ((37 : ℚ) - 2)) :=
  card_padicValRat_fibDelta_eq_one_lt hn I J hI hJ hIJ hfact (by decide) hz37

/-- Negative boundary test for `card_padicValRat_fibDelta_eq_one_lt`:
when the entry-point hypothesis `12 < fibEntryPoint p` fails at `p = 2` (`fibEntryPoint 2 = 3`),
the right-hand side `2 * n / (fibEntryPoint 2 * 2 * (2 - 2))` evaluates to `0`, so the strict
inequality `card < 0` fails for every `n ≥ 37` and every multiset `J`. -/
example (n : ℕ) (J : Multiset ℕ) :
    ¬ (((J.filter fun m =>
        padicValRat 2 (fibCyclotomicValue m / fibPrimitivePart m) = 1).card : ℚ) <
      2 * n / (fibEntryPoint 2 * 2 * ((2 : ℚ) - 2))) := by
  have hzero : 2 * (n : ℚ) / (fibEntryPoint 2 * 2 * ((2 : ℚ) - 2)) = 0 := by
    simp
  rw [hzero]
  exact not_lt_of_ge (Nat.cast_nonneg _)

end MathlibExtTest.NumberTheory.Recurrences.FibonacciIntegerFactorialComplete
