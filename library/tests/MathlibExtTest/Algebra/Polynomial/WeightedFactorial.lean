/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Polynomial.WeightedFactorial
import Mathlib.Tactic.NormNum

open MathlibExt Polynomial

-- A negative constant weight and a vanishing top weight need no endpoint assumptions.
example :
    let a (j : ℕ) : ℤ := if j = 0 then -1 else 0
    let f := ∑ j ∈ Finset.range 3, C ((a j : ℚ) * Nat.choose 4 (2 - j) / j.factorial) * X ^ j
    let G := C (2 : ℚ) * f
    G.coeff 2 = 0 ∧ G.coeff 0 = -12 := by
  intro a f G
  obtain ⟨_, _, ht, hz, _⟩ := weighted_binomial_integral_polynomial 2 a (by decide)
  change G.coeff 2 = ↑(a 2) at ht
  change G.coeff 0 = ↑(a 0 * ∏ k ∈ Finset.Icc (3 : ℕ) 4, (k : ℤ)) at hz
  rw [ht, hz, show Finset.Icc 3 4 = ({3, 4} : Finset ℕ) by decide]
  norm_num [a]
