/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.GeomSumGCD

/-! # Boundary cases for integer geometric sums -/

open Finset MathlibExt

-- An empty sum is outside the positive-length theorem and has gcd `|q - 1|`.
example (q : ℤ) : Int.gcd (∑ j ∈ range 0, q ^ j) (q - 1) = (q - 1).natAbs := by simp

-- At ratio one no division is involved.
example (n : ℕ) (hn : 1 ≤ n) :
    let s := ∑ j ∈ range n, (1 : ℤ) ^ j
    s = n ∧ Int.gcd s 0 = n := by
  simpa only [sub_self] using (gcd_geom_sum_sub_one 1 n hn).2.1 rfl

-- At ratio zero the constant term survives.
example (n : ℕ) (hn : 1 ≤ n) : (∑ j ∈ range n, (0 : ℤ) ^ j) = 1 := by
  rw [(gcd_geom_sum_sub_one 0 n hn).2.2.2.2 (by decide), zero_pow (Nat.ne_of_gt hn)]
  decide

-- The quotient can be negative even when the coprimality criterion applies.
example :
    let s := ∑ j ∈ range 4, (-2 : ℤ) ^ j
    s = -5 ∧ IsCoprime s (-3) := by
  have h := gcd_geom_sum_sub_one (-2) 4 (by decide)
  exact ⟨h.2.2.2.2 (by decide), h.2.2.1 (by decide)⟩
