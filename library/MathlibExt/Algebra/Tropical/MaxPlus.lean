/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Group.Int
public import Mathlib.Algebra.Tropical.Basic
public import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.Tropical.BigOperators

/-!
# The max-plus semiring

For a linearly ordered commutative additive monoid `R`, Mathlib's `MaxTropical (WithBot R)` is `R`
with a least element `⊥`, read as `-∞`. Its sum is the maximum, its product is the addition of `R`
with `-∞` absorbing, its zero is `-∞` and its one is the zero of `R`: see `MaxTropical.untrop_add`,
`MaxTropical.untrop_mul`, `MaxTropical.untrop_zero` and `MaxTropical.untrop_one`. This file shows
that they form a commutative semiring, as `MinTropical.instCommSemiring` does for the minimum.

## Main definitions and results

* `MaxTropical.instCommSemiringWithBot`: the max-plus semiring;
* `MaxTropical.untrop_matrix_mul_apply`: an entry of a product of matrices is a maximum of sums;
* `IntMaxPlus`: the integer max-plus semiring `ℤ_max`.
-/

@[expose] public section

namespace MaxTropical

/-- **The max-plus semiring.** Let `R` be a commutative additive monoid with a linear order that
addition preserves. Then `R ∪ {-∞}` is a commutative semiring whose sum is the maximum and whose
product is the addition of `R`, extended by `-∞ + x = x + -∞ = -∞`. Its zero is `-∞` and its one
is the zero of `R`. -/
instance instCommSemiringWithBot {R : Type*} [LinearOrder R] [AddCommMonoid R]
    [IsOrderedAddMonoid R] : CommSemiring (MaxTropical (WithBot R)) where
  zero_mul _ := untrop_injective (by simp)
  mul_zero _ := untrop_injective (by simp)

/-- **Products of max-plus matrices.** Let the entries lie in a linear order `R` with a least
element and an addition, such as `ℤ ∪ {-∞}`. Then the entry of `A * B` in row `i` and column `j` is
`max_k (A i k + B k j)`, the maximum over the common index `k`. If there is no such index, the entry
is the least element. -/
theorem untrop_matrix_mul_apply {l m n R : Type*} [Fintype m] [LinearOrder R] [OrderBot R] [Add R]
    (A : Matrix l m (MaxTropical R)) (B : Matrix m n (MaxTropical R)) (i : l) (j : n) :
    untrop ((A * B) i j) = Finset.univ.sup fun k ↦ untrop (A i k) + untrop (B k j) := by
  rw [Matrix.mul_apply, Finset.untrop_sum']
  rfl

end MaxTropical

/-- **The integer max-plus semiring** `ℤ_max = ℤ ∪ {-∞}`. The sum of two elements is their
maximum and their product is their ordinary sum, with `-∞` absorbing. The semiring zero is `-∞`
and the semiring one is the integer `0`. -/
abbrev IntMaxPlus : Type := MaxTropical (WithBot ℤ)
