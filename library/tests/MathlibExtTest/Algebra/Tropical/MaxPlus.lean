/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Tropical.MaxPlus
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Tests for the max-plus semiring

The operations and constants of the integer max-plus semiring, its agreement with the operations
that Mathlib has on `MaxTropical`, and products of matrices.
-/

open MaxTropical

/-! ### Operations and constants of `ℤ_max` -/

example (x y : IntMaxPlus) : untrop (x + y) = max (untrop x) (untrop y) := by simp
example (x y : IntMaxPlus) : untrop (x * y) = untrop x + untrop y := by simp
example : untrop (0 : IntMaxPlus) = ⊥ := by simp
example : untrop (1 : IntMaxPlus) = (0 : ℤ) := by simp

/-- The element of `ℤ_max` for an integer. -/
private def elt (z : ℤ) : IntMaxPlus := trop z

example : elt 2 + elt 5 = elt 5 := by decide
example : elt 2 * elt 5 = elt 7 := by decide
example : elt (-3) + 0 = elt (-3) := by decide
example : elt (-3) * 1 = elt (-3) := by decide

-- `-∞` is the zero, not the integer `0`, and it absorbs in a product.
example : elt 0 = 1 := by decide
example : elt 0 ≠ 0 := by decide
example (x : IntMaxPlus) : 0 * x = 0 := zero_mul x
example (x : IntMaxPlus) : x * 0 = 0 := mul_zero x

-- The sum is idempotent, so `ℤ_max` is not a ring.
example (x : IntMaxPlus) : x + x = x := add_self x
example : ¬∃ x : IntMaxPlus, elt 1 + x = 0 := by
  rintro ⟨x, hx⟩
  exact absurd (add_eq_zero_iff.1 hx).1 (by decide)

/-! ### The semiring structure extends the operations of Mathlib -/

section Agreement

variable {R : Type*} [LinearOrder R] [AddCommMonoid R] [IsOrderedAddMonoid R]

example : (instCommSemiringWithBot (R := R)).toAddCommMonoid = instAddCommMonoidOfOrderBot := by
  with_reducible_and_instances rfl
example : (instCommSemiringWithBot (R := R)).toMonoid = instMonoidOfAddMonoid := by
  with_reducible_and_instances rfl

end Agreement

example : CommSemiring IntMaxPlus := inferInstance
example : CommSemiring (MaxTropical (WithBot ℕ)) := inferInstance

/-! ### Products of matrices -/

example (A B : Matrix (Fin 2) (Fin 2) IntMaxPlus) (i j : Fin 2) :
    untrop ((A * B) i j) =
      max (untrop (A i 0) + untrop (B 0 j)) (untrop (A i 1) + untrop (B 1 j)) := by
  simp [untrop_matrix_mul_apply, Fin.univ_succ]

-- The diagonal entries are `max (1 + 0) (2 - 4)` and `max (-∞ + 5) (3 + 1)`.
example : !![elt 1, elt 2; 0, elt 3] * !![elt 0, elt 5; elt (-4), elt 1] =
    !![elt 1, elt 6; elt (-1), elt 4] := by decide

-- The identity matrix has the integer `0` on the diagonal and `-∞` elsewhere.
example : (1 : Matrix (Fin 2) (Fin 2) IntMaxPlus) = !![elt 0, 0; 0, elt 0] := by decide

-- Without a common index, the entry is `-∞`.
example (A : Matrix (Fin 1) (Fin 0) IntMaxPlus) (B : Matrix (Fin 0) (Fin 1) IntMaxPlus) :
    untrop ((A * B) 0 0) = ⊥ := by
  rw [untrop_matrix_mul_apply]
  rfl
