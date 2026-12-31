/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Ring.MatrixRingPresentation
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.RingTheory.TwoSidedIdeal.Kernel

/-! # Tests for the presentation of the integer matrix ring -/

open MatrixRingPresentation

private noncomputable abbrev gen (i : Fin 2) :=
  (relationIdeal 4).ringCon.mk' (FreeAlgebra.ι ℤ i)

local notation "x" => gen 0
local notation "y" => gen 1

-- The final exponent is retained even when it differs from both other exponents.
example : x * y ^ 2 * x ^ 3 = y * x ^ 3 ∧ y ^ 3 * x ^ 2 * y = y ^ 3 * x := by
  simpa [gen] using threeBlockWords (n := 4) (by decide) 1 2 3 (by decide)

example : x ^ 2 * y * x = x ^ 2 ∧ y * x * y ^ 2 = y ^ 2 := by
  simpa [gen] using threeBlockWords (n := 4) (by decide) 2 1 1 (by decide)

example : x * y * x = x ∧ y * x * y = y := by
  simpa [gen] using threeBlockWords (n := 4) (by decide) 1 1 1 (by decide)

-- The isomorphism sends the two generators to the two shifts.
private theorem images : ∃ Φ : (relationIdeal 2).ringCon.Quotient ≃+* Matrix (Fin 2) (Fin 2) ℤ,
    Φ ((relationIdeal 2).ringCon.mk' (FreeAlgebra.ι ℤ 0)) = !![0, 1; 0, 0] ∧
      Φ ((relationIdeal 2).ringCon.mk' (FreeAlgebra.ι ℤ 1)) = !![0, 0; 1, 0] := by
  obtain ⟨Φ, h⟩ := exists_ringEquiv_matrix (le_refl 2)
  refine ⟨Φ, (h _).trans ?_, (h _).trans ?_⟩ <;> rw [FreeAlgebra.lift_ι_apply] <;> decide

-- So the quotient is not commutative.
example : (relationIdeal 2).ringCon.mk' (FreeAlgebra.ι ℤ 0) *
      (relationIdeal 2).ringCon.mk' (FreeAlgebra.ι ℤ 1) ≠
    (relationIdeal 2).ringCon.mk' (FreeAlgebra.ι ℤ 1) *
      (relationIdeal 2).ringCon.mk' (FreeAlgebra.ι ℤ 0) := fun e ↦ by
  obtain ⟨Φ, hx, hy⟩ := images
  have := congrArg Φ e
  rw [map_mul, map_mul, hx, hy] at this
  exact absurd this (by decide)

-- The three relations generate the whole kernel of the substitution.
example {n : ℕ} (hn : 2 ≤ n) (f : FreeAlgebra ℤ (Fin 2))
    (hf : let U : Matrix (Fin n) (Fin n) ℤ := .of fun i j ↦ if i.val + 1 = j.val then 1 else 0
      FreeAlgebra.lift ℤ ![U, U.transpose] f = 0) : f ∈ relationIdeal n := by
  obtain ⟨Φ, h⟩ := exists_ringEquiv_matrix hn
  rw [← TwoSidedIdeal.ker_ringCon_mk' (relationIdeal n), TwoSidedIdeal.mem_ker]
  exact Φ.injective ((h f).trans (hf.trans (map_zero Φ).symm))

-- Beyond the last column, and before the first column, the shifted element is zero.
example : (x ^ 3 - y * x ^ 4) * x = 0 ∧ (1 - y * x) * y = 0 := by
  have h (j : ℤ) (hj : 0 ≤ j ∧ j < 4) :=
    monomialDifference_shift (n := 4) (by decide) (i := 0) (j := j) (by decide) hj
  exact ⟨by simpa [gen] using (h 3 (by decide)).1, by simpa [gen] using (h 0 (by decide)).2.1⟩

-- The first matrix unit is idempotent, and different units can have product zero.
example : (1 - y * x) * (1 - y * x) = 1 - y * x ∧
    (1 - y * x) * (y - y ^ 2 * x) = 0 := by
  constructor
  · simpa [gen] using monomialDifference_mul (n := 4) (by decide) 0 0 0 0
  · simpa [gen] using monomialDifference_mul (n := 4) (by decide) 0 0 1 0

-- The substitution sends the product of the two letters to the matrix unit at `(0, 0)`.
example : let s := FreeAlgebra.ι ℤ false
    let t := FreeAlgebra.ι ℤ true
    let J := TwoSidedIdeal.span {s ^ 2, t ^ 2, s * t + t ^ (2 - 1) * s ^ (2 - 1) - 1}
    ∃ Φ : J.ringCon.Quotient →+* Matrix (Fin 2) (Fin 2) ℤ,
      Φ (J.ringCon.mk' (s * t)) = !![1, 0; 0, 0] := by
  obtain ⟨Φ, h⟩ := IntegerMatrixRingPresentation.exists_shiftSubstitution 2 le_rfl
  refine ⟨Φ, (h _).trans ?_⟩
  rw [map_mul, FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply]
  decide
