/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.IntegralHeightDescent
import Mathlib.Algebra.Group.Subgroup.ZPowers.Lemmas
import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.Tactic.Ring

-- The square height on the integers, at the smallest allowed multiplier.
example (H : ℕ) : {x : ℤ | x.natAbs ^ 2 ≤ H}.Finite := by
  have hfin : Finite (ℤ ⧸ (zsmulAddGroupHom (α := ℤ) 3).range) := by
    change Finite (ℤ ⧸ (nsmulAddMonoidHom (α := ℤ) 3).range)
    rw [Int.range_nsmulAddMonoidHom]
    exact Finite.of_equiv (ZMod 3) (Int.quotientZMultiplesNatEquivZMod 3).symm.toEquiv
  refine (IntegralHeightDescent.finite_balls_and_free (fun x : ℤ => x.natAbs ^ 2) 3
    le_rfl ?_ ?_ ?_ hfin).1 H
  · intro x
    simp
  · intro x y
    apply Nat.cast_injective (R := ℤ)
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Int.natAbs_pow_two]
    ring
  · intro n x
    simp [Int.natAbs_mul, mul_pow]
