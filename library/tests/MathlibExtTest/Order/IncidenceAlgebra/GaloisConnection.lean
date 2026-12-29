/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Order.IncidenceAlgebra.GaloisConnection
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Order.Interval.Finset.Nat

open Finset IncidenceAlgebra

namespace MathlibExtTest.Order.IncidenceAlgebra.GaloisConnection

/-- The constant maps to bottom and top give a full fibre opposite an empty fibre. -/
example : ∑ x ∈ Icc (0 : Fin 3) 2, mu ℤ 0 x = 0 := by
  have h : GaloisConnection (fun _ : Fin 3 => (0 : Fin 2)) (fun _ => (2 : Fin 3)) :=
    fun x y => iff_of_true (Fin.zero_le y) (Fin.le_last x)
  simpa using sum_mu_eq_sum_mu_of_galoisConnection ℤ h 0 0

/-- On the unbounded chain of natural numbers, doubling is left adjoint to halving.
One point on the left corresponds to two terms on the right. -/
example : mu ℤ (1 : ℕ) 2 = ∑ y ∈ Icc (2 : ℕ) 4 with y / 2 = 1, mu ℤ y 4 := by
  have h : GaloisConnection (fun x : ℕ => x * 2) (fun y => y / 2) :=
    fun _ _ => (Nat.le_div_iff_mul_le Nat.zero_lt_two).symm
  have hf : (Icc 1 (4 / 2)).filter (fun x : ℕ => x * 2 = 4) = {2} := by decide
  simpa only [hf, sum_singleton] using sum_mu_eq_sum_mu_of_galoisConnection ℤ h 1 4

end MathlibExtTest.Order.IncidenceAlgebra.GaloisConnection
