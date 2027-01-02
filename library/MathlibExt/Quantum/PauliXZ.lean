/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.ZMod.Basic

import Mathlib.Algebra.CharP.Two

/-!
# Pauli XZ operators

Pauli operators `X^a Z^b` in the computational basis, as matrices indexed by bitstrings,
with the product phase rule, and the fact about bitstrings `Fin n → ZMod 2` that their users
share: two add up to `0` exactly when they are equal. CSS code construction is not included
here.
-/

@[expose] public section

namespace MathlibExt.Quantum.PauliXZ

/-- Pauli `X^a Z^b` operator in the computational basis. Basis states are bitstrings
`x : Fin n → ZMod 2`; the matrix sends `x` to `x + a` with phase `(-1) ^ (b ⬝ᵥ x)`, where
the dot product is over `ZMod 2` and read through `ZMod.val`. -/
noncomputable def pauliXZ {n : ℕ} (a b : Fin n → ZMod 2) :
    Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ :=
  Matrix.of fun y x => if y = x + a then (-1 : ℂ) ^ (b ⬝ᵥ x).val else 0

@[simp]
theorem pauliXZ_apply {n : ℕ} (a b y x : Fin n → ZMod 2) :
    pauliXZ a b y x = if y = x + a then (-1 : ℂ) ^ (b ⬝ᵥ x).val else 0 :=
  rfl

/-- **Signs of sums in $\mathbb{Z}/2$.** For $s, t \in \mathbb{Z}/2$,
$(-1)^{s + t} = (-1)^s (-1)^t$, with exponents read as natural numbers.

Source: derived here. -/
theorem neg_one_pow_val_add (s t : ZMod 2) :
    (-1 : ℂ) ^ (s + t).val = (-1 : ℂ) ^ s.val * (-1 : ℂ) ^ t.val := by
  rw [ZMod.val_add, ← neg_one_pow_eq_pow_mod_two, pow_add]

/-- Product of Pauli operators: `X^a Z^b` times `X^a' Z^b'` is
`X^(a + a') Z^(b + b')` with the phase `(-1) ^ (b ⬝ᵥ a')`. -/
theorem pauliXZ_mul {n : ℕ} (a b a' b' : Fin n → ZMod 2) :
    pauliXZ a b * pauliXZ a' b'
      = (-1 : ℂ) ^ (b ⬝ᵥ a').val • pauliXZ (a + a') (b + b') := by
  ext y x
  rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
  simp only [pauliXZ_apply, mul_ite_zero, Fintype.sum_ite_eq']
  rw [ite_zero_mul, add_assoc, add_comm a' a]
  rw [← neg_one_pow_val_add, ← neg_one_pow_val_add, dotProduct_add, add_dotProduct,
    add_comm (b ⬝ᵥ x), add_assoc]

/-! ### Bitstrings -/

/-- Two bitstrings `a, a' : Fin n → ZMod 2` add up to `0` exactly when they are equal. -/
theorem bitstring_add_eq_zero_iff {n : ℕ} (a a' : Fin n → ZMod 2) : a + a' = 0 ↔ a = a' := by
  simp only [funext_iff, Pi.add_apply, Pi.zero_apply, CharTwo.add_eq_zero]

end MathlibExt.Quantum.PauliXZ

end
