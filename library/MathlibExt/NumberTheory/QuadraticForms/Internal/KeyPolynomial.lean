/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticForms.Internal.NormaliseKeys
import Mathlib.Tactic.Ring

/-!
# A scalar polynomial for the bordered determinant

The two signed coordinates have fixed offsets throughout a search. Expand the
quadratic once, collecting its positive and negative terms separately. Natural
subtraction then discards all nonpositive determinants in the same operation.
-/

open Matrix

@[expose] public section

namespace NumberTheory.QuadraticForms.Internal.Folded

local notation "Gram" => Matrix (Fin 3) (Fin 3) ℤ

def side (f : ℤ → ℕ) (U : Gram) (d r s : ℤ) (x y z t : ℕ) : ℕ :=
  let a := U 0 0
  let b := U 1 1
  let c := U 2 2
  let u := U 0 1 + U 1 0
  let v := U 0 2 + U 2 0
  let w := U 1 2 + U 2 1
  f (2 * d) * t + f (-(b*r*r + c*s*s + w*r*s)) +
    x * (f (u*r + v*s) + f (-a) * x + f (-u) * y + f (-v) * z) +
    y * (f (2*b*r + w*s) + f (-b) * y + f (-w) * z) +
    z * (f (2*c*s + w*r) + f (-c) * z)

def polynomial (T : Gram) (r s : ℤ) (x y z t : ℕ) : ℕ :=
  let U := Keys.adj T
  let d := Receiver.det T
  side Int.toNat U d r s x y z t - side (fun a => (-a).toNat) U d r s x y z t

private theorem eval (U : Gram) (d r s : ℤ) (x y z t : ℕ) :
    let b := ![(x : ℤ), (y : ℤ) - r, (z : ℤ) - s]
    (side Int.toNat U d r s x y z t : ℤ) -
      (side (fun a => (-a).toNat) U d r s x y z t : ℤ) =
        2 * (t : ℤ) * d - b ⬝ᵥ U *ᵥ b := by
  have split (a : ℤ) : (a.toNat : ℤ) = a + ((-a).toNat : ℤ) := by omega
  dsimp only [side]
  simp only [Nat.cast_add, Nat.cast_mul, dotProduct, mulVec, Fin.sum_univ_three]
  rw [split (2*d), split (-(U 1 1*r*r + U 2 2*s*s + (U 1 2 + U 2 1)*r*s)),
    split ((U 0 1 + U 1 0)*r + (U 0 2 + U 2 0)*s), split (-U 0 0),
    split (-(U 0 1 + U 1 0)), split (-(U 0 2 + U 2 0)),
    split (2*U 1 1*r + (U 1 2 + U 2 1)*s), split (-U 1 1), split (-(U 1 2 + U 2 1)),
    split (2*U 2 2*s + (U 1 2 + U 2 1)*r), split (-U 2 2)]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  rw [show vecHead (vecTail ![(y : ℤ) - r, (z : ℤ) - s]) = (z : ℤ) - s from rfl]
  ring

theorem polynomial_eq (T : Gram) (r s : ℤ) (x y z t : ℕ) :
    polynomial T r s x y z t =
      (Extension.mk T ![(x : ℤ), (y : ℤ) - r, (z : ℤ) - s] t).discriminant.toNat := by
  have h := eval (Keys.adj T) (Receiver.det T) r s x y z t
  unfold polynomial Extension.discriminant
  dsimp only at h ⊢
  rw [Keys.adj_eq, Receiver.det_eq] at h ⊢
  omega

end NumberTheory.QuadraticForms.Internal.Folded
