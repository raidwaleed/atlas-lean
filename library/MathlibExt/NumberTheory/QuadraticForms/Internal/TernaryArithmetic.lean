/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic.FinCases

/-!
# Three-coordinate arithmetic for the finite tests

These expressions expand only the three entries needed by the tests. Their
correctness lemmas relate them to the usual operations on matrices and vectors.
-/

open Matrix

@[expose] public section

namespace NumberTheory.QuadraticForms.Internal

local notation "Gram3" => Matrix (Fin 3) (Fin 3) ℤ
local notation "Vec3" => Fin 3 → ℤ

/- Assemble words of a fixed width, least significant first. -/
def packWords (width : ℕ) (xs : List ℕ) : ℕ := xs.foldr (fun lo hi => lo + (hi <<< width)) 0

namespace Receiver

/- A check of all three coordinates, with no dependence on a finite-set enumeration. -/
def every (f : Fin 3 → Bool) : Bool := f 0 && f 1 && f 2

/- The three-coordinate Boolean test is equivalent to universal quantification. -/
theorem every_iff (f : Fin 3 → Bool) : every f = true ↔ ∀ i, f i = true := by
  simp only [every, Bool.and_eq_true]
  constructor
  · rintro ⟨⟨h0,h1⟩,h2⟩ i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
  · exact fun h => ⟨⟨h 0,h 1⟩,h 2⟩

/- Expanded arithmetic in a classification certificate. -/
def det (M : Gram3) : ℤ :=
  M 0 0 * M 1 1 * M 2 2 - M 0 0 * M 1 2 * M 2 1 - M 0 1 * M 1 0 * M 2 2 +
    M 0 1 * M 1 2 * M 2 0 + M 0 2 * M 1 0 * M 2 1 - M 0 2 * M 1 1 * M 2 0

theorem det_eq (M : Gram3) : det M = M.det := by rw [det, det_fin_three]

/- Expanded arithmetic in a classification certificate. -/
def row (M : Gram3) (x : Vec3) (i : Fin 3) : ℤ :=
  M i 0 * x 0 + M i 1 * x 1 + M i 2 * x 2

theorem row_eq (M : Gram3) (x : Vec3) (i : Fin 3) : row M x i = (M *ᵥ x) i := by
  simp only [row, mulVec, dotProduct, Fin.sum_univ_three]

/- Expanded arithmetic in a classification certificate. -/
def val (M : Gram3) (x : Vec3) : ℤ :=
  x 0 * row M x 0 + x 1 * row M x 1 + x 2 * row M x 2

theorem val_eq (M : Gram3) (x : Vec3) : val M x = x ⬝ᵥ M *ᵥ x := by
  simp only [val, row_eq, dotProduct, Fin.sum_univ_three]

theorem row_fun (M : Gram3) (v : Vec3) : row M v = M *ᵥ v := funext (row_eq M v)

end Receiver

namespace Keys

def dot (x y : Vec3) : ℤ := x 0 * y 0 + x 1 * y 1 + x 2 * y 2

theorem dot_eq (x y : Vec3) : dot x y = x ⬝ᵥ y := by
  simp only [dot, dotProduct, Fin.sum_univ_three]

end Keys

end NumberTheory.QuadraticForms.Internal
