/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Decidability.MatrixReachability
import MathlibExt.Algebra.Tropical.MaxPlus
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Tests for matrix, vector and scalar reachability over a semiring

Any semiring: no generator, one generator, size zero, and the problems with a fixed number of
generators and size. The natural numbers: the order of the factors, rows and columns, and the
excluded empty word. The integer max-plus semiring: the three problems and mortality. The integers:
the agreement with the problems for integer matrices.
-/

open Cslib.Decidability Cslib.Decidability.MatrixReachability
open Matrix

/-! ### Any semiring -/

section General

variable {S n : Type*} [Semiring S] [Fintype n]

/-- Without generators nothing is reachable, not even the identity matrix. -/
example (A : Fin 0 → Matrix n n S) (M : Matrix n n S) : ¬MatrixReachable A M := by
  simp [MatrixReachable, Subsemigroup.notMem_bot]

example (A : Fin 0 → Matrix n n S) (α η : n → S) : ¬VectorReachable A α η := by
  simp [VectorReachable, MatrixReachable, Subsemigroup.notMem_bot]

example (A : Fin 0 → Matrix n n S) (α β : n → S) (γ : S) : ¬ScalarReachable A α β γ := by
  simp [ScalarReachable, MatrixReachable, Subsemigroup.notMem_bot]

/-- One generator reaches exactly its powers with a positive exponent. -/
example [DecidableEq n] (A M : Matrix n n S) :
    MatrixReachable (fun _ : Fin 1 ↦ A) M ↔ ∃ k ≥ 1, A ^ k = M := by
  rw [matrixReachable_iff_exists_word]
  constructor
  · rintro ⟨w, hw, h⟩
    exact ⟨w.length, List.length_pos_iff.2 hw, by simpa using h⟩
  · rintro ⟨k, hk, h⟩
    exact ⟨List.replicate k 0, by simpa using Nat.one_le_iff_ne_zero.1 hk, by simpa using h⟩

/-- A reached matrix carries a row to a reached row, and a reached row and a column give a reached
scalar. -/
example {ι : Type*} (A : ι → Matrix n n S) (M : Matrix n n S) (α : n → S)
    (h : MatrixReachable A M) : VectorReachable A α (α ᵥ* M) :=
  ⟨M, h, rfl⟩

example {ι : Type*} (A : ι → Matrix n n S) (α β η : n → S) (h : VectorReachable A α η) :
    ScalarReachable A α β (η ⬝ᵥ β) :=
  let ⟨P, hP, hη⟩ := h
  ⟨P, hP, by rw [hη]⟩

/-- For size zero there is only one matrix, and any generator reaches it. -/
example (r : ℕ) (A : Fin (r + 1) → Matrix (Fin 0) (Fin 0) S) (M : Matrix (Fin 0) (Fin 0) S) :
    MReach S (r + 1) 0 (A, M) :=
  (matrixReachable_iff_exists_word A M).2 ⟨[0], by simp, Subsingleton.elim _ _⟩

variable (r : ℕ) (d : ℕ+) (A : Fin r → Matrix (Fin d) (Fin d) S) (M : Matrix (Fin d) (Fin d) S)
  (α β η : Fin d → S) (γ : S)

example : WithDimension (MReach S r) ⟨d, A, M⟩ ↔ MatrixReachable A M := Iff.rfl
example : WithDimension (VReach S r) ⟨d, A, α, η⟩ ↔ VectorReachable A α η := Iff.rfl
example : WithDimension (SReach S r) ⟨d, A, α, β, γ⟩ ↔ ScalarReachable A α β γ := Iff.rfl

end General

/-! ### The natural numbers -/

/-- Two unitriangular matrices that do not commute. -/
private def unitriangular : Fin 2 → Matrix (Fin 2) (Fin 2) ℕ := ![!![1, 1; 0, 1], !![1, 0; 1, 1]]

-- The two orders of the factors give two reachable matrices.
example : MReach ℕ 2 2 (unitriangular, !![2, 1; 1, 1]) :=
  (matrixReachable_iff_exists_word _ _).2 ⟨[0, 1], by decide⟩
example : MReach ℕ 2 2 (unitriangular, !![1, 1; 1, 2]) :=
  (matrixReachable_iff_exists_word _ _).2 ⟨[1, 0], by decide⟩

-- The row stands on the left of the product, the column on the right.
example : VReach ℕ 2 2 (unitriangular, ![1, 0], ![2, 1]) :=
  (vectorReachable_iff_exists_word _ _ _).2 ⟨[0, 1], by decide⟩
example : SReach ℕ 2 2 (unitriangular, ![1, 0], ![0, 1], 1) :=
  (scalarReachable_iff_exists_word _ _ _ _).2 ⟨[0], by decide⟩
example : SReach ℕ 2 2 (unitriangular, ![0, 1], ![1, 0], 0) :=
  (scalarReachable_iff_exists_word _ _ _ _).2 ⟨[0], by decide⟩

/-- The empty word does not count: the matrix `2` of size one does not reach the matrix `1`. -/
example : ¬MReach ℕ 1 1 (fun _ ↦ !![2], 1) := by
  intro h
  obtain ⟨_ | ⟨i, w⟩, hw, h⟩ := (matrixReachable_iff_exists_word _ _).1 h
  · exact hw rfl
  · have := congrFun (congrFun h 0) 0
    simp [Matrix.mul_apply] at this

/-- A nonzero nilpotent matrix is mortal. -/
example : Mortal (fun _ : Fin 1 ↦ (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℕ)) :=
  (matrixReachable_iff_exists_word _ _).2 ⟨[0, 0], by decide⟩

/-! ### The integer max-plus semiring -/

/-- The element of `ℤ_max` for an integer. -/
private def elt (z : ℤ) : IntMaxPlus := MaxTropical.trop z

private def maxPlus : Fin 2 → Matrix (Fin 2) (Fin 2) IntMaxPlus :=
  ![!![elt 1, elt 3; 0, elt (-2)], !![elt 0, 0; elt 2, elt 0]]

-- The product is `!![max (1 + 0) (3 + 2), 3 + 0; -2 + 2, -2 + 0]`.
example : MReach IntMaxPlus 2 2 (maxPlus, !![elt 5, elt 3; elt 0, elt (-2)]) :=
  (matrixReachable_iff_exists_word _ _).2 ⟨[0, 1], by decide⟩
example : VReach IntMaxPlus 2 2 (maxPlus, ![elt 0, elt 0], ![elt 5, elt 3]) :=
  (vectorReachable_iff_exists_word _ _ _).2 ⟨[0, 1], by decide⟩
example : WithDimension (SReach IntMaxPlus 2) ⟨2, maxPlus, ![elt 0, 0], ![0, elt 4], elt 7⟩ :=
  (scalarReachable_iff_exists_word _ _ _ _).2 ⟨[0, 1], by decide⟩

/-- The zero matrix over `ℤ_max` has all entries `-∞`. So a matrix with one finite entry, off the
diagonal, is mortal, but the matrix of size one with the entry `0` is not. -/
example : Mortal (fun _ : Fin 1 ↦ (!![0, elt 0; 0, 0] : Matrix (Fin 2) (Fin 2) IntMaxPlus)) :=
  (matrixReachable_iff_exists_word _ _).2 ⟨[0, 0], by decide⟩

example : ¬Mortal (fun _ : Fin 1 ↦ (!![elt 0] : Matrix (Fin 1) (Fin 1) IntMaxPlus)) := by
  intro h
  obtain ⟨w, -, hw⟩ := (matrixReachable_iff_exists_word _ _).1 h
  have h1 : (!![elt 0] : Matrix (Fin 1) (Fin 1) IntMaxPlus) = 1 := by decide
  rw [h1] at hw
  simp at hw

/-! ### The integers -/

private def upper : Matrix (Fin 2) (Fin 2) ℤ := !![0, 1; 0, 0]
private def lower : Matrix (Fin 2) (Fin 2) ℤ := !![0, 0; 1, 0]

example : MatrixSemigroupMembership.membership ([upper, lower], upper * lower) :=
  (matrixReachable_int_iff _ _).1 ((matrixReachable_iff_exists_word _ _).2 ⟨[0, 1], by decide⟩)

example : MatrixVectorReachability.reachable [upper, lower] ![1, 0] ![0, 1] :=
  (vectorReachable_int_iff _ _ _).1 ((vectorReachable_iff_exists_word _ _ _).2 ⟨[0], by decide⟩)

example : MatrixScalarReachability.Reachable [upper, lower] ![1, 0] ![0, 1] 1 :=
  (scalarReachable_int_iff _ _ _ _).1
    ((scalarReachable_iff_exists_word _ _ _ _).2 ⟨[0], by decide⟩)

example : MatrixMortal [upper].toFinset :=
  (mortal_int_iff _).1 ((matrixReachable_iff_exists_word _ _).2 ⟨[0, 0], by decide⟩)
