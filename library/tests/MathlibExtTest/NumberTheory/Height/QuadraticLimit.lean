/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.NumberTheory.Height.QuadraticLimit
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Tactic

/-!
# Tests for the quadratic limit

The quadratic limit of the function `n ↦ n ^ 2` on the integers is this function. The quadratic
limit of every function on a finite commutative group is zero.
-/

@[expose] public section

open MathlibExt.NumberTheory.Height

example (n : ℤ) : quadraticLimit (fun n : ℤ ↦ (n : ℝ) ^ 2) n = (n : ℝ) ^ 2 := by
  have h := abs_sub_quadraticLimit_le (h := fun n : ℤ ↦ (n : ℝ) ^ 2) (C := 0)
    (fun P Q ↦ by push_cast; ring_nf; simp) n
  rw [zero_div, abs_nonpos_iff, sub_eq_zero] at h
  exact h.symm

example {G : Type*} [AddCommGroup G] [Finite G] (h : G → ℝ) (P : G) : quadraticLimit h P = 0 := by
  obtain ⟨C, hC⟩ := (Set.finite_range fun p : G × G ↦
    |h (p.1 + p.2) + h (p.1 - p.2) - (2 * h p.1 + 2 * h p.2)|).bddAbove
  exact (quadraticLimit_eq_zero_iff (C := C) (fun P Q ↦ hC ⟨(P, Q), rfl⟩)
    fun _ ↦ Set.toFinite _).2 (isOfFinAddOrder_of_finite P)
