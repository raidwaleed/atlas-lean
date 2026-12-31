/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RingTheory.Difference.RadicalSolutions
import Mathlib.Basic.Complex.Basic

/-! # Tests for radical membership over varying sequence fields -/

open MathlibExt MPolynomial MonoidSequences

/-- A squared equation at `u` forces the unsquared unknown at `m * u` for any monoid. -/
example {M K : Type} [Monoid M] [Field K] (m u : M) :
    let _ := MulSemiringAction.compHom K (1 : M →* (K →+* K))
    let f : MPolynomial M K (Fin 1) := X (u, 0) ^ 2
    (X (m * u, 0) : MPolynomial M K (Fin 1)) ∈
      (Ideal.span {p | ∃ a : M, ∃ q ∈ ({f} : Set _), p = a • q}).radical := by
  intro base f
  apply (radical_difference_sequence_solutions.{0, 0, 0} 1 {f} _).mpr
  intro L _ _ act c x hx
  have h := hx f (Set.mem_singleton _)
  rw [show f = X (u, 0) ^ 2 from rfl, map_pow, lift_apply, specialize_X] at h
  rw [lift_apply, specialize_X]
  funext j
  change x 0 (j * (m * u)) = 0
  rw [← mul_assoc]
  exact eq_zero_of_pow_eq_zero (n := 2) (congrFun h (j * m))

/-- The equation `X² + 1 = 0` has no real root, but the constant complex solution
prevents `1` from lying in the radical of the shifted ideal over `ℝ`. -/
example :
    let M := FreeMonoid Bool
    let _ := MulSemiringAction.compHom ℝ (1 : M →* (ℝ →+* ℝ))
    let f : MPolynomial M ℝ (Fin 1) := X (1, 0) ^ 2 + 1
    (1 : MPolynomial M ℝ (Fin 1)) ∉
      (Ideal.span {p | ∃ m : M, ∃ q ∈ ({f} : Set _), p = m • q}).radical := by
  intro M base f h
  let _ := Complex.ofRealHom.toAlgebra
  let _ := MulSemiringAction.compHom (M → ℂ) (rightShiftAction M ℂ)
  have hvan := (radical_difference_sequence_solutions.{0, 0, 0} 1 {f} 1).mp h
    ℂ (fun _ _ ↦ Complex.I)
  have he := congrFun (hvan (by
    rintro p hp
    obtain rfl := Set.mem_singleton_iff.mp hp
    rw [show f = X (1, 0) ^ 2 + 1 from rfl, map_add, map_pow, map_one, lift_apply, specialize_X]
    funext m
    change Complex.I ^ 2 + 1 = 0
    rw [Complex.I_sq, neg_add_cancel])) 1
  simp at he
