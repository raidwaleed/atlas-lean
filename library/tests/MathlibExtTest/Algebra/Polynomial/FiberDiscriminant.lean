/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Polynomial.FiberDiscriminant
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Perfect

/-!
# Tests for critical values and discriminants of polynomial fibers
-/

open Polynomial

/-- The critical points of `X ^ 3`. -/
private theorem criticalPoints_X_pow_three : (X ^ 3 : ℚ[X]).criticalPoints ℂ = {0} := by
  ext r
  have h : aeval r (derivative (X ^ 3 : ℚ[X])) = 3 * r ^ 2 := by
    simp
    norm_num
  rw [criticalPoints, Set.mem_ofPred_eq, h, Set.mem_singleton_iff]
  simp

/-- The only critical value of `X ^ 3` is `0`. -/
example : (X ^ 3 : ℚ[X]).criticalValues ℂ = {0} := by
  rw [criticalValues, criticalPoints_X_pow_three, Set.image_singleton]
  simp

/-- Its weight is `2`: the critical point `0` is a double root of the derivative `3 X ^ 2`. -/
example : (X ^ 3 : ℚ[X]).criticalValueWeight (0 : ℂ) = 2 := by
  have h : {r ∈ (X ^ 3 : ℚ[X]).criticalPoints ℂ | aeval r (X ^ 3 : ℚ[X]) = 0} = {(0 : ℂ)} := by
    rw [criticalPoints_X_pow_three]
    ext r
    simp only [Set.mem_singleton_iff]
    exact ⟨fun h => h.1, fun h => ⟨h, by simp [h]⟩⟩
  have h1 : (derivative (X ^ 3 : ℚ[X])).map (algebraMap ℚ ℂ) = C 3 * (X - C 0) ^ 2 := by
    rw [derivative_X_pow]
    simp
  rw [criticalValueWeight, h, finsum_mem_singleton, h1, rootMultiplicity_C_mul,
    rootMultiplicity_X_sub_C_pow]
  norm_num

/-- The criterion for a repeated root, for a perfect field and its algebraic closure. -/
example (K : Type*) [Field K] [PerfectField K] {ψ : K[X]} (hψ : 0 < ψ.natDegree)
    (_h : derivative ψ ≠ 0) (β : AlgebraicClosure K) :
    (ψ.map (algebraMap K (AlgebraicClosure K)) - C β).discr = 0 ↔
      ∃ r : AlgebraicClosure K, aeval r ψ = β ∧ aeval r (derivative ψ) = 0 :=
  discr_map_sub_C_eq_zero_iff hψ β

/-- The first two iterate fibers are `X - t` and `φ(X) - t`. -/
example (φ : ℚ[X]) : iterateFiber φ 0 = X - C X ∧ iterateFiber φ 1 = φ.map C - C X := by
  simp [iterateFiber]

/-- For `X ^ 2`, the critical value `0` is the only one, with weight `1`, and the discriminant of
`X ^ 2 - t` is `4 t`. -/
example : ((X ^ 2 : ℚ[X]).map C - C X : ℚ[X][X]).discr.map (algebraMap ℚ ℂ) = C 4 * X := by
  have hd : aeval (0 : ℂ) (derivative (X ^ 2 : ℚ[X])) = 0 := by simp
  have hp : (X ^ 2 : ℚ[X]).criticalPoints ℂ = {0} := by
    ext r
    have h : aeval r (derivative (X ^ 2 : ℚ[X])) = 2 * r := by
      simp
      norm_num
    rw [criticalPoints, Set.mem_ofPred_eq, h, Set.mem_singleton_iff]
    simp
  have hv : (X ^ 2 : ℚ[X]).criticalValues ℂ = {0} := by
    rw [criticalValues, hp, Set.image_singleton]
    simp
  have hw : (X ^ 2 : ℚ[X]).criticalValueWeight (0 : ℂ) = 1 := by
    have h : {r ∈ (X ^ 2 : ℚ[X]).criticalPoints ℂ | aeval r (X ^ 2 : ℚ[X]) = 0} = {(0 : ℂ)} := by
      rw [hp]
      ext r
      simp only [Set.mem_singleton_iff]
      exact ⟨fun h => h.1, fun h => ⟨h, by simp [h]⟩⟩
    have h1 : (derivative (X ^ 2 : ℚ[X])).map (algebraMap ℚ ℂ) = C 2 * (X - C 0) ^ 1 := by
      rw [derivative_X_pow]
      simp
    rw [criticalValueWeight, h, finsum_mem_singleton, h1, rootMultiplicity_C_mul,
      rootMultiplicity_X_sub_C_pow]
    norm_num
  rw [map_discr_map_C_sub_C_X (by simp), hv, finprod_mem_singleton, hw]
  simp only [natDegree_X_pow, leadingCoeff_X_pow, map_zero, sub_zero, pow_one]
  norm_num
