/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset

namespace MetaMathlibExt.NagellLjunggrenStructure.Internal.Pure

variable {X : ℕ} {u : ℕ → ℂ} {z : ℂ} {A : ℝ}

-- Geometric domination after removing v terms and multiplying by the v-th power of X.
private theorem remainder_bound (hx : 4 ≤ X) (hA : 0 ≤ A) (hu : ∀ i, ‖u i‖ ≤ A * 2 ^ i)
    (hs : HasSum (fun i ↦ u i * (X : ℂ)⁻¹ ^ i) z) (v : ℕ) :
    ‖z - ∑ i ∈ range v, u i * (X : ℂ)⁻¹ ^ i‖ * (X : ℝ) ^ v ≤ 2 * A * 2 ^ v := by
  have hx0 : (X : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hx4 : 4 ≤ (X : ℝ) := by exact_mod_cast hx
  have hq : 2 * (X : ℝ)⁻¹ ≤ 1 / 2 := by
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    linarith
  have ht := ((hasSum_nat_add_iff' v).mpr hs).mul_right ((X : ℂ) ^ v)
  have hg := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)).mul_left (A * 2 ^ v)
  rw [← Complex.norm_natCast, ← norm_pow, ← norm_mul]
  refine (ht.norm_le_of_bounded hg ?_).trans ?_
  · intro i
    rw [pow_add, mul_assoc, mul_assoc, inv_pow _ v, inv_mul_cancel₀ (pow_ne_zero _ hx0),
      mul_one, norm_mul, norm_pow, norm_inv, Complex.norm_natCast]
    calc
      _ ≤ (A * 2 ^ (i + v)) * (X : ℝ)⁻¹ ^ i := by gcongr; exact hu _
      _ = A * 2 ^ v * (2 * (X : ℝ)⁻¹) ^ i := by rw [pow_add, mul_pow]; ring
      _ ≤ _ := by gcongr
  · norm_num
    exact le_of_eq (by ring)

public theorem sum_bound (hx : 4 ≤ X) (hA : 0 ≤ A) (hu : ∀ i, ‖u i‖ ≤ A * 2 ^ i)
    (hs : HasSum (fun i ↦ u i * (X : ℂ)⁻¹ ^ i) z) {v : ℕ} (h0 : ∀ i < v, u i = 0) :
    ‖z‖ * (X : ℝ) ^ v ≤ 2 * A * 2 ^ v := by
  have h := remainder_bound hx hA hu hs v
  rw [sum_eq_zero fun i hi ↦ by rw [h0 i (mem_range.mp hi), zero_mul], sub_zero] at h
  exact h

-- If the series vanishes, its first surviving coefficient is controlled by the next tail.
public theorem first_bound (hx : 4 ≤ X) (hA : 0 ≤ A) (hu : ∀ i, ‖u i‖ ≤ A * 2 ^ i)
    (hs : HasSum (fun i ↦ u i * (X : ℂ)⁻¹ ^ i) 0) {v : ℕ} (h0 : ∀ i < v, u i = 0) :
    ‖u v‖ * (X : ℝ) ≤ 2 * A * 2 ^ (v + 1) := by
  have h := remainder_bound hx hA hu hs (v + 1)
  rw [sum_range_succ, sum_eq_zero fun i hi ↦ by rw [h0 i (mem_range.mp hi), zero_mul],
    zero_add, zero_sub, norm_neg, norm_mul, norm_pow, norm_inv, Complex.norm_natCast,
    pow_succ (X : ℝ), inv_pow, ← mul_assoc, mul_assoc ‖u v‖,
    inv_mul_cancel₀ (by positivity), mul_one] at h
  exact h

end MetaMathlibExt.NagellLjunggrenStructure.Internal.Pure
