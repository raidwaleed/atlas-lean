/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset Polynomial

namespace MetaMathlibExt.NagellLjunggrenStructure.Internal

-- The reciprocal product has constant term one and linear coefficient a.
public theorem product_tail {s r : ℕ} (hs : 2 ≤ s) (hr : 1 ≤ r) (a : ℕ) :
    ∃ P : Polynomial ℕ, P.eval 0 = a ∧ ∀ t : ℝ,
      (∑ i ∈ range s, t ^ i) ^ a * (∑ i ∈ range r, (t ^ s) ^ i) =
        1 + t * P.eval₂ (Nat.castRingHom ℝ) t := by
  let S : Polynomial ℕ := ∑ i ∈ range s, X ^ i
  let R : Polynomial ℕ := ∑ i ∈ range r, (X ^ s) ^ i
  let A : Polynomial ℕ := ∑ i ∈ range (s - 1), X ^ i
  let B : Polynomial ℕ := X ^ (s - 1) * ∑ i ∈ range (r - 1), (X ^ s) ^ i
  -- Write S = 1 + XA and R = 1 + XB, then expand (S^a − 1)R + (R − 1).
  let P := (∑ i ∈ range a, S ^ i) * A * R + B
  refine ⟨P, ?_, ?_⟩
  · simp [P, S, R, A, B, eval_finsetSum, show s ≠ 0 by omega, show s - 1 ≠ 0 by omega,
      show r ≠ 0 by omega]
  have hS : S = X * A + 1 := by
    unfold S A
    rw [← geom_sum_succ, Nat.sub_add_cancel (by omega)]
  have hR : R = X * B + 1 := by
    unfold R B
    rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel (by omega), ← geom_sum_succ,
      Nat.sub_add_cancel (by omega)]
  have hpow : S ^ a = (∑ i ∈ range a, S ^ i) * (X * A) + 1 := by
    rw [hS, geom_sum_mul_add]
  have hprod : S ^ a * R = 1 + X * P := by
    unfold P
    rw [hpow, hR]
    ring
  intro t
  simpa only [S, R, eval₂_pow, eval₂_mul, eval₂_add, eval₂_finsetSum, eval₂_X, eval₂_one] using
    congrArg (eval₂ (Nat.castRingHom ℝ) t) hprod

-- Bound the product by the corresponding power of the infinite geometric sum.
public theorem product_bound {s r l a : ℕ} (hs : 2 ≤ s) (ha : 0 < a) (hal : a < l)
    {t : ℝ} (ht : t = (2 * (l : ℝ))⁻¹) :
    (∑ i ∈ range s, t ^ i) ^ a * (∑ i ∈ range r, (t ^ s) ^ i) ≤ 2 := by
  have hl : 0 < (l : ℝ) := by exact_mod_cast ha.trans hal
  have ht0 : 0 < t := by rw [ht]; positivity
  have ht1 : t < 1 := by
    rw [ht]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (show 1 < 2 * l by omega))
  have hpos := sub_pos.mpr ht1
  have hsum (n : ℕ) : (∑ i ∈ range n, t ^ i) ≤ (1 - t)⁻¹ := by
    rw [← one_div, le_div_iff₀ hpos, geom_sum_mul_neg]
    exact sub_le_self _ (pow_nonneg ht0.le _)
  have hsr : (∑ i ∈ range r, (t ^ s) ^ i) ≤ (1 - t)⁻¹ := by
    refine le_trans (sum_le_sum ?_) (hsum r)
    intro i _
    exact pow_le_pow_left₀ (by positivity) (pow_le_of_le_one ht0.le ht1.le (by omega)) i
  calc
    _ ≤ ((1 - t)⁻¹) ^ a * (1 - t)⁻¹ := by
      exact mul_le_mul (pow_le_pow_left₀ (by positivity) (hsum s) _) hsr
        (by positivity) (by positivity)
    _ = ((1 - t)⁻¹) ^ (a + 1) := (pow_succ _ _).symm
    _ ≤ ((1 - t)⁻¹) ^ l := pow_le_pow_right₀ ((one_le_inv₀ hpos).mpr (by linarith)) hal
    _ ≤ 2 := by
      rw [inv_pow, inv_le_iff_one_le_mul₀ (pow_pos hpos l)]
      have he : 2 * (l : ℝ) * t = 1 := by rw [ht, mul_inv_cancel₀ (by positivity)]
      have hb := one_add_mul_le_pow (by linarith : -2 ≤ -t) l
      rw [← sub_eq_add_neg] at hb
      linarith only [he, hb]

-- Reverse the finite sum before evaluating at the reciprocal of the base.
public theorem reciprocal_sum {X : ℕ} (hx : 2 ≤ X) (n : ℕ) :
    (((X ^ n - 1) / (X - 1) : ℕ) : ℝ) = (X : ℝ) ^ (n - 1) *
      ∑ i ∈ range n, ((X : ℝ)⁻¹) ^ i := by
  have hX : (X : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [← Nat.geomSum_eq hx, Nat.cast_sum, mul_sum]
  simp only [Nat.cast_pow]
  rw [← sum_range_reflect (fun i ↦ (X : ℝ) ^ i) n]
  apply sum_congr rfl
  intro i hi
  have := mem_range.mp hi
  rw [pow_sub₀ _ hX (by omega : i ≤ n - 1), inv_pow]

-- Extract the constant term of the reciprocal product, allowing the second sum to be 1.
public theorem runge_product {X s r l a : ℕ} (hx : 2 ≤ X) (hs : 2 ≤ s) (hr : 1 ≤ r)
    (ha : 0 < a) (hal : a < l) :
    ∃ P : Polynomial ℕ, P.eval 0 = a ∧ P.eval₂ (Nat.castRingHom ℝ) ((2 * (l : ℝ))⁻¹) ≤ 2 * l ∧
      (((X ^ s - 1) / (X - 1) : ℕ) : ℝ) ^ a * ((((X ^ s) ^ r - 1) / (X ^ s - 1) : ℕ) : ℝ) =
        (X : ℝ) ^ ((s - 1) * a + s * (r - 1)) *
          (1 + (X : ℝ)⁻¹ * P.eval₂ (Nat.castRingHom ℝ) ((X : ℝ)⁻¹)) := by
  obtain ⟨P, h0, hP⟩ := product_tail hs hr a
  refine ⟨P, h0, ?_, ?_⟩
  · have hl : 0 < (l : ℝ) := by exact_mod_cast ha.trans hal
    have hpos : 0 < 2 * (l : ℝ) := by positivity
    have hb := product_bound (r := r) hs ha hal rfl
    rw [hP] at hb
    rw [← mul_le_mul_iff_of_pos_left (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']
    linarith only [hb]
  · have hxs := hx.trans (Nat.le_self_pow (by omega : s ≠ 0) X)
    rw [reciprocal_sum hx, reciprocal_sum hxs, Nat.cast_pow, ← inv_pow, ← hP, mul_pow,
      pow_add, pow_mul (X : ℝ) (s - 1) a, pow_mul (X : ℝ) s (r - 1)]
    ring

end MetaMathlibExt.NagellLjunggrenStructure.Internal
