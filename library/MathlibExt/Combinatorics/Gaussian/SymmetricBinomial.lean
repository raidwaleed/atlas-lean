/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.GaussianBinomial
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Symmetric Gaussian binomial coefficients

Reverse the numerator of the bracket product. Pairing the bracket at `M - k + i + 1`
with that at `i + 1` gives the same monomial shift in every factor.
-/

open Finset LaurentPolynomial

namespace MathlibExt

private theorem bracket_product {K : Type*} [Field K] (M k : ℕ) (hk : k ≤ M) :
    let w := RatFunc.X (K := K)
    let q := fun n : ℕ => (w ^ n - (w ^ n)⁻¹) / (w - w⁻¹)
    (∏ t ∈ range k, q (M - t) / q (t + 1)) =
      (w ^ (k * (M - k)))⁻¹ * gaussBinom (w ^ 2) M k := by
  intro w q
  have hw : w ≠ 0 := RatFunc.X_ne_zero
  have factor (n : ℕ) (hn : 0 < n) : 1 - (w ^ 2) ^ n ≠ 0 := by
    apply sub_ne_zero.mpr
    intro he
    have ht := ((RatFunc.transcendental_X (K := K)).pow (by decide : 0 < 2)).pow hn
    rw [← he] at ht
    exact ht isAlgebraic_one
  have den : w - w⁻¹ ≠ 0 := by
    apply sub_ne_zero.mpr
    intro he
    have h : w ^ 2 = 1 := by
      rw [sq]
      exact (congrArg (w * ·) he).trans (mul_inv_cancel₀ hw)
    exact factor 1 one_pos (by rw [pow_one, h, sub_self])
  have diff (n : ℕ) : w ^ n - (w ^ n)⁻¹ = -(1 - (w ^ 2) ^ n) / w ^ n := by
    rw [neg_sub, sub_div, one_div, ← pow_mul, Nat.mul_comm 2 n, pow_mul, sq,
      mul_div_cancel_right₀ _ (pow_ne_zero n hw)]
  have ratio (d i : ℕ) : q (d + i + 1) / q (i + 1) =
      (w ^ d)⁻¹ * ((1 - (w ^ 2) ^ (d + i + 1)) / (1 - (w ^ 2) ^ (i + 1))) := by
    unfold q
    rw [div_div_div_cancel_right₀ den, diff, diff, div_div_div_comm, neg_div_neg_eq,
      show w ^ (d + i + 1) = w ^ d * w ^ (i + 1) by rw [Nat.add_assoc, pow_add],
      mul_div_cancel_right₀ _ (pow_ne_zero _ hw), div_eq_mul_inv _ (w ^ d), mul_comm]
  have hn (n : ℕ) : qPochFin (w ^ 2) n ≠ 0 :=
    prod_ne_zero_iff.mpr fun i _ => factor (i + 1) (Nat.succ_pos _)
  rw [prod_div_distrib, ← prod_range_reflect (fun i => q (M - i)) k, ← prod_div_distrib]
  calc
    _ = ∏ i ∈ range k, (w ^ (M - k))⁻¹ *
        ((1 - (w ^ 2) ^ (M - k + i + 1)) / (1 - (w ^ 2) ^ (i + 1))) := by
      refine prod_congr rfl fun i hi => ?_
      rw [mem_range] at hi
      rw [show M - (k - 1 - i) = M - k + i + 1 by omega, ratio]
    _ = _ := by
      rw [prod_mul_distrib, prod_const, card_range, inv_pow, ← pow_mul, Nat.mul_comm (M - k) k,
        prod_div_distrib]
      congr 1
      apply (div_eq_iff (hn k)).mpr
      apply mul_right_cancel₀ (hn (M - k))
      rw [gaussBinom_mul_qPochFin_mul_qPochFin _ _ _ hk, mul_comm]
      simpa only [Nat.sub_add_cancel hk, qPochFin] using
        (prod_range_add (fun i => 1 - (w ^ 2) ^ (i + 1)) (M - k) k).symm

/-- **Symmetric normalization of the Gaussian binomial coefficient.** For natural `M, k`, let
`B` be the product of the symmetric bracket quotients, with `B = 0` for `k > M`. At the
indeterminate `w` in the rational function field over `ℚ`, for `k ≤ M` this is the ordinary
Gaussian binomial at `w²` multiplied by `w^(-k(M-k))`. The explicit Laurent polynomial `L`
has natural coefficients and represents `B` at `w`.

Inverting `w` leaves `B` unchanged. Specialization at one is made on `L` after cancellation,
not on the individual bracket quotients, and gives the ordinary binomial coefficient. -/
public theorem symmetric_gaussian_binomial (M k : ℕ) :
    let B := fun x : RatFunc ℚ =>
      let q := fun n : ℕ => (x ^ n - (x ^ n)⁻¹) / (x - x⁻¹)
      if k ≤ M then ∏ t ∈ range k, q (M - t) / q (t + 1) else 0
    let w := RatFunc.X (K := ℚ)
    let L : LaurentPolynomial ℕ := T (-(↑(k * (M - k)) : ℤ)) * gaussBinom (T 2) M k
    (k ≤ M → B w = (w ^ (k * (M - k)))⁻¹ * gaussBinom (w ^ 2) M k) ∧
      (M < k → B w = 0 ∧ L = 0) ∧
      B w = LaurentPolynomial.eval₂ (Nat.castRingHom (RatFunc ℚ))
        (Units.mk0 w RatFunc.X_ne_zero) L ∧
      B (w⁻¹) = B w ∧ LaurentPolynomial.eval₂ (RingHom.id ℕ) 1 L = M.choose k := by
  intro B w L
  have norm (h : k ≤ M) : B w = (w ^ (k * (M - k)))⁻¹ * gaussBinom (w ^ 2) M k := by
    unfold B
    rw [ite_eq_left h]
    exact bracket_product (K := ℚ) M k h
  have above (h : M < k) : B w = 0 ∧ L = 0 := by
    simp [B, h.not_ge, L, gaussBinom_eq_zero_of_lt _ _ _ h]
  -- Evaluate the nonnegative Laurent expansion at a unit, first at w and then at one.
  have evalL {R : Type} [CommSemiring R] (f : ℕ →+* R) (u : Rˣ) :
      LaurentPolynomial.eval₂ f u L =
        (↑u⁻¹ : R) ^ (k * (M - k)) * gaussBinom ((u : R) ^ 2) M k := by
    unfold L
    rw [map_mul, eval₂_T_neg_n]
    congr 1
    have ht : LaurentPolynomial.eval₂ f u (T 2) = (u : R) ^ 2 := eval₂_T_n f u 2
    rcases le_or_gt k M with h | h
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' h
      rw [← sum_sym_range_pow_sum_eq_gaussBinom, ← sum_sym_range_pow_sum_eq_gaussBinom, map_sum]
      simp only [map_pow, ht]
    · rw [gaussBinom_eq_zero_of_lt _ _ _ h, gaussBinom_eq_zero_of_lt _ _ _ h, map_zero]
  refine ⟨norm, above, ?_, ?_, ?_⟩
  · rcases le_or_gt k M with h | h
    · rw [norm h, evalL, Units.val_inv_eq_inv_val, Units.val_mk0, inv_pow]
    · rw [(above h).1, (above h).2, map_zero]
  · have hinv (n : ℕ) : (w⁻¹ ^ n - (w⁻¹ ^ n)⁻¹) / (w⁻¹ - (w⁻¹)⁻¹) =
        (w ^ n - (w ^ n)⁻¹) / (w - w⁻¹) := by
      rw [inv_pow, inv_inv, inv_inv, ← neg_div_neg_eq, neg_sub, neg_sub]
    simp only [B, hinv]
  · rw [evalL]
    simp only [inv_one, Units.val_one, one_pow, one_mul]
    clear evalL above norm L B
    induction M generalizing k with
    | zero => cases k <;> simp
    | succ m ih => cases k <;> simp [gaussBinom_succ_succ, ih, Nat.choose_succ_succ]

end MathlibExt
