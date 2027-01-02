/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Data.ZMod.Defs
public import Mathlib.InformationTheory.Hamming
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.ZMod

/-!
# The MacWilliams identity for binary linear codes

For a binary linear code `C ⊆ (ZMod 2)ⁿ` with dual code `D`, the Hamming weight enumerators satisfy
`#C * W_D(X) = ∑ x ∈ C, (1 + X) ^ (n - wt x) * (1 - X) ^ wt x`.

The proof is the character-sum argument: the sum of `(-1) ^ ⟪x, y⟫` over `y ∈ C` is `#C` when `x`
is orthogonal to `C` and `0` otherwise, and the Fourier transform of `X ^ wt y` over `(ZMod 2)ⁿ`
factors coordinatewise into `(1 + X) ^ (n - wt x) * (1 - X) ^ wt x`.

## Main results

* `macWilliams_identity_zmod_two`: the identity, with the weight `hammingNorm`.
-/

@[expose] public section

open Finset

private def sign (a : ZMod 2) : ℤ := if a = 0 then 1 else -1

private lemma sign_add (a b : ZMod 2) : sign (a + b) = sign a * sign b := by
  fin_cases a
  all_goals fin_cases b
  all_goals decide

private lemma binary_sign_sum {n : ℕ} (x y : Fin n → ZMod 2) :
    sign (∑ i, x i * y i) = ∏ i, sign (x i * y i) := by
  induction n with
  | zero => simp [sign]
  | succ n ih =>
      rw [Fin.sum_univ_succ, sign_add, Fin.prod_univ_succ, ih]

private lemma prod_weight_factor {n : ℕ} (x : Fin n → ZMod 2) (a b : Polynomial ℤ) :
    (∏ i, if x i = 0 then a else b) = a ^ (n - hammingNorm x) * b ^ hammingNorm x := by
  have h := card_filter_add_card_filter_not (s := univ) (p := fun i => x i = 0)
  rw [card_univ, Fintype.card_fin] at h
  rw [prod_ite, prod_const, prod_const, Nat.eq_sub_of_add_eq h]
  rfl

private lemma local_factor (a : ZMod 2) :
    ∑ b : ZMod 2, (if b = 0 then 1 else (Polynomial.X : Polynomial ℤ)) *
      Polynomial.C (sign (b * a)) =
      if a = 0 then 1 + Polynomial.X else 1 - Polynomial.X := by
  rw [show (univ : Finset (ZMod 2)) = {0, 1} by decide]
  by_cases ha : a = 0 <;> simp [sign, ha, sub_eq_add_neg]

private lemma fourier_factor {n : ℕ} (x : Fin n → ZMod 2) :
    ∑ y : Fin n → ZMod 2,
      Polynomial.X ^ hammingNorm y *
        Polynomial.C (sign (∑ i, y i * x i)) =
      (1 + Polynomial.X : Polynomial ℤ) ^ (n - hammingNorm x) *
        (1 - Polynomial.X : Polynomial ℤ) ^ hammingNorm x := by
  rw [← prod_weight_factor x]
  simp_rw [← local_factor]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  apply sum_congr rfl
  intro y _
  rw [prod_mul_distrib, prod_weight_factor, one_pow, one_mul, binary_sign_sum, map_prod]

private lemma orthogonality {n : ℕ} (C : Finset (Fin n → ZMod 2))
    (hadd : ∀ x ∈ C, ∀ y ∈ C, x + y ∈ C)
    (x : Fin n → ZMod 2) :
    ∑ y ∈ C, sign (∑ i, x i * y i) =
      if (∀ y ∈ C, ∑ i, x i * y i = 0) then C.card else 0 := by
  split_ifs with hx
  · rw [Finset.sum_congr rfl (fun y hy => by rw [hx y hy])]
    simp [sign]
  · push Not at hx
    obtain ⟨z, hzC, hz⟩ := hx
    have hinv (y : Fin n → ZMod 2) (_ : y ∈ C) : z + (z + y) = y := by
      ext i
      simp [← add_assoc, CharTwo.add_self_eq_zero]
    have hneg : -(∑ y ∈ C, sign (∑ i, x i * y i)) = ∑ y ∈ C, sign (∑ i, x i * y i) := by
      rw [← sum_neg_distrib]
      refine sum_nbij' (z + ·) (z + ·) (hadd z hzC) (hadd z hzC) hinv hinv ?_
      intro y _
      have hsign : sign (∑ i, x i * z i) = -1 := ite_eq_right hz
      simp only [Pi.add_apply, mul_add, sum_add_distrib, sign_add, hsign, neg_one_mul]
    omega

/-- **MacWilliams identity** for binary linear codes. Let `C ⊆ (ZMod 2)ⁿ` be closed under addition
and let `D` be its dual code, the words orthogonal to every word of `C`. Then the Hamming weight
enumerators satisfy `#C * W_D(X) = ∑ x ∈ C, (1 + X) ^ (n - wt x) * (1 - X) ^ wt x`, where
`W_D(X) = ∑ x ∈ D, X ^ wt x` and `wt` is `hammingNorm`. -/
theorem macWilliams_identity_zmod_two {n : ℕ} (C D : Finset (Fin n → ZMod 2))
    (hadd : ∀ x ∈ C, ∀ y ∈ C, x + y ∈ C)
    (hdual : ∀ x, x ∈ D ↔ ∀ y ∈ C, ∑ i : Fin n, x i * y i = 0) :
    Polynomial.C (#C : ℤ) * ∑ x ∈ D, (Polynomial.X : Polynomial ℤ) ^ hammingNorm x =
      ∑ x ∈ C, (1 + (Polynomial.X : Polynomial ℤ)) ^ (n - hammingNorm x) *
        (1 - (Polynomial.X : Polynomial ℤ)) ^ hammingNorm x := by
  simp_rw [← fourier_factor]
  rw [sum_comm, mul_comm, sum_mul, ← sum_ite_mem_eq D]
  apply sum_congr rfl
  intro x _
  rw [← mul_sum, ← map_sum, orthogonality C hadd x]
  by_cases h : x ∈ D <;> simp [← hdual x, h]
