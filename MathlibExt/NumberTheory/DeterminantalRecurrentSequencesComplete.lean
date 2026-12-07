/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Combinatorics.Enumerative.Composition
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.PowerSeries.Inverse
public import MathlibExt.NumberTheory.GibonacciNumber
public import MathlibExt.NumberTheory.HoradamCompositionSumRecurrence
public import MathlibExt.NumberTheory.LucasSequence
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import MathlibExt.NumberTheory.GibonacciCassini

/-!
# Determinantal representations of classical recurrent sequences

This module proves the remaining three theorems from Taras Goy and Mark Shattuck,
*Determinantal Representations of Some Classical Recurrent Sequences*, INTEGERS 25 (2025),
Article A97.
-/

namespace MetaMathlibExt

open PowerSeries

@[expose] public section

/-! ### Shared helpers -/

private lemma fib_add_two_rat (k : ℕ) :
    (Nat.fib (k + 2) : ℚ) = Nat.fib (k + 1) + Nat.fib k := by
  exact_mod_cast (Nat.fib_add_two (n := k)).trans (Nat.add_comm _ _)

private lemma lucas_add_two_rat (k : ℕ) :
    (lucasNumber (k + 2) : ℚ) = lucasNumber (k + 1) + lucasNumber k := by
  rw [lucasNumber, Nat.cast_add]

private lemma lucas_eq_fib_add_fib (k : ℕ) :
    (lucasNumber (k + 1) : ℚ) = Nat.fib (k + 2) + Nat.fib k := by
  induction k using Nat.twoStepInduction with
  | zero => norm_num [lucasNumber, Nat.fib_two, Nat.fib_zero]
  | one => norm_num [lucasNumber, show Nat.fib 3 = 2 by decide, Nat.fib_one]
  | more k ih₀ ih₁ =>
    linear_combination lucas_add_two_rat (k + 1) - fib_add_two_rat (k + 2) -
      fib_add_two_rat k + ih₁ + ih₀

private lemma five_fib_eq_lucas_add_lucas (k : ℕ) :
    5 * (Nat.fib (k + 1) : ℚ) = lucasNumber (k + 2) + lucasNumber k := by
  induction k using Nat.twoStepInduction with
  | zero => norm_num [lucasNumber, Nat.fib_one]
  | one => norm_num [lucasNumber, Nat.fib_two]
  | more k ih₀ ih₁ =>
    linear_combination 5 * fib_add_two_rat (k + 1) - lucas_add_two_rat (k + 2) -
      lucas_add_two_rat k + ih₁ + ih₀

private lemma prod_pow_sub_one {K : Type*} [CommRing K] (d : K) {n : ℕ} (c : Composition n) :
    ∏ i : Fin c.length, d ^ (c.blocksFun i - 1) = d ^ (n - c.length) := by
  have hsum : ∑ i : Fin c.length, (c.blocksFun i - 1) = n - c.length := by
    rw [Finset.sum_tsub_distrib _ (fun i _ => c.one_le_blocksFun i), c.sum_blocksFun]
    simp
  rw [Finset.prod_pow_eq_pow_sum, hsum]

private def thLinPow {R : Type*} [CommRing R] (a b c d : R) (n : ℕ) : R :=
  Matrix.det (fun i j : Fin n =>
    if (j : ℕ) ≤ (i : ℕ) + 1 then
      (if (i : ℕ) + 1 - (j : ℕ) = 0 then a
        else (b * (((i : ℕ) + 1 - (j : ℕ) : ℕ) : R) + c) * d ^ ((i : ℕ) + 1 - (j : ℕ)))
    else 0)

private lemma thLinPow_recurrence {R : Type*} [CommRing R] (a b c d : R) :
    thLinPow a b c d 1 = d * (b + c) ∧
    thLinPow a b c d 2 = -(d * (2 * a - b - c)) * thLinPow a b c d 1 + a * c * d ^ 2 ∧
    ∀ k : ℕ, 1 ≤ k →
      thLinPow a b c d (k + 2) =
        -(d * (2 * a - b - c)) * thLinPow a b c d (k + 1) -
          a * d ^ 2 * (a - c) * thLinPow a b c d k := by
  have h := toeplitzHessenberg_det_linear_mul_pow_generatingFunction a b c d
  let F := PowerSeries.mk (fun n => if n = 0 then (0 : R) else thLinPow a b c d n)
  change F * (1 + C (d * (2 * a - b - c)) * X + C (a * d ^ 2 * (a - c)) * X ^ 2) =
    C d * X * (C (b + c) + C (a * c * d) * X) at h
  have hrhs : C d * X * (C (b + c) + C (a * c * d) * X) =
      C (d * (b + c)) * X + C (a * c * d ^ 2) * X ^ 2 := by
    simp only [map_mul, map_pow]
    ring
  rw [hrhs, mul_add, mul_add, mul_one, ← mul_assoc, ← mul_assoc] at h
  have h1 := congrArg (coeff 1) h
  simp only [map_add (coeff _), coeff_mk, coeff_succ_mul_X, coeff_mul_C, coeff_mul_X_pow', F] at h1
  norm_num at h1
  have h2 := congrArg (coeff 2) h
  simp only [map_add (coeff _), coeff_mk, coeff_succ_mul_X, coeff_mul_C, coeff_mul_X_pow', F] at h2
  norm_num at h2
  refine ⟨by linear_combination h1, by linear_combination h2, ?_⟩
  intro k hk
  have hk3 := congrArg (coeff (k + 2)) h
  have hne2 : k + 2 ≠ 0 := by omega
  have hne1 : k + 1 ≠ 0 := by omega
  have hne0 : k ≠ 0 := by omega
  have hge2 : 2 ≤ k + 2 := by omega
  simp only [map_add (coeff _), coeff_mk, coeff_succ_mul_X, coeff_mul_C, coeff_mul_X_pow', coeff_C,
    hne2, hne1, hne0, hge2, ite_false, ite_true, Nat.add_sub_cancel, add_zero, F] at hk3
  linear_combination hk3

private lemma thLinPow_eq_of_recurrence {R : Type*} [CommRing R] (a b c d : R) (v : ℕ → R)
    (hv1 : v 1 = d * (b + c))
    (hv2 : v 2 = -(d * (2 * a - b - c)) * v 1 + a * c * d ^ 2)
    (hv : ∀ k : ℕ, 1 ≤ k →
      v (k + 2) = -(d * (2 * a - b - c)) * v (k + 1) - a * d ^ 2 * (a - c) * v k)
    (n : ℕ) (hn : 1 ≤ n) : thLinPow a b c d n = v n := by
  obtain ⟨h1, h2, hrec⟩ := thLinPow_recurrence a b c d
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  clear hn
  induction k using Nat.twoStepInduction with
  | zero => exact h1.trans hv1.symm
  | one => rw [h2, h1, hv2, hv1]
  | more k ih₀ ih₁ =>
    rw [show k + 2 + 1 = (k + 1) + 2 by omega, hrec (k + 1) (by omega),
      hv (k + 1) (by omega), ih₁, ih₀]

/-! ### Theorem 1: `composition_sum_succ_mul_two_zpow` -/

/-- **A composition sum with weights $(c_i + 1) 2^{c_i - 2}$ in terms of Fibonacci and Lucas
numbers.** Let $F_k$ be the Fibonacci numbers and $L_k$ the Lucas numbers. For every $n \ge 1$,
the sum of $\prod_{i=1}^{r} (c_i + 1) 2^{c_i - 2}$ over all compositions $(c_1, \dots, c_r)$ of
$n$ (tuples of positive integers with $c_1 + \dots + c_r = n$) equals $5^{(n-1)/2} F_{n+1}$ if $n$
is odd and $5^{(n-2)/2} L_{n+1}$ if $n$ is even.

Source: Taras Goy and Mark Shattuck, *Determinantal Representations of Some Classical
Recurrent Sequences*, INTEGERS 25 (2025), Article A97, Corollary 1, equation (8). -/
public theorem composition_sum_succ_mul_two_zpow (n : ℕ) (hn : 1 ≤ n) :
    ∑ c : Composition n, ∏ i : Fin c.length,
        ((c.blocksFun i : ℚ) + 1) * (2 : ℚ) ^ ((c.blocksFun i : ℤ) - 2) =
      if Odd n then 5 ^ ((n - 1) / 2) * (Nat.fib (n + 1) : ℚ)
      else 5 ^ ((n - 2) / 2) * (lucasNumber (n + 1) : ℚ) := by
  let vQ : ℕ → ℚ := fun k =>
    if k = 0 then 1 / 5
    else if Odd k then 5 ^ ((k - 1) / 2) * (Nat.fib (k + 1) : ℚ)
    else 5 ^ ((k - 2) / 2) * (lucasNumber (k + 1) : ℚ)
  have hvQ_rec : ∀ k : ℕ, vQ (k + 2) = 5 * vQ (k + 1) + (-5) * vQ k := by
    intro k
    cases k with
    | zero =>
      simp only [vQ, show (2 : ℕ) ≠ 0 by decide, show (1 : ℕ) ≠ 0 by decide, ite_false, ite_true,
        show ¬ Odd (2 : ℕ) by decide, show Odd (1 : ℕ) by decide]
      norm_num [lucasNumber, Nat.fib_two]
    | succ k =>
      have hk1 : k + 1 ≠ 0 := by omega
      have hk2 : k + 2 ≠ 0 := by omega
      have hk3 : k + 3 ≠ 0 := by omega
      by_cases hodd : Odd (k + 1)
      · have hodd3 : Odd (k + 3) := by
          obtain ⟨m, hm⟩ := hodd; exact ⟨m + 1, by omega⟩
        have heven2 : ¬ Odd (k + 2) := by
          obtain ⟨m, hm⟩ := hodd; rw [Nat.not_odd_iff_even]; exact ⟨m + 1, by omega⟩
        simp only [vQ, hk1, hk2, hk3, ite_false, hodd, hodd3, heven2, ite_true]
        have he1 : (k + 3 - 1) / 2 = (k + 1 - 1) / 2 + 1 := by omega
        have he2 : (k + 2 - 2) / 2 = (k + 1 - 1) / 2 := by omega
        rw [he1, he2, pow_succ]
        have hfl := lucas_eq_fib_add_fib (k + 2)
        rw [show k + 3 + 1 = k + 2 + 2 by omega, show k + 1 + 1 = k + 2 by omega, hfl]
        ring
      · have heven3 : ¬ Odd (k + 3) := by
          rw [Nat.not_odd_iff_even] at hodd ⊢
          obtain ⟨m, hm⟩ := hodd; exact ⟨m + 1, by omega⟩
        have hodd2 : Odd (k + 2) := by
          rw [Nat.not_odd_iff_even] at hodd
          obtain ⟨m, hm⟩ := hodd; exact ⟨m, by omega⟩
        simp only [vQ, hk1, hk2, hk3, ite_false, hodd, heven3, hodd2, ite_true]
        have he1 : (k + 3 - 2) / 2 = (k + 1 - 2) / 2 + 1 := by
          rw [Nat.not_odd_iff_even] at hodd; obtain ⟨m, hm⟩ := hodd; omega
        have he2 : (k + 2 - 1) / 2 = (k + 1 - 2) / 2 + 1 := by
          rw [Nat.not_odd_iff_even] at hodd; obtain ⟨m, hm⟩ := hodd; omega
        rw [he1, he2, pow_succ]
        have hlf := five_fib_eq_lucas_add_lucas (k + 2)
        rw [show k + 3 + 1 = k + 2 + 2 by omega, show k + 1 + 1 = k + 2 by omega]
        linear_combination -(5 ^ ((k + 1 - 2) / 2) * 5 * hlf)
  apply (show Function.Injective (Rat.castHom ℂ) from Rat.cast_injective)
  have hhor := horadam_eq_composition_sum (1 / 5) 1 5 (-5) (by norm_num) (by norm_num)
    (fun k => (vQ k : ℂ))
    (by simp [vQ])
    (by simp [vQ, show Odd (1 : ℕ) by decide, Nat.fib_two])
    (fun k => by exact_mod_cast hvQ_rec k) n hn
  have hrhs : (vQ n : ℂ) =
      (if Odd n then (5 : ℚ) ^ ((n - 1) / 2) * (Nat.fib (n + 1) : ℚ)
        else 5 ^ ((n - 2) / 2) * (lucasNumber (n + 1) : ℚ) : ℚ) := by
    simp only [vQ, show n ≠ 0 by omega, ite_false]
  rw [hrhs] at hhor
  change ((_ : ℚ) : ℂ) = ((_ : ℚ) : ℂ)
  rw [hhor]
  push_cast
  refine Finset.sum_congr rfl fun c _ => ?_
  have hterm : ∀ i : Fin c.length,
      ((c.blocksFun i : ℂ) + 1) * (2 : ℂ) ^ ((c.blocksFun i : ℤ) - 2) =
        (2 : ℂ) ^ (c.blocksFun i - 1) *
          ((1 + 2 * (1 / 5) * (-5) / (5 - 1)) * (c.blocksFun i : ℂ) -
            2 * (1 / 5) * (-5) / (5 - 1)) := by
    intro i
    have hge : 1 ≤ c.blocksFun i := c.one_le_blocksFun i
    have hz : (2 : ℂ) ^ ((c.blocksFun i : ℤ) - 2) = (2 : ℂ) ^ (c.blocksFun i - 1) / 2 := by
      rw [show ((c.blocksFun i : ℤ) - 2) = ((c.blocksFun i - 1 : ℕ) : ℤ) - 1 by omega,
        zpow_sub₀ (by norm_num), zpow_natCast, zpow_one]
    rw [hz]
    ring
  simp_rw [hterm, Finset.prod_mul_distrib, prod_pow_sub_one (2 : ℂ) c]
  norm_num

/-! ### Gibonacci stride and Cassini helpers -/

private lemma gibonacci_add_eq (y z : ℤ) (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (k : ℕ) :
    gibonacciNumber y z (k + ℓ) =
      (Nat.fib ℓ : ℤ) * gibonacciNumber y z (k + 1) +
        (Nat.fib (ℓ - 1) : ℤ) * gibonacciNumber y z k := by
  obtain ⟨r, rfl⟩ : ∃ r, ℓ = r + 1 := ⟨ℓ - 1, by omega⟩
  clear hℓ
  induction r using Nat.twoStepInduction with
  | zero => simp [Nat.fib_one, Nat.fib_zero]
  | one =>
    rw [show k + (1 + 1) = k + 2 by omega, gibonacciNumber]
    simp [Nat.fib_one, Nat.fib_two]
  | more r ih₀ ih₁ =>
    have hrec : gibonacciNumber y z (k + (r + 2 + 1)) =
        gibonacciNumber y z (k + (r + 1 + 1)) + gibonacciNumber y z (k + (r + 1)) := by
      rw [show k + (r + 2 + 1) = (k + (r + 1)) + 2 by omega, gibonacciNumber,
        show k + (r + 1) + 1 = k + (r + 1 + 1) by omega]
    rw [hrec, ih₁, ih₀]
    have hf1 : (Nat.fib (r + 2 + 1) : ℤ) = Nat.fib (r + 1 + 1) + Nat.fib (r + 1) := by
      exact_mod_cast (Nat.fib_add_two (n := r + 1)).trans (Nat.add_comm _ _)
    have hf0 : (Nat.fib (r + 2) : ℤ) = Nat.fib (r + 1) + Nat.fib r := by
      exact_mod_cast (Nat.fib_add_two (n := r)).trans (Nat.add_comm _ _)
    simp only [Nat.add_sub_cancel]
    linear_combination gibonacciNumber y z (k + 1) * (-hf1) + gibonacciNumber y z k * (-hf0)

private lemma lucas_eq_fib_add_fib_int (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    (lucasNumber ℓ : ℤ) = Nat.fib (ℓ + 1) + Nat.fib (ℓ - 1) := by
  obtain ⟨r, rfl⟩ : ∃ r, ℓ = r + 1 := ⟨ℓ - 1, by omega⟩
  have h := lucas_eq_fib_add_fib r
  have hZ : (lucasNumber (r + 1) : ℤ) = Nat.fib (r + 2) + Nat.fib r := by exact_mod_cast h
  simpa using hZ

private lemma gibonacci_stride_recurrence_clean (y z : ℤ) (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (k : ℕ) :
    gibonacciNumber y z (k + 2 * ℓ) =
      (lucasNumber ℓ : ℤ) * gibonacciNumber y z (k + ℓ) -
        (-1 : ℤ) ^ ℓ * gibonacciNumber y z k := by
  have h1 := gibonacci_add_eq y z ℓ hℓ (k + ℓ)
  have h2 := gibonacci_add_eq y z ℓ hℓ (k + 1)
  have h3 := gibonacci_add_eq y z ℓ hℓ k
  have hL := lucas_eq_fib_add_fib_int ℓ hℓ
  have hcass : (Nat.fib (ℓ + 1) : ℤ) * Nat.fib (ℓ - 1) - (Nat.fib ℓ : ℤ) ^ 2 = (-1 : ℤ) ^ ℓ := by
    have hc := gibonacci_cassini_of_pos 0 1 ℓ hℓ
    simp only [gibonacci_zero_one_eq_fib] at hc
    linear_combination hc
  have hstep : gibonacciNumber y z (k + 2) =
      gibonacciNumber y z (k + 1) + gibonacciNumber y z k := rfl
  have hf : (Nat.fib (ℓ + 1) : ℤ) = Nat.fib ℓ + Nat.fib (ℓ - 1) := by
    obtain ⟨r, rfl⟩ : ∃ r, ℓ = r + 1 := ⟨ℓ - 1, by omega⟩
    exact_mod_cast (Nat.fib_add_two (n := r)).trans (Nat.add_comm _ _)
  rw [show k + 2 * ℓ = k + ℓ + ℓ by omega, h1, show k + ℓ + 1 = k + 1 + ℓ by omega, h2, h3,
    show k + 1 + 1 = k + 2 by omega, hstep, hL, hf]
  rw [hf] at hcass
  linear_combination -(gibonacciNumber y z k * hcass)

private lemma gibonacci_quad_form_inv (y z : ℤ) (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (k : ℕ) :
    (-1 : ℤ) ^ ℓ * gibonacciNumber y z (k + ℓ) *
        (gibonacciNumber y z (k + ℓ) - lucasNumber ℓ * gibonacciNumber y z k) +
      gibonacciNumber y z k ^ 2 =
    (-1 : ℤ) ^ (k + ℓ) * (Nat.fib ℓ : ℤ) ^ 2 * (z ^ 2 - y * z - y ^ 2) := by
  have hadd := gibonacci_add_eq y z ℓ hℓ k
  have hL := lucas_eq_fib_add_fib_int ℓ hℓ
  have hf : (Nat.fib (ℓ + 1) : ℤ) = Nat.fib ℓ + Nat.fib (ℓ - 1) := by
    obtain ⟨r, rfl⟩ : ∃ r, ℓ = r + 1 := ⟨ℓ - 1, by omega⟩
    exact_mod_cast (Nat.fib_add_two (n := r)).trans (Nat.add_comm _ _)
  have hcassF : (Nat.fib (ℓ + 1) : ℤ) * Nat.fib (ℓ - 1) - (Nat.fib ℓ : ℤ) ^ 2 = (-1 : ℤ) ^ ℓ := by
    have hc := gibonacci_cassini_of_pos 0 1 ℓ hℓ
    simp only [gibonacci_zero_one_eq_fib] at hc
    linear_combination hc
  have hcassG : gibonacciNumber y z (k + 1) ^ 2 -
      gibonacciNumber y z (k + 1) * gibonacciNumber y z k -
      gibonacciNumber y z k ^ 2 =
      (-1 : ℤ) ^ k * (z ^ 2 - y * z - y ^ 2) := by
    cases k with
    | zero => simp [gibonacciNumber]; ring
    | succ k =>
      have hc := gibonacci_cassini_of_pos y z (k + 1) (by omega)
      have hstep : gibonacciNumber y z (k + 2) =
          gibonacciNumber y z (k + 1) + gibonacciNumber y z k := rfl
      rw [Nat.add_sub_cancel] at hc
      have hneg : (-1 : ℤ) ^ (k + 1) = -(-1 : ℤ) ^ k := by rw [pow_succ]; ring
      -- Actually `k + 1` in goal vs `k + 1` in `hc`:
      have hstep' : gibonacciNumber y z (k + 1 + 1) =
          gibonacciNumber y z (k + 1) + gibonacciNumber y z k := rfl
      have hstep2 : gibonacciNumber y z (k + 1 + 2) =
          gibonacciNumber y z (k + 1 + 1) + gibonacciNumber y z (k + 1) := rfl
      have hc2 := gibonacci_cassini_of_pos y z (k + 2) (by omega)
      rw [show k + 2 + 1 = k + 1 + 2 by omega, show k + 2 - 1 = k + 1 by omega] at hc2
      rw [hstep2] at hc2
      linear_combination -hc2
  have hsign : (-1 : ℤ) ^ ℓ * (-1 : ℤ) ^ ℓ = 1 := by
    rw [← mul_pow]; norm_num
  rw [hadd, hL, hf, pow_add, mul_comm ((-1 : ℤ) ^ k)]
  have hexpand : (-1 : ℤ) ^ ℓ * ((Nat.fib ℓ : ℤ) * gibonacciNumber y z (k + 1) +
        (Nat.fib (ℓ - 1) : ℤ) * gibonacciNumber y z k) *
      ((Nat.fib ℓ : ℤ) * gibonacciNumber y z (k + 1) +
        (Nat.fib (ℓ - 1) : ℤ) * gibonacciNumber y z k -
        ((Nat.fib ℓ : ℤ) + (Nat.fib (ℓ - 1) : ℤ) + (Nat.fib (ℓ - 1) : ℤ)) *
          gibonacciNumber y z k) +
      gibonacciNumber y z k ^ 2 =
      (-1 : ℤ) ^ ℓ * (Nat.fib ℓ : ℤ) ^ 2 *
        (gibonacciNumber y z (k + 1) ^ 2 -
          gibonacciNumber y z (k + 1) * gibonacciNumber y z k -
          gibonacciNumber y z k ^ 2) +
      gibonacciNumber y z k ^ 2 * (1 - (-1 : ℤ) ^ ℓ *
        (((Nat.fib ℓ : ℤ) + (Nat.fib (ℓ - 1) : ℤ)) * (Nat.fib (ℓ - 1) : ℤ) -
          (Nat.fib ℓ : ℤ) ^ 2)) := by ring
  rw [hexpand, ← hf, hcassF, hsign, sub_self, mul_zero, add_zero, hcassG]
  ring

private lemma gibonacci_pos_of_ge_two (y z : ℤ) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hyz : y ≠ 0 ∨ z ≠ 0) {k : ℕ} (hk : 2 ≤ k) : 0 < gibonacciNumber y z k := by
  have hnonneg : ∀ m : ℕ, 0 ≤ gibonacciNumber y z m := by
    intro m
    induction m using Nat.twoStepInduction with
    | zero => exact hy
    | one => exact hz
    | more _ ih₀ ih₁ => exact add_nonneg ih₁ ih₀
  obtain ⟨r, rfl⟩ : ∃ r, k = r + 2 := ⟨k - 2, by omega⟩
  clear hk
  induction r with
  | zero => change 0 < z + y; omega
  | succ r ih => exact add_pos_of_pos_of_nonneg ih (hnonneg (r + 1))

private lemma fib_pos_of_pos {ℓ : ℕ} (hℓ : 1 ≤ ℓ) : 0 < Nat.fib ℓ :=
  Nat.fib_pos.mpr (by omega)

private lemma yz_quad_ne_zero (y z : ℤ) (hyz : y ≠ 0 ∨ z ≠ 0) :
    (y : ℂ) ^ 2 + y * z - z ^ 2 ≠ 0 := by
  intro h
  have hZ : y ^ 2 + y * z - z ^ 2 = 0 := by exact_mod_cast h
  have h5 : (2 * y + z) ^ 2 = 5 * z ^ 2 := by linear_combination 4 * hZ
  have haux : ∀ b a : ℕ, a ^ 2 = 5 * b ^ 2 → b = 0 := by
    intro b
    induction b using Nat.strongRecOn with
    | ind b ih =>
      intro a hab
      by_cases hb0 : b = 0
      · exact hb0
      · have h5p : Nat.Prime 5 := by decide
        have hda : 5 ∣ a := h5p.dvd_of_dvd_pow ⟨b ^ 2, hab⟩
        obtain ⟨a', rfl⟩ := hda
        have h5b2 : 5 ∣ b ^ 2 := ⟨a' ^ 2, by nlinarith⟩
        have hdb : 5 ∣ b := h5p.dvd_of_dvd_pow h5b2
        obtain ⟨b', rfl⟩ := hdb
        have hb'lt : b' < 5 * b' := by omega
        have hb'0 : b' = 0 := ih b' hb'lt a' (by nlinarith)
        omega
  have hz0 : z = 0 := by
    have hnat : (2 * y + z).natAbs ^ 2 = 5 * z.natAbs ^ 2 := by
      zify; rw [sq_abs, sq_abs]; exact h5
    exact Int.natAbs_eq_zero.mp (haux z.natAbs (2 * y + z).natAbs hnat)
  rw [hz0] at hZ
  have hy0 : y = 0 := by nlinarith
  rcases hyz with h1 | h1 <;> contradiction

private lemma thLinPow_unique_rs {a b c d r s : ℂ} (u : ℕ → ℂ)
    (hu : ∀ n : ℕ, 1 ≤ n → u n = thLinPow a b c d n)
    (hrec : ∀ n : ℕ, 1 ≤ n → u (n + 2) = r * u (n + 1) + s * u n)
    (hdet : u 2 ^ 2 - u 3 * u 1 ≠ 0) :
    -(d * (2 * a - b - c)) = r ∧ -(a * d ^ 2 * (a - c)) = s := by
  obtain ⟨_, _, hth⟩ := thLinPow_recurrence a b c d
  let r' := -(d * (2 * a - b - c))
  let s' := -(a * d ^ 2 * (a - c))
  have eq1 : (r' - r) * u 2 + (s' - s) * u 1 = 0 := by
    have h1 := hth 1 (by omega)
    have h2 := hrec 1 (by omega)
    rw [← hu 3 (by omega), ← hu 2 (by omega), ← hu 1 (by omega)] at h1
    dsimp only [r', s']
    linear_combination h2 - h1
  have eq2 : (r' - r) * u 3 + (s' - s) * u 2 = 0 := by
    have h1 := hth 2 (by omega)
    have h2 := hrec 2 (by omega)
    rw [← hu 4 (by omega), ← hu 3 (by omega), ← hu 2 (by omega)] at h1
    dsimp only [r', s']
    linear_combination h2 - h1
  have hr : (r' - r) * (u 2 ^ 2 - u 3 * u 1) = 0 := by
    linear_combination u 2 * eq1 - u 1 * eq2
  have hs : (s' - s) * (u 2 ^ 2 - u 3 * u 1) = 0 := by
    linear_combination u 2 * eq2 - u 3 * eq1
  have hr0 : r' - r = 0 := (mul_eq_zero.mp hr).resolve_right hdet
  have hs0 : s' - s = 0 := (mul_eq_zero.mp hs).resolve_right hdet
  exact ⟨sub_eq_zero.mp hr0, sub_eq_zero.mp hs0⟩

private lemma thLinPow_discriminant {a b c d r s u₀ u₁ : ℂ}
    (hr : -(d * (2 * a - b - c)) = r) (hs : -(a * d ^ 2 * (a - c)) = s)
    (hu₁ : d * (b + c) = u₁) (hu₀ : a * c * d ^ 2 = s * u₀) :
    (u₁ - r) ^ 2 = 4 * s * (u₀ - 1) ∧ (u₁ = r → s = 0) := by
  have h2ad : 2 * a * d = u₁ - r := by linear_combination -hr + hu₁
  have hsq : 4 * s * (u₀ - 1) = (2 * a * d) ^ 2 := by
    linear_combination -4 * hu₀ + 4 * hs
  refine ⟨by rw [hsq, h2ad], ?_⟩
  intro heq
  have had : a * d = 0 := by
    have : 2 * (a * d) = 0 := by linear_combination h2ad + heq
    exact (mul_eq_zero.mp this).resolve_left (by norm_num)
  linear_combination -hs - d * (a - c) * had

/-! ### Theorem 2: `gibonacci_mul_add_eq_toeplitzHessenberg_det_iff` -/

/-- **Multiples of a shifted Gibonacci sequence that are Toeplitz–Hessenberg determinants.** Let
$y$ and $z$ be non-negative integers, not both zero, and let $(G_k)$ be the Gibonacci sequence
with $G_0 = y$ and $G_1 = z$. For complex numbers $a, b, c, d$ and $n \ge 1$, let
$u_n(a, b, c, d)$ be the determinant of the $n \times n$ matrix whose entry in row $i$ and column
$j$ is $a$ if $j = i + 1$, is $(bp + c) d^p$ with $p = i - j + 1$ if $j \le i$, and is $0$ if
$j > i + 1$. Let $m \ge 3$ and let $k$ be a nonzero complex number. There are complex numbers
$a, b, c, d$ with $k G_{n+m} = u_n(a, b, c, d)$ for every $n \ge 1$ if and only if there is a
complex number $D$ with $D^2 = (-1)^m (y^2 + yz - z^2)$ and
$k = (G_{m+2} + G_m + 2D) / G_{m+1}^2$.

This is the uniqueness part of Theorem 2 of the source. The case $k = 0$ is excluded: there any
$a, b, c$ with $d = 0$ work trivially, since $u_n(a, b, c, 0) = 0$.

Source: Taras Goy and Mark Shattuck, *Determinantal Representations of Some Classical
Recurrent Sequences*, INTEGERS 25 (2025), Article A97, Theorem 2 (`integers-2025-A97-thm-2`). -/
public theorem gibonacci_mul_add_eq_toeplitzHessenberg_det_iff (y z : ℤ) (hy : 0 ≤ y)
    (hz : 0 ≤ z) (hyz : y ≠ 0 ∨ z ≠ 0) (m : ℕ) (hm : 3 ≤ m) (k : ℂ) (hk : k ≠ 0) :
    (∃ a b c d : ℂ, ∀ n : ℕ, 1 ≤ n →
      k * (gibonacciNumber y z (n + m) : ℂ) =
        Matrix.det (fun i j : Fin n =>
          if (j : ℕ) ≤ (i : ℕ) + 1 then
            (if (i : ℕ) + 1 - (j : ℕ) = 0 then a
              else (b * (((i : ℕ) + 1 - (j : ℕ) : ℕ) : ℂ) + c) * d ^ ((i : ℕ) + 1 - (j : ℕ)))
          else 0)) ↔
      ∃ D : ℂ, D ^ 2 = (-1) ^ m * ((y : ℂ) ^ 2 + y * z - z ^ 2) ∧
        k = ((gibonacciNumber y z (m + 2) : ℂ) + gibonacciNumber y z m + 2 * D) /
          (gibonacciNumber y z (m + 1) : ℂ) ^ 2 := by
  let G (j : ℕ) : ℂ := (gibonacciNumber y z j : ℂ)
  have hGstep (j : ℕ) : G (j + 2) = G (j + 1) + G j := by
    dsimp only [G]; rw [gibonacciNumber, Int.cast_add]
  have hGm1_ne : G (m + 1) ≠ 0 := by
    dsimp only [G]; exact_mod_cast (gibonacci_pos_of_ge_two y z hy hz hyz (by omega)).ne'
  have hCassini : G (m + 2) * G m - G (m + 1) ^ 2 =
      (-1 : ℂ) ^ (m + 1) * ((z : ℂ) ^ 2 - y * z - y ^ 2) := by
    have hc := gibonacci_cassini_of_pos y z (m + 1) (by omega)
    rw [Nat.add_sub_cancel] at hc
    dsimp only [G]; exact_mod_cast hc
  have hGm_lt : G m ≠ G (m + 1) := by
    have hpos : 0 < gibonacciNumber y z (m - 1) :=
      gibonacci_pos_of_ge_two y z hy hz hyz (by omega)
    have hst : gibonacciNumber y z (m + 1) =
        gibonacciNumber y z m + gibonacciNumber y z (m - 1) := by
      rw [show m + 1 = (m - 1) + 2 by omega, gibonacciNumber,
        show m - 1 + 1 = m by omega]
    dsimp only [G]
    exact_mod_cast (show gibonacciNumber y z m ≠ gibonacciNumber y z (m + 1) by omega)
  constructor
  · rintro ⟨a, b, c, d, h⟩
    let u : ℕ → ℂ := fun n => k * G (n + m)
    have hrec : ∀ n : ℕ, 1 ≤ n → u (n + 2) = 1 * u (n + 1) + 1 * u n := by
      intro n _
      dsimp only [u]
      rw [show n + 2 + m = (n + m) + 2 by omega, show n + 1 + m = (n + m) + 1 by omega, hGstep]
      ring
    have hdet : u 2 ^ 2 - u 3 * u 1 ≠ 0 := by
      have hc := gibonacci_cassini_of_pos y z (m + 2) (by omega)
      rw [show m + 2 - 1 = m + 1 by omega] at hc
      have hcC : G (m + 3) * G (m + 1) - G (m + 2) ^ 2 =
          (-1 : ℂ) ^ (m + 2) * ((z : ℂ) ^ 2 - y * z - y ^ 2) := by
        dsimp only [G]; exact_mod_cast hc
      have hrel : u 2 ^ 2 - u 3 * u 1 =
          k ^ 2 * ((-1 : ℂ) ^ (m + 2) * ((y : ℂ) ^ 2 + y * z - z ^ 2)) := by
        dsimp only [u]
        rw [show 2 + m = m + 2 by omega, show 3 + m = m + 3 by omega, show 1 + m = m + 1 by omega]
        linear_combination -(k ^ 2 * hcC)
      rw [hrel]
      exact mul_ne_zero (pow_ne_zero 2 hk)
        (mul_ne_zero (pow_ne_zero _ (by norm_num)) (yz_quad_ne_zero y z hyz))
    obtain ⟨hr, hs⟩ := thLinPow_unique_rs u h hrec hdet
    obtain ⟨h1, h2, _⟩ := thLinPow_recurrence a b c d
    have hu₁ : d * (b + c) = k * G (m + 1) := by
      have := h 1 (by omega); rw [add_comm 1 m] at this; exact h1.symm.trans this.symm
    have hu₀ : a * c * d ^ 2 = 1 * (k * G m) := by
      have h2' := h 2 (by omega)
      rw [add_comm 2 m] at h2'
      have h2eq : k * G (m + 2) = 1 * (k * G (m + 1)) + a * c * d ^ 2 := by
        change k * G (m + 2) = thLinPow a b c d 2 at h2'
        rw [h2', h2, hr, h1, hu₁]
      linear_combination -h2eq + k * hGstep m
    obtain ⟨hdisc, _⟩ := thLinPow_discriminant hr hs hu₁ hu₀
    refine ⟨(G (m + 1) ^ 2 * k - (G (m + 2) + G m)) / 2, ?_, ?_⟩
    · have hpow : (-1 : ℂ) ^ (m + 1) = -(-1 : ℂ) ^ m := by rw [pow_succ]; ring
      rw [hGstep m] at hCassini ⊢
      linear_combination (1 / 4 : ℂ) * G (m + 1) ^ 2 * hdisc + hCassini +
        ((z : ℂ) ^ 2 - y * z - y ^ 2) * hpow
    · dsimp only [G] at hGm1_ne ⊢
      field_simp [hGm1_ne]; ring
  · rintro ⟨D, hD, hk_eq⟩
    have hpow : (-1 : ℂ) ^ (m + 1) = -(-1 : ℂ) ^ m := by rw [pow_succ]; ring
    have hdisc : (k * G (m + 1) - 1) ^ 2 = 4 * (k * G m - 1) := by
      have h1 : G (m + 1) ^ 2 * k = G (m + 2) + G m + 2 * D := by
        dsimp only [G] at hGm1_ne ⊢
        rw [hk_eq]; field_simp [hGm1_ne]
      have hquad : (G (m + 1) ^ 2 * k - (G (m + 2) + G m)) ^ 2 = 4 * D ^ 2 := by
        linear_combination (G (m + 1) ^ 2 * k - (G (m + 2) + G m) + 2 * D) * h1
      have hkey : G (m + 1) ^ 2 * ((k * G (m + 1) - 1) ^ 2 - 4 * (k * G m - 1)) = 0 := by
        rw [hGstep m] at hquad hCassini
        linear_combination hquad + 4 * hD - 4 * hCassini -
          4 * ((z : ℂ) ^ 2 - y * z - y ^ 2) * hpow
      exact sub_eq_zero.mp ((mul_eq_zero.mp hkey).resolve_left (pow_ne_zero 2 hGm1_ne))
    let a : ℂ := (k * G (m + 1) - 1) / 2
    have ha : a ≠ 0 := by
      intro h0
      have h1 : k * G (m + 1) = 1 := by dsimp only [a] at h0; linear_combination 2 * h0
      rw [h1] at hdisc
      have h2 : k * G m = 1 := by linear_combination -(1 / 4 : ℂ) * hdisc
      exact hGm_lt ((mul_left_cancel₀ hk) (h2.trans h1.symm))
    let c : ℂ := k * G m / a
    let b : ℂ := k * G (m + 1) - c
    refine ⟨a, b, c, 1, fun n hn => ?_⟩
    symm
    have hac : a * c = k * G m := mul_div_cancel₀ _ ha
    have hr : -(1 * (2 * a - b - c)) = 1 := by dsimp only [a, b]; ring
    have hs : -(a * 1 ^ 2 * (a - c)) = 1 := by
      have ha2 : 4 * a ^ 2 = 4 * (k * G m - 1) := by
        dsimp only [a]; linear_combination hdisc
      linear_combination -(1 / 4 : ℂ) * ha2 + hac
    exact thLinPow_eq_of_recurrence a b c 1 (fun j => k * G (j + m))
      (by dsimp only [b]; rw [add_comm 1 m]; ring)
      (by
        rw [hr, one_pow, mul_one, hac, add_comm 2 m, add_comm 1 m, hGstep m]
        ring)
      (fun j _ => by
        have hneg : a * 1 ^ 2 * (a - c) = -1 := by linear_combination -hs
        rw [hr, hneg]
        have hstep := hGstep (j + m)
        rw [show j + 2 + m = j + m + 2 by omega, show j + 1 + m = j + m + 1 by omega]
        linear_combination k * hstep) n hn

/-! ### Theorem 3: `gibonacci_mul_add_eq_composition_sum` -/

private lemma gibonacci_scaled_sum_helper (r s a b D : ℂ)
    (hD : D ^ 2 = a ^ 2 + r * a * b - s * b ^ 2) (hs : s ≠ 0) (hb : b ≠ 0)
    (hB : a + D ≠ 0) (hA : r * b + 2 * (a + D) ≠ 0) (g : ℕ → ℂ) (hg₁ : g 1 = b)
    (hg₂ : g 2 = r * b + a) (hg : ∀ k, g (k + 2) = r * g (k + 1) + s * g k)
    (n : ℕ) (hn : 1 ≤ n) :
    let B := a + D
    let A := r * b + 2 * B
    g n = A ^ (n - 1) / (b ^ ((n : ℤ) - 2) * B ^ n) *
      ∑ c : Composition n, (-B ^ 2 / A) ^ (n - c.length) *
        ∏ i : Fin c.length, (D * (c.blocksFun i : ℂ) + a) := by
  let B := a + D
  let A := r * b + 2 * B
  have hB' : B ≠ 0 := hB
  have hA' : A ≠ 0 := hA
  let x := -B ^ 2 / A
  let q := b * B / A
  let R := r * q
  let S := s * q ^ 2
  have hx : x ≠ 0 := div_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ hB')) hA'
  have hq : q ≠ 0 := div_ne_zero (mul_ne_zero hb hB') hA'
  have hS : S ≠ 0 := mul_ne_zero hs (pow_ne_zero _ hq)
  let p := -(a * x) / S
  have hp : p * S = -(a * x) := div_mul_cancel₀ _ hS
  have hRB : R - B = 2 * x := by
    dsimp only [R, q, x]
    field_simp [hA']
    dsimp only [A]
    ring
  have hxs : x ^ 2 + a * x = -S := by
    dsimp only [x, S, q]
    field_simp [hA']
    dsimp only [A, B]
    linear_combination hD
  have hdisc : (B - R) ^ 2 = 4 * S * (p - 1) := by
    have : 4 * S * (p - 1) = 4 * x ^ 2 := by linear_combination 4 * hp - 4 * hxs
    rw [this, show B - R = -(R - B) by ring, hRB]; ring
  have hdisc0 : 4 * S * (p - 1) ≠ 0 := by
    rw [← hdisc, show B - R = -(R - B) by ring, hRB]
    exact pow_ne_zero 2 (neg_ne_zero.mpr (mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0) hx))
  have he : 2 * p * S / (R - B) = -a := by
    rw [mul_assoc, hp, hRB]; field_simp [hx]
  let v : ℕ → ℂ := fun k => if k = 0 then p else A / b ^ 2 * q ^ k * g k
  have hv1 : v 1 = B := by
    simp only [v, one_ne_zero, ite_false, hg₁, pow_one, q]
    field_simp [hA', hb]
  have hvrec : ∀ k, v (k + 2) = R * v (k + 1) + S * v k := by
    intro k
    cases k with
    | zero =>
      simp only [v, zero_add, show (2 : ℕ) ≠ 0 by decide, show (1 : ℕ) ≠ 0 by decide, ite_false,
        ite_true, hg₁, hg₂, pow_one]
      have hq2 : A / b ^ 2 * q ^ 2 = B ^ 2 / A := by
        dsimp only [q]; rw [div_pow, mul_pow]; field_simp [hA', hb]
      have hq1 : A / b ^ 2 * q = B / b := by
        dsimp only [q]; field_simp [hA', hb]
      rw [hq2, mul_comm S p, hp, hq1]
      dsimp only [R, q, x]
      field_simp [hA', hb]
    | succ k =>
      simp only [v, show k + 1 + 2 ≠ 0 by omega, show k + 1 + 1 ≠ 0 by omega,
        show k + 1 ≠ 0 by omega, ite_false]
      rw [hg (k + 1)]
      dsimp only [R, S]
      rw [pow_succ, pow_succ]
      ring
  have hhor := horadam_eq_composition_sum p B R S hdisc hdisc0 v rfl hv1 hvrec n hn
  simp only [v, show n ≠ 0 by omega, ite_false] at hhor
  have hsum :
      (∑ c : Composition n, ((R - B) / 2) ^ (n - c.length) *
        ∏ i : Fin c.length,
          ((B + 2 * p * S / (R - B)) * (c.blocksFun i : ℂ) - 2 * p * S / (R - B))) =
      ∑ c : Composition n, x ^ (n - c.length) *
        ∏ i : Fin c.length, (D * (c.blocksFun i : ℂ) + a) := by
    rw [he, hRB, show 2 * x / 2 = x by ring, show B + -a = D by dsimp only [B]; ring]
    refine Finset.sum_congr rfl fun c _ => ?_
    congr 1; refine Finset.prod_congr rfl fun i _ => ?_; ring
  rw [hsum] at hhor
  have hfac : A ^ (n - 1) / (b ^ ((n : ℤ) - 2) * B ^ n) * (A / b ^ 2 * q ^ n) = 1 := by
    rw [zpow_sub₀ hb, zpow_natCast, zpow_ofNat]
    dsimp only [q]
    rw [div_pow, mul_pow]
    have hAn : A ^ n = A ^ (n - 1) * A := by rw [← pow_succ, Nat.sub_add_cancel hn]
    rw [hAn]
    field_simp [hb, hA', hB']
  calc g n = 1 * g n := (one_mul _).symm
    _ = (A ^ (n - 1) / (b ^ ((n : ℤ) - 2) * B ^ n) * (A / b ^ 2 * q ^ n)) * g n := by rw [hfac]
    _ = A ^ (n - 1) / (b ^ ((n : ℤ) - 2) * B ^ n) * (A / b ^ 2 * q ^ n * g n) := by ring
    _ = _ := by rw [hhor]

/-- **Subsequences $G_{\ell n + m}$ of a Gibonacci sequence as composition sums.** Let $y$ and $z$
be non-negative integers, not both zero, let $(G_k)$ be the Gibonacci sequence with $G_0 = y$
and $G_1 = z$, and let $L_k$ be the Lucas numbers. Let $\ell \ge 1$, $m \ge 0$ and $n \ge 1$, and
let $E$ be a complex number with $E^2 = (-1)^\ell G_\ell (G_\ell - L_\ell y) + y^2$ if $m$ is
even and $E^2 = (-1)^\ell G_{\ell+1} (G_{\ell+1} - L_\ell z) + z^2$ if $m$ is odd. Write
$A = L_\ell G_{\ell+m} - 2(-1)^\ell G_m + 2E$ and $B = (-1)^{\ell+1} G_m + E$, and assume that
$m \ge \ell + 2$ or $G_{\ell+m} B \ne 0$. Then
$$G_{\ell n + m} = \frac{A^{n-1}}{G_{\ell+m}^{n-2} B^n} \sum_c \left(-\frac{B^2}{A}\right)^{n-r}
\prod_{i=1}^{r} (E c_i - (-1)^\ell G_m),$$
where the sum runs over all compositions $c = (c_1, \dots, c_r)$ of $n$ (tuples of positive
integers with $c_1 + \dots + c_r = n$) and $r$ is the number of parts of $c$.

This is identity (35) of the source; for $0 \le m \le \ell + 1$ the condition $G_{\ell+m} B \ne 0$
is the source's sufficient condition.

Source: Taras Goy and Mark Shattuck, *Determinantal Representations of Some Classical
Recurrent Sequences*, INTEGERS 25 (2025), Article A97, Theorem 3 (`integers-2025-A97-thm-3`). -/
public theorem gibonacci_mul_add_eq_composition_sum (y z : ℤ) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hyz : y ≠ 0 ∨ z ≠ 0) (ℓ m : ℕ) (hℓ : 1 ≤ ℓ) (E : ℂ)
    (hE : E ^ 2 = if Even m then
        (-1) ^ ℓ * (gibonacciNumber y z ℓ : ℂ) *
          ((gibonacciNumber y z ℓ : ℂ) - lucasNumber ℓ * y) + (y : ℂ) ^ 2
      else
        (-1) ^ ℓ * (gibonacciNumber y z (ℓ + 1) : ℂ) *
          ((gibonacciNumber y z (ℓ + 1) : ℂ) - lucasNumber ℓ * z) + (z : ℂ) ^ 2)
    (hm : ℓ + 2 ≤ m ∨
      (gibonacciNumber y z (ℓ + m) : ℂ) * ((-1) ^ (ℓ + 1) * gibonacciNumber y z m + E) ≠ 0)
    (n : ℕ) (hn : 1 ≤ n) :
    (gibonacciNumber y z (ℓ * n + m) : ℂ) =
      ((lucasNumber ℓ : ℂ) * gibonacciNumber y z (ℓ + m) -
          2 * (-1) ^ ℓ * gibonacciNumber y z m + 2 * E) ^ (n - 1) /
        ((gibonacciNumber y z (ℓ + m) : ℂ) ^ ((n : ℤ) - 2) *
          ((-1) ^ (ℓ + 1) * (gibonacciNumber y z m : ℂ) + E) ^ n) *
      ∑ c : Composition n,
        (-((-1) ^ (ℓ + 1) * (gibonacciNumber y z m : ℂ) + E) ^ 2 /
          ((lucasNumber ℓ : ℂ) * gibonacciNumber y z (ℓ + m) -
            2 * (-1) ^ ℓ * gibonacciNumber y z m + 2 * E)) ^ (n - c.length) *
        ∏ i : Fin c.length,
          (E * (c.blocksFun i : ℂ) - (-1) ^ ℓ * gibonacciNumber y z m) := by
  let G (j : ℕ) : ℂ := (gibonacciNumber y z j : ℂ)
  let r : ℂ := (lucasNumber ℓ : ℂ)
  let s : ℂ := -(-1 : ℂ) ^ ℓ
  let a : ℂ := (-1 : ℂ) ^ (ℓ + 1) * G m
  let b : ℂ := G (ℓ + m)
  have hs : s ≠ 0 := neg_ne_zero.mpr (pow_ne_zero _ (by norm_num))
  have hE_eq : E ^ 2 = a ^ 2 + r * a * b - s * b ^ 2 := by
    have hinv_m := gibonacci_quad_form_inv y z ℓ hℓ m
    have hinv_mC : (-1 : ℂ) ^ ℓ * G (m + ℓ) * (G (m + ℓ) - r * G m) + G m ^ 2 =
        (-1 : ℂ) ^ (m + ℓ) * (Nat.fib ℓ : ℂ) ^ 2 * ((z : ℂ) ^ 2 - y * z - y ^ 2) := by
      dsimp only [G, r]; exact_mod_cast hinv_m
    have hinv_0 := gibonacci_quad_form_inv y z ℓ hℓ 0
    have hinv_1 := gibonacci_quad_form_inv y z ℓ hℓ 1
    have hE_val : E ^ 2 = (-1 : ℂ) ^ (m + ℓ) * (Nat.fib ℓ : ℂ) ^ 2 *
        ((z : ℂ) ^ 2 - y * z - y ^ 2) := by
      by_cases hev : Even m
      · simp only [hev, ↓reduceIte] at hE
        have h0C : (-1 : ℂ) ^ ℓ * G ℓ * (G ℓ - r * y) + (y : ℂ) ^ 2 =
            (-1 : ℂ) ^ ℓ * (Nat.fib ℓ : ℂ) ^ 2 * ((z : ℂ) ^ 2 - y * z - y ^ 2) := by
          dsimp only [G, r]; exact_mod_cast (by simpa [gibonacciNumber] using hinv_0)
        rw [hE, h0C, pow_add, hev.neg_one_pow, one_mul]
      · simp only [hev, ↓reduceIte] at hE
        have hodd : Odd m := Nat.not_even_iff_odd.mp hev
        have h1C : (-1 : ℂ) ^ ℓ * G (ℓ + 1) * (G (ℓ + 1) - r * z) + (z : ℂ) ^ 2 =
            (-1 : ℂ) ^ (1 + ℓ) * (Nat.fib ℓ : ℂ) ^ 2 * ((z : ℂ) ^ 2 - y * z - y ^ 2) := by
          dsimp only [G, r]
          rw [show ℓ + 1 = 1 + ℓ by omega]
          exact_mod_cast (by simpa [gibonacciNumber] using hinv_1)
        rw [hE, h1C, pow_add, pow_add, pow_one, hodd.neg_one_pow]
    rw [hE_val, ← hinv_mC, show m + ℓ = ℓ + m by omega]
    dsimp only [a, b, s]
    rw [mul_pow, pow_succ (-1 : ℂ) ℓ]
    have hsq' : (-1 : ℂ) ^ ℓ * (-1 : ℂ) ^ ℓ = 1 := by rw [← mul_pow]; norm_num
    linear_combination -G m ^ 2 * hsq'
  have hbB : b ≠ 0 ∧ a + E ≠ 0 := by
    rcases hm with hm | hmul
    · have hb : b ≠ 0 := by
        dsimp only [b, G]
        exact_mod_cast (gibonacci_pos_of_ge_two y z hy hz hyz (by omega)).ne'
      refine ⟨hb, ?_⟩
      intro hB0
      have hEa : E = -a := by linear_combination hB0
      rw [hEa] at hE_eq
      have hfac : b * (r * a - s * b) = 0 := by linear_combination -hE_eq
      have hlin : r * a - s * b = 0 := (mul_eq_zero.mp hfac).resolve_left hb
      have hst := gibonacci_stride_recurrence_clean y z ℓ hℓ (m - ℓ)
      have hstC : G (m + ℓ) = r * G m - (-1 : ℂ) ^ ℓ * G (m - ℓ) := by
        rw [show m - ℓ + 2 * ℓ = m + ℓ by omega, show m - ℓ + ℓ = m by omega] at hst
        dsimp only [G, r]; exact_mod_cast hst
      have hGmℓ : (-1 : ℂ) ^ ℓ * G (m - ℓ) = 0 := by
        have hlin' : (-1 : ℂ) ^ ℓ * (G (m + ℓ) - r * G m) = 0 := by
          dsimp only [a, b, s] at hlin
          rw [show ℓ + m = m + ℓ by omega, pow_succ] at hlin
          linear_combination hlin
        have h0 : G (m + ℓ) - r * G m = 0 :=
          (mul_eq_zero.mp hlin').resolve_left (pow_ne_zero _ (by norm_num))
        linear_combination hstC - h0
      have hne0 : G (m - ℓ) ≠ 0 := by
        dsimp only [G]
        exact_mod_cast (gibonacci_pos_of_ge_two y z hy hz hyz (by omega)).ne'
      exact mul_ne_zero (pow_ne_zero _ (by norm_num)) hne0 hGmℓ
    · exact ⟨left_ne_zero_of_mul hmul, right_ne_zero_of_mul hmul⟩
  have hA : r * b + 2 * (a + E) ≠ 0 := by
    intro h0
    have hEa : E = -(r * b + 2 * a) / 2 := by linear_combination (1 / 2 : ℂ) * h0
    rw [hEa] at hE_eq
    have hL2' : (lucasNumber ℓ : ℤ) ^ 2 - 4 * (-1 : ℤ) ^ ℓ = 5 * (Nat.fib ℓ : ℤ) ^ 2 := by
      have hL := lucas_eq_fib_add_fib_int ℓ hℓ
      have hf : (Nat.fib (ℓ + 1) : ℤ) = Nat.fib ℓ + Nat.fib (ℓ - 1) := by
        obtain ⟨k, rfl⟩ : ∃ k, ℓ = k + 1 := ⟨ℓ - 1, by omega⟩
        exact_mod_cast (Nat.fib_add_two (n := k)).trans (Nat.add_comm _ _)
      have hc := gibonacci_cassini_of_pos 0 1 ℓ hℓ
      simp only [gibonacci_zero_one_eq_fib] at hc
      rw [hL, hf]
      rw [hf] at hc
      linear_combination 4 * hc
    have hL2C : r ^ 2 + 4 * s = 5 * (Nat.fib ℓ : ℂ) ^ 2 := by
      have h : (lucasNumber ℓ : ℂ) ^ 2 - 4 * (-1 : ℂ) ^ ℓ = 5 * (Nat.fib ℓ : ℂ) ^ 2 := by
        exact_mod_cast hL2'
      dsimp only [r, s]; linear_combination h
    have hprod : 5 * (Nat.fib ℓ : ℂ) ^ 2 * b ^ 2 = 0 := by
      linear_combination 4 * hE_eq - b ^ 2 * hL2C
    have hfne : (Nat.fib ℓ : ℂ) ≠ 0 := by exact_mod_cast (fib_pos_of_pos hℓ).ne'
    exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hfne))
      (pow_ne_zero 2 hbB.1) hprod
  have hscaled := gibonacci_scaled_sum_helper r s a b E hE_eq hs hbB.1 hbB.2 hA
    (fun k => G (ℓ * k + m))
    (by simp only [b, mul_one])
    (by
      have hst := gibonacci_stride_recurrence_clean y z ℓ hℓ m
      have hstC : G (m + 2 * ℓ) = r * G (m + ℓ) - (-1 : ℂ) ^ ℓ * G m := by
        dsimp only [G, r]; exact_mod_cast hst
      rw [show ℓ * 2 + m = m + 2 * ℓ by omega, hstC, show m + ℓ = ℓ + m by omega]
      dsimp only [a, b]; rw [pow_succ]; ring)
    (fun k => by
      have hst := gibonacci_stride_recurrence_clean y z ℓ hℓ (ℓ * k + m)
      have hstC : G (ℓ * k + m + 2 * ℓ) =
          r * G (ℓ * k + m + ℓ) - (-1 : ℂ) ^ ℓ * G (ℓ * k + m) := by
        dsimp only [G, r]; exact_mod_cast hst
      rw [show ℓ * (k + 2) + m = ℓ * k + m + 2 * ℓ by ring,
        show ℓ * (k + 1) + m = ℓ * k + m + ℓ by ring, hstC]
      dsimp only [s]; ring) n hn
  have hAeq : r * b + 2 * (a + E) =
      r * b - 2 * (-1 : ℂ) ^ ℓ * G m + 2 * E := by
    dsimp only [a]; rw [pow_succ]; ring
  have hterm : ∀ c : Composition n,
      (∏ i : Fin c.length, (E * (c.blocksFun i : ℂ) + a)) =
        ∏ i : Fin c.length, (E * (c.blocksFun i : ℂ) - (-1 : ℂ) ^ ℓ * G m) := by
    intro c; refine Finset.prod_congr rfl fun i _ => ?_
    dsimp only [a]; rw [pow_succ]; ring
  dsimp only at hscaled
  rw [hAeq] at hscaled
  simpa only [hterm] using hscaled

end

end MetaMathlibExt
