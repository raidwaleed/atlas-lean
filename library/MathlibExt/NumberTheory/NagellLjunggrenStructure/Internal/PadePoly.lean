/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

noncomputable section
open Polynomial Finset

namespace MetaMathlibExt.NagellLjunggrenStructure.Internal.DiagonalPade

@[expose] public def term (n : ℕ) (s : ℝ) (i : ℕ) : ℝ :=
  (descPochhammer ℝ i).eval (n + s) / i.factorial * ((2 * n - i).choose n : ℝ)

@[expose] public def poly (n : ℕ) (s : ℝ) : ℝ[X] :=
  ∑ i ∈ range (n + 1), monomial i (term n s i)

private lemma term_step (n : ℕ) (s : ℝ) {i : ℕ} (hi : i < n) :
    (2 * (n : ℝ) - i) * (i + 1) * term n s (i + 1) =
      (n - (i : ℝ)) * (n + s - i) * term n s i := by
  have h := Nat.choose_mul_succ_eq (2 * n - (i + 1)) n
  rw [show 2 * n - (i + 1) + 1 = 2 * n - i by omega,
    show 2 * n - i - n = n - i by omega] at h
  have hc := congrArg (Nat.cast : ℕ → ℝ) h
  simp only [Nat.cast_mul, Nat.cast_sub (show i ≤ 2 * n by omega), Nat.cast_sub hi.le,
    Nat.cast_ofNat] at hc
  unfold term
  rw [descPochhammer_succ_eval, Nat.factorial_succ]
  push_cast
  field_simp
  linear_combination (descPochhammer ℝ i).eval (n + s) * (n + s - i) * hc

private lemma coeff_poly (n : ℕ) (s : ℝ) (i : ℕ) :
    (poly n s).coeff i = if i ≤ n then term n s i else 0 := by
  simp only [poly, finsetSum_coeff]
  by_cases hi : i ≤ n
  · rw [ite_eq_left hi, sum_eq_single i]
    · exact coeff_monomial_same _ _
    · intro j _ hj
      exact coeff_monomial_of_ne _ hj.symm
    · exact fun h => (h (mem_range.mpr (Nat.lt_succ_of_le hi))).elim
  · rw [ite_eq_right hi]
    refine sum_eq_zero fun j hj => coeff_monomial_of_ne _ ?_
    intro hij
    subst j
    exact hi (Nat.lt_succ_iff.mp (mem_range.mp hj))

private lemma coeff_step (n : ℕ) (s : ℝ) (i : ℕ) :
    (2 * (n : ℝ) - i) * (i + 1) * (poly n s).coeff (i + 1) =
      (n - (i : ℝ)) * (n + s - i) * (poly n s).coeff i := by
  rw [coeff_poly, coeff_poly]
  rcases lt_trichotomy i n with h | rfl | h
  · rw [ite_eq_left (show i + 1 ≤ n from h), ite_eq_left h.le]
    exact term_step n s h
  · simp
  · simp [h.not_ge, show ¬i + 1 ≤ n by omega]

private lemma coeff_euler (P : ℝ[X]) (i : ℕ) :
    (X * derivative P).coeff i = i * P.coeff i := by
  cases i with
  | zero => simp
  | succ i => rw [coeff_X_mul, coeff_derivative, mul_comm, Nat.cast_succ]

private lemma poly_ode (n : ℕ) (s : ℝ) :
    let P := poly n s
    let N : ℝ[X] := C (n : ℝ)
    X * (1 + X) * derivative (derivative P) =
      (2 * N + (2 * N - 1 + C s) * X) * derivative P - N * (N + C s) * P := by
  let P := poly n s
  have e : C (2 * (n : ℝ)) * derivative P - X * derivative (derivative P) =
      C (n * (n + s)) * P - C (2 * n + s) * (X * derivative P) +
        X * derivative (X * derivative P) := by
    ext i
    simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_euler, coeff_derivative]
    linear_combination coeff_step n s i
  simp only [derivative_mul, derivative_X, map_mul, map_add, map_ofNat] at e
  linear_combination -e

private def wr (l : ℝ) (P Q : ℝ[X]) := P * Q + C l *
  ((1 + X) * derivative P * Q - P * ((1 + X) * derivative Q))

-- The equations for opposite parameters cancel the second derivatives.
-- The Euler operator then forces every coefficient except the one at 2n to vanish.
private lemma wr_step (n : ℕ) {l a : ℝ} (ha : l * a = 1) :
    let D := wr l (poly n (-a)) (poly n a)
    X * derivative D = C ((2 * n : ℕ) : ℝ) * D := by
  have hA := poly_ode n (-a)
  have hB := poly_ode n a
  have he : C l * C a = (1 : ℝ[X]) := by rw [← map_mul, ha, map_one]
  simp only [map_neg] at hA
  dsimp only [wr]
  simp only [derivative_mul, derivative_C, derivative_add, derivative_sub, derivative_one,
    derivative_X, Nat.cast_mul, Nat.cast_ofNat, map_mul, map_ofNat]
  let A := poly n (-a)
  let B := poly n a
  linear_combination C l * B * hA - C l * A * hB +
    (2 * C (n : ℝ) * A * B - X * (derivative A * B + A * derivative B)) * he

private lemma wr_top (n : ℕ) (l a : ℝ) :
    (wr l (poly n (-a)) (poly n a)).coeff (2 * n) = term n (-a) n * term n a n := by
  have deg (s : ℝ) : (poly n s).natDegree ≤ n := by
    exact natDegree_le_iff_coeff_eq_zero.mpr fun i hi => by rw [coeff_poly, ite_eq_right hi.not_ge]
  have deg' (s : ℝ) : ((1 + X) * derivative (poly n s)).natDegree ≤ n := by
    rw [add_mul, one_mul]
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    rw [coeff_add, coeff_derivative, coeff_euler, coeff_poly, coeff_poly,
      ite_eq_right (show ¬i + 1 ≤ n by omega), ite_eq_right hi.not_ge, zero_mul, mul_zero, zero_add]
  have top (s : ℝ) : ((1 + X) * derivative (poly n s)).coeff n = n * term n s n := by
    rw [add_mul, one_mul, coeff_add, coeff_derivative, coeff_euler, coeff_poly, coeff_poly,
      ite_eq_right (Nat.not_succ_le_self n), ite_eq_left le_rfl, zero_mul, zero_add]
  rw [wr, two_mul, coeff_add, coeff_C_mul, coeff_sub,
    coeff_mul_add_eq_of_natDegree_le (deg _) (deg _),
    coeff_mul_add_eq_of_natDegree_le (deg' _) (deg _),
    coeff_mul_add_eq_of_natDegree_le (deg _) (deg' _), top, top, coeff_poly, coeff_poly,
    ite_eq_left le_rfl, ite_eq_left le_rfl]
  ring

public theorem identity (n : ℕ) {l a : ℝ} (ha : l * a = 1) (u : ℝ) :
    let A := poly n (-a)
    let B := poly n a
    A.eval u * B.eval u + l * (1 + u) *
      ((derivative A).eval u * B.eval u - A.eval u * (derivative B).eval u) =
      (term n (-a) n * term n a n) * u ^ (2 * n) := by
  let D := wr l (poly n (-a)) (poly n a)
  have hD : D = monomial (2 * n) (term n (-a) n * term n a n) := by
    ext i
    by_cases hi : i = 2 * n
    · rw [hi, coeff_monomial_same]
      exact wr_top n l a
    rw [coeff_monomial_of_ne _ hi]
    have h := congrArg (fun P : ℝ[X] => P.coeff i) (wr_step n ha)
    change (X * derivative D).coeff i = (C ((2 * n : ℕ) : ℝ) * D).coeff i at h
    rw [coeff_euler, coeff_C_mul, ← sub_eq_zero, ← sub_mul] at h
    exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr (by exact_mod_cast hi))
  have he := congrArg (fun P : ℝ[X] => P.eval u) hD
  simp only [D, wr, eval_add, eval_mul, eval_C, eval_sub, eval_X, eval_one, eval_monomial] at he
  dsimp only
  linear_combination he

end MetaMathlibExt.NagellLjunggrenStructure.Internal.DiagonalPade
