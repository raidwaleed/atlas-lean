/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.RingTheory.PrincipalIdealDomain
import MathlibExt.RingTheory.Ideal.SymbolicPowerComparison

/-! Tests for `MathlibExt.RingTheory.Ideal.SymbolicPowerComparison`. -/

open Ideal

/-- In `ℤ` the prime ideal `(3)` is maximal, so its symbolic powers are its powers. -/
example (n : ℕ) [(span {(3 : ℤ)}).IsPrime] :
    span {(3 : ℤ)} ^ n = (span {(3 : ℤ)}).symbolicPower n := by
  refine (pow_eq_symbolicPower_iff_isPrimary _).2.1 ?_ n
  exact IsPrime.to_maximal_ideal (by simp)

/-- For a prime ideal the first symbolic power is the ideal itself, as in its only minimal prime. -/
example (R : Type*) [CommRing R] (P : Ideal R) [P.IsPrime] : P.symbolicPower 1 = P := by
  have h := ((pow_eq_symbolicPower_iff_isPrimary P).1 1 one_ne_zero).2
    (by rw [pow_one]; exact IsPrime.isPrimary ‹_›)
  rw [← h, pow_one]

/-- The symbolic power is contained in every primary ideal with the same radical that contains the
ordinary power. -/
example (R : Type*) [CommRing R] (P Q : Ideal R) [P.IsPrime] {n : ℕ} (hn : n ≠ 0)
    (hQ : Q.IsPrimary) (hr : Q.radical = P) (h : P ^ n ≤ Q) : P.symbolicPower n ≤ Q :=
  (symbolicPower_mem_decomposition_and_isLeast P hn).2.2 ⟨hQ, hr, h⟩

/-- For the quadric cone `x y = z ^ 2` the square of `P = (x, z)` is not primary. -/
example : ∃ (R : Type) (_ : CommRing R) (P : Ideal R) (_ : P.IsPrime), ¬ (P ^ 2).IsPrimary := by
  obtain ⟨hP, -, -, h⟩ := mk_X_mem_symbolicPower_and_notMem_pow ℚ one_lt_two
  exact ⟨_, _, _, hP, fun h1 =>
    h.ne (((pow_eq_symbolicPower_iff_isPrimary _).1 2 two_ne_zero).2 h1)⟩

/-- A flat extension with a prime extended ideal: every ring over itself. -/
example (R : Type*) [CommRing R] (P : Ideal R) [P.IsPrime] [(P.map (algebraMap R R)).IsPrime]
    (n : ℕ) : (P.symbolicPower n).map (algebraMap R R) =
      (P.map (algebraMap R R)).symbolicPower n :=
  map_symbolicPower_of_flat P n
