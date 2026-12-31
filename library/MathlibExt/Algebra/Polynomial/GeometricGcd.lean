/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Int.GCD
import Mathlib.RingTheory.Ideal.Quotient.Basic

/-!
# Common divisors of powers of X minus one

The argument uses the class of `X` modulo an arbitrary polynomial, not the roots of the two
polynomials. It works even when the characteristic divides both exponents.
-/

open Polynomial

namespace MathlibExt

variable {K : Type*} [Field K]

-- Modulo d, divisibility becomes a power equation. This also covers zero exponents.
private lemma dvd_X_pow_gcd_sub_one (a b : ℕ) (d : K[X]) :
    d ∣ X ^ Nat.gcd a b - 1 ↔ d ∣ X ^ a - 1 ∧ d ∣ X ^ b - 1 := by
  simp only [← Ideal.Quotient.eq_zero_iff_dvd, map_sub, map_pow, map_one, sub_eq_zero,
    pow_gcd_eq_one]

/-- **The monic gcd of powers of X minus one.** Over any field $K$, for positive integers
$a,b$, the monic greatest common divisor of $X^a-1$ and $X^b-1$ is $X^{\gcd(a,b)}-1$.
It is characterized by monicity and its divisors, which are precisely the common divisors.
In particular, $X^a-1$ divides $X^b-1$ if and only if $a$ divides $b$. -/
public theorem gcd_X_pow_sub_one_eq (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    let p := fun n : ℕ ↦ (X : K[X]) ^ n - 1
    (p (Nat.gcd a b)).Monic ∧ (∀ d : K[X], d ∣ p (Nat.gcd a b) ↔ d ∣ p a ∧ d ∣ p b) ∧
      (p a ∣ p b ↔ a ∣ b) := by
  intro p
  have hm : (p (Nat.gcd a b)).Monic := monic_X_pow_sub_one (Nat.gcd_pos_of_pos_right a hb).ne'
  refine ⟨hm, dvd_X_pow_gcd_sub_one a b, ?_, dvd_pow_sub_one_of_dvd⟩
  intro h
  have hd : p a ∣ p (Nat.gcd a b) := (dvd_X_pow_gcd_sub_one a b _).mpr ⟨dvd_rfl, h⟩
  have deg (n : ℕ) : (p n).natDegree = n := by
    simpa only [map_one] using natDegree_X_pow_sub_C (n := n) (1 : K)
  have hle := natDegree_le_of_dvd hd hm.ne_zero
  rw [deg, deg] at hle
  exact Nat.gcd_eq_left_iff_dvd.mp ((Nat.gcd_le_left b ha).antisymm hle)

end MathlibExt
