/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Polynomial.GeometricGcd
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.EuclideanDomain.Basic
import Mathlib.Algebra.Field.ZMod

/-! # Normalization, zero exponents, and positive characteristic -/

open MathlibExt Polynomial

variable {K : Type*} [Field K]

-- The universal property gives the normalized Euclidean gcd. Either input may be zero.
example [DecidableEq K] (a b : ℕ) :
    let p := fun n : ℕ ↦ (X : K[X]) ^ n - 1
    normalize (EuclideanDomain.gcd (p a) (p b)) = p (Nat.gcd a b) := by
  intro p
  have h0 : p 0 = 0 := by simp [p]
  have hn (n : ℕ) : normalize (p n) = p n := by
    rcases n.eq_zero_or_pos with rfl | hn
    · rw [h0, normalize_zero]
    · exact (monic_X_pow_sub_one hn.ne').normalize_eq_self
  rcases a.eq_zero_or_pos with rfl | ha
  · simp [h0, hn]
  rcases b.eq_zero_or_pos with rfl | hb
  · simp [h0, hn]
  obtain ⟨hm, hd, _⟩ := gcd_X_pow_sub_one_eq (K := K) a b ha hb
  obtain ⟨hl, hr⟩ := (hd _).mp dvd_rfl
  exact (normalize_eq_normalize ((hd _).mpr (EuclideanDomain.gcd_dvd _ _))
    (EuclideanDomain.dvd_gcd hl hr)).trans hm.normalize_eq_self

-- When both exponents vanish the normalized answer is zero, not monic.
example : ¬((X : K[X]) ^ Nat.gcd 0 0 - 1).Monic := by
  simp [not_monic_zero]

-- The characteristic divides both exponents, but four does not divide six.
example : ¬((X : (ZMod 2)[X]) ^ 4 - 1 ∣ X ^ 6 - 1) := by
  rw [(gcd_X_pow_sub_one_eq (K := ZMod 2) 4 6 (by decide) (by decide)).2.2]
  decide
