/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.LaurentSeriesBoundedPartialQuotientsComplete

namespace MetaMathlibExtTest

open MetaMathlibExt

/-! ### Positive tests for all 5 proved theorems -/

example :
    ∃ f : LaurentSeries (ZMod 2),
      f ^ 3 + polyToLaurentInv (1 : Polynomial (ZMod 2)) * f ^ 2 +
          polyToLaurentInv (Polynomial.X : Polynomial (ZMod 2)) * f +
          polyToLaurentInv (1 : Polynomial (ZMod 2)) *
            polyToLaurentInv (Polynomial.X : Polynomial (ZMod 2)) + 1 = 0 ∧
        laurentPartialQuotient f 0 = polyToLaurentInv (1 : Polynomial (ZMod 2)) ∧
        laurentPartialQuotient f 1 =
          polyToLaurentInv ((Polynomial.X : Polynomial (ZMod 2)) + 1) ∧
        laurentPartialQuotient f 2 =
          polyToLaurentInv ((Polynomial.X : Polynomial (ZMod 2)) ^ 2 + 1) := by
  have h0 : (Polynomial.X : Polynomial (ZMod 2)) + 1 ^ (2 ^ 1) ≠ 0 := by
    intro h
    have := congrArg (fun p : Polynomial (ZMod 2) => p.coeff 1) h
    simp [Polynomial.coeff_one] at this
  have h1 : (Polynomial.X : Polynomial (ZMod 2)) + 1 ^ (2 ^ 1) ≠ 1 := by
    intro h
    have := congrArg (fun p : Polynomial (ZMod 2) => p.coeff 1) h
    simp [Polynomial.coeff_one] at this
  obtain ⟨f, hroot, hb0, hbk⟩ :=
    baumSweet_exists_root_continuedFraction 1 Polynomial.X 1 h0 h1
  refine ⟨f, by simpa using hroot, hb0, ?_, ?_⟩
  · simpa using hbk 1 (by decide)
  · simpa using hbk 2 (by decide)

example (α : LaurentSeries (ZMod 2))
    (hroot : laurentInvVar (ZMod 2) * α ^ 3 + α + laurentInvVar (ZMod 2) = 0) :
    (laurentPartialQuotient α 5).coeff (-3) = 0 :=
  baumSweet_x_cubic_partialQuotient_degree_le_two α hroot 5 (-3) (by decide)

example (f : LaurentSeries (ZMod 2))
    (hf : f ^ 3 + (polyToLaurentInv ((Polynomial.X : Polynomial (ZMod 2)) ^ 2 + 1))⁻¹ * f +
      1 = 0) :
    LaurentHasBoundedPartialQuotients f := by
  have hp : 1 ≤ ((Polynomial.X : Polynomial (ZMod 2)) ^ 2 + 1).natDegree := by
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
    · simp
    · simp
  exact baumSweet_cubic_boundedPartialQuotients _ hp f hf

example (f : LaurentSeries (ZMod 2))
    (hf : f ^ (2 ^ 2 + 1) + (polyToLaurentInv (Polynomial.X : Polynomial (ZMod 2)))⁻¹ * f +
      1 = 0) :
    ¬ LaurentHasBoundedPartialQuotients f :=
  baumSweet_unboundedPartialQuotients 2 (by decide) Polynomial.X (by simp) f hf

example (α : LaurentSeries (ZMod 2)) (hdeg : α.order < 0)
    (hroot : laurentInvVar (ZMod 2) ^ 2 * α ^ 3 +
      polyToLaurentInv ((Polynomial.X : Polynomial (ZMod 2)) ^ 4 + Polynomial.X + 1) * α ^ 2 +
      1 = 0) :
    LaurentHasBoundedPartialQuotients α := by
  set A : Polynomial (ZMod 2) := Polynomial.X ^ 4 + Polynomial.X + 1
  have hA : A.natDegree = 2 * 2 := by
    have h1 : ((Polynomial.X : Polynomial (ZMod 2)) + 1).natDegree <
        ((Polynomial.X : Polynomial (ZMod 2)) ^ 4).natDegree := by
      have hX1 : ((Polynomial.X : Polynomial (ZMod 2)) + 1).natDegree = 1 := by
        rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt] <;> simp
      rw [hX1, Polynomial.natDegree_X_pow]
      decide
    have hA_eq : A = Polynomial.X ^ 4 + (Polynomial.X + 1) := by ring
    rw [hA_eq, Polynomial.natDegree_add_eq_left_of_natDegree_lt h1, Polynomial.natDegree_X_pow]
  have hA₁ : A.coeff 1 = 1 := by
    simp [A, Polynomial.coeff_X_pow, Polynomial.coeff_one]
  have hA₀ : A.coeff 0 = 1 := by
    simp [A]
  exact ayadi_cubic_boundedPartialQuotients 2 (by decide) A hA hA₁ hA₀ α hdeg hroot

/-! ### Negative boundary tests -/

/-- Dropping `hn : 1 < n` in `baumSweet_unboundedPartialQuotients` fails at `n = 1`, `g = X`:
every root of `f^(2^1 + 1) + X⁻¹ f + 1 = 0` has bounded partial quotients. -/
example (f : LaurentSeries (ZMod 2))
    (hf : f ^ (2 ^ 1 + 1) + (polyToLaurentInv (Polynomial.X : Polynomial (ZMod 2)))⁻¹ * f +
      1 = 0) :
    ¬ (¬ LaurentHasBoundedPartialQuotients f) :=
  not_not.mpr (baumSweet_cubic_boundedPartialQuotients Polynomial.X (by simp) f hf)

/-- Dropping `h0 : P + Q^(2^n) ≠ 0` in `baumSweet_exists_root_continuedFraction` fails at
`n = 0`, `P = 0`, `Q = 0`: the equation `f^2 + 1 = 0` has unique root `f = 1` in `𝔽₂((x⁻¹))`,
whose 0-th partial quotient is `1 ≠ 0 = Q`. -/
example :
    ¬ ∃ f : LaurentSeries (ZMod 2),
      f ^ (2 ^ 0 + 1) + polyToLaurentInv (0 : Polynomial (ZMod 2)) * f ^ (2 ^ 0) +
          polyToLaurentInv (0 : Polynomial (ZMod 2)) * f +
          polyToLaurentInv (0 : Polynomial (ZMod 2)) *
            polyToLaurentInv (0 : Polynomial (ZMod 2)) + 1 = 0 ∧
        laurentPartialQuotient f 0 = polyToLaurentInv (0 : Polynomial (ZMod 2)) := by
  rintro ⟨f, hroot, hb0⟩
  simp only [pow_zero, pow_one, polyToLaurentInv_zero, zero_mul, add_zero] at hroot hb0
  have hf1 : f = 1 := by
    have hsq : (f + 1) ^ 2 = 0 := by
      have h2 : (2 : LaurentSeries (ZMod 2)) = 0 := by
        have h : (1 : ZMod 2) + 1 = 0 := by decide
        have := congrArg (HahnSeries.C : ZMod 2 →+* LaurentSeries (ZMod 2)) h
        rw [map_add, map_one, map_zero] at this
        rw [show (2 : LaurentSeries (ZMod 2)) = 1 + 1 by ring]
        exact this
      calc
        (f + 1) ^ 2 = f ^ 2 + 1 + 2 * f := by ring
        _ = 0 := by rw [hroot, h2, zero_mul, add_zero]
    have h0 : f + 1 = 0 := mul_self_eq_zero.mp (by rwa [← pow_two])
    have h11 : (1 : LaurentSeries (ZMod 2)) + 1 = 0 := by
      have h : (1 : ZMod 2) + 1 = 0 := by decide
      have := congrArg (HahnSeries.C : ZMod 2 →+* LaurentSeries (ZMod 2)) h
      simpa using this
    calc
      f = (f + 1) + 1 := by rw [add_assoc, h11, add_zero]
      _ = 1 := by rw [h0, zero_add]
  rw [hf1] at hb0
  have hc0 := congrArg (fun s : LaurentSeries (ZMod 2) => s.coeff 0) hb0
  simp [laurentPartialQuotient, laurentCompleteQuotient, laurentPolyPart_coeff] at hc0

end MetaMathlibExtTest
