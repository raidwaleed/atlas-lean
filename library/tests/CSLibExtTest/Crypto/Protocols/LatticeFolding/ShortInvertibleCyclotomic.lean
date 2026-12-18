/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Crypto.Protocols.LatticeFolding.ShortInvertibleCyclotomic

/-!
# Tests for `CSLibExt.Crypto.Protocols.LatticeFolding.ShortInvertibleCyclotomic`

Positive and negative boundary tests for `partialSplitting_and_isUnit_of_short`.
-/

namespace Cslib.Crypto.Protocols.LatticeFolding.Test

open Polynomial UniqueFactorizationMonoid

/-- Positive test: for `j = 2, k = 1, q = 5` (`5 ≡ 5 [MOD 8]`), `X ^ 4 + 1` factors into
2 irreducible polynomials of degree 2 over `ZMod 5`, and short nonzero elements are units. -/
example : ∀ [Fact (Nat.Prime 5)],
    ((normalizedFactors (X ^ 4 + 1 : (ZMod 5)[X])).card = 2 ∧
      ∀ g ∈ normalizedFactors (X ^ 4 + 1 : (ZMod 5)[X]), g.natDegree = 2) ∧
    (∀ y : AjtaiRing 5 2, y ≠ 0 →
      AdjoinRoot.coeffSupNorm (ajtaiMonic 2) (ajtaiLift y) <
        (5 : ℝ) ^ ((1 : ℝ) / 2 ^ 1) / √(2 ^ 1) → IsUnit y) ∧
    ∀ C : Finset (AjtaiRing 5 2),
      (∀ a ∈ C, ∀ b ∈ C, AdjoinRoot.coeffSupNorm (ajtaiMonic 2) (ajtaiLift (a - b)) <
        (5 : ℝ) ^ ((1 : ℝ) / 2 ^ 1) / √(2 ^ 1)) →
      IsStrongSamplingSet C := by
  intro _
  simpa using partialSplitting_and_isUnit_of_short (j := 2) (k := 1) (q := 5)
    (by norm_num) (by norm_num) (by decide)

/-- Positive test: the concrete bound `(5 : ℝ) ^ ((1 : ℝ) / 2 ^ 1) / √(2 ^ 1)` at `j = 2, k = 1,
q = 5` is strictly greater than `1`, so short elements with unit coefficients satisfy the
invertibility threshold. -/
example : (1 : ℝ) < (5 : ℝ) ^ ((1 : ℝ) / 2 ^ 1) / √(2 ^ 1) := by
  rw [show ((1 : ℝ) / 2 ^ 1) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
  rw [show (2 : ℝ) ^ 1 = 2 by norm_num, one_lt_div (Real.sqrt_pos.mpr (by norm_num))]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

/-- Negative boundary test: when `hq : q ≡ 2 * 2 ^ k + 1 [MOD 4 * 2 ^ k]` fails (here `j = 1`,
`k = 1`, `q = 3`, so `3 ≡ 3 [MOD 8]`), `X ^ 2 + 1` is irreducible over `ZMod 3` and has only
1 normalized factor instead of `2 ^ 1 = 2`. -/
example : ∀ [Fact (Nat.Prime 3)],
    ¬ (3 ≡ 2 * 2 ^ 1 + 1 [MOD 4 * 2 ^ 1]) ∧
    (normalizedFactors (X ^ 2 + 1 : (ZMod 3)[X])).card ≠ 2 ^ 1 := by
  intro _
  refine ⟨by decide, ?_⟩
  have hmonic : (X ^ 2 + 1 : (ZMod 3)[X]).Monic := by
    simpa only [map_one] using monic_X_pow_add_C (1 : ZMod 3) (by norm_num)
  have hnd : (X ^ 2 + 1 : (ZMod 3)[X]).natDegree = 2 := by compute_degree!
  have hno_root : ∀ x : ZMod 3, (X ^ 2 + 1 : (ZMod 3)[X]).eval x ≠ 0 := by
    intro x
    simp only [eval_add, eval_pow, eval_X, eval_one]
    clear hmonic hnd
    fin_cases x <;> decide +revert
  have hirr : Irreducible (X ^ 2 + 1 : (ZMod 3)[X]) := by
    refine ⟨fun hu => ?_, fun a b hab => ?_⟩
    · have := Polynomial.natDegree_eq_zero_of_isUnit hu
      omega
    · have ha0 : a ≠ 0 := fun h => hmonic.ne_zero (by rw [hab, h, zero_mul])
      have hb0 : b ≠ 0 := fun h => hmonic.ne_zero (by rw [hab, h, mul_zero])
      have hdeg_sum : a.natDegree + b.natDegree = 2 := by
        rw [← Polynomial.natDegree_mul ha0 hb0, ← hab, hnd]
      by_cases had : a.natDegree = 0
      · left
        rw [Polynomial.eq_C_of_natDegree_eq_zero had]
        exact isUnit_C.mpr (Ne.isUnit (fun h => ha0 (by
          rw [Polynomial.eq_C_of_natDegree_eq_zero had, h, map_zero])))
      · by_cases hbd : b.natDegree = 0
        · right
          rw [Polynomial.eq_C_of_natDegree_eq_zero hbd]
          exact isUnit_C.mpr (Ne.isUnit (fun h => hb0 (by
            rw [Polynomial.eq_C_of_natDegree_eq_zero hbd, h, map_zero])))
        · exfalso
          have ha1 : a.natDegree = 1 := by omega
          have ha_eq : a = C (a.coeff 1) * X + C (a.coeff 0) := by
            ext n
            rcases n with _ | _ | n
            · simp
            · simp
            · have hlt : a.natDegree < n + 2 := by omega
              simp [Polynomial.coeff_eq_zero_of_natDegree_lt hlt]
          have hc1 : a.coeff 1 ≠ 0 := by
            intro h0
            rw [ha_eq, h0, map_zero, zero_mul, zero_add] at ha1
            have := Polynomial.natDegree_C (a.coeff 0)
            omega
          let r : ZMod 3 := -(a.coeff 0) / a.coeff 1
          have har : a.eval r = 0 := by
            rw [ha_eq]
            simp [r, mul_div_cancel₀ _ hc1]
          have hpr : (X ^ 2 + 1 : (ZMod 3)[X]).eval r = 0 := by
            rw [hab, eval_mul, har, zero_mul]
          exact hno_root r hpr
  rw [UniqueFactorizationMonoid.normalizedFactors_irreducible hirr]
  simp

end Cslib.Crypto.Protocols.LatticeFolding.Test
