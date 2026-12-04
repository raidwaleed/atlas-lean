/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Additive.VanDerWaerdenNonvanishingAlternating
import MathlibExt.Combinatorics.Additive.VanDerWaerdenSumMinusProduct
import MathlibExt.Combinatorics.Additive.VanDerWaerdenSumProductClassification

/-! # Tests for `MathlibExt.Combinatorics.Additive.VanDerWaerdenSumMinusProduct` -/

namespace MathlibExtTest.VanDerWaerdenSumMinusProduct

open MetaMathlibExt

-- Any sequence modulo 3^2 contains two consecutive equal-length blocks where F_{-1} vanishes.
example (a : ℕ → ZMod (3 ^ 2)) : ∃ l, 1 < l ∧ ∃ s,
    sumAddMulProdFamily (-1) l (fun i => a (s + i)) = 0 ∧
    sumAddMulProdFamily (-1) l (fun i => a (s + l + i)) = 0 := by
  have h := isVanishingFamily_sumAddMulProd_neg_one_prime_pow
    (p := 3) (k := 2) (by decide) (by decide)
  obtain ⟨l, hl, s, hs⟩ := h 2 (by decide) a
  exact ⟨l, hl, s, by simpa using hs 0 (by decide), by simpa using hs 1 (by decide)⟩

-- On the constant sequence of ones modulo 2^3, a vanishing block has length congruent to 1 mod 8.
example : ∃ l : ℕ, 1 < l ∧ (l : ZMod 8) = 1 := by
  have h := isVanishingFamily_sumAddMulProd_neg_one_prime_pow
    (p := 2) (k := 3) (by decide) (by decide)
  obtain ⟨l, hl, _, hs⟩ := h 1 (by decide) (fun _ => 1)
  refine ⟨l, hl, ?_⟩
  have h0 := hs 0 (by decide)
  simp only [sumAddMulProdFamily, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one,
    Finset.prod_const, one_pow] at h0
  rw [← sub_eq_add_neg, sub_eq_zero] at h0
  exact h0

-- Negative test: at composite non-prime-power modulus 6, F_{-1} is not vanishing.
example : ¬ IsVanishingFamily (sumAddMulProdFamily (-1 : ZMod 6)) := by
  intro h
  exact (not_isMVanishingFamily_sumAddMulProd_six (m := 2) (by decide)).1 (h 2 (by decide))

-- Negative test: for c = 2 modulo prime power 5^1, F_c is not vanishing.
example : ¬ IsVanishingFamily (sumAddMulProdFamily (2 : ZMod (5 ^ 1))) := by
  intro h
  exact not_isMVanishingFamily_sumAddMulProd_of_ne (n := 5 ^ 1) (by decide)
    (2 : ZMod (5 ^ 1)) (by decide) (by decide) (by decide) (m := 1) (by decide) (h 1 (by decide))

end MathlibExtTest.VanDerWaerdenSumMinusProduct
