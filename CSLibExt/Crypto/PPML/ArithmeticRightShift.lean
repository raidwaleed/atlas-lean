/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.PPML.ShareDivision

/-!
# Exact arithmetic right shift of two additive shares

Proves the power-of-two specialization of `rdiv_add_rdiv_add_correction` for two additive shares
$a_0 + a_1 = a$ in $\mathbb{Z} / 2^\ell \mathbb{Z}$ with $0 < s < \ell$: since $2^s \mid 2^\ell$,
the modulus remainder $n \bmod 2^s = 0$, the share-quotient correction $B$ vanishes, and the
comparison term $1 - C$ reduces to the single low-part carry indicator
$\mathbf{1}\{2^s \le (a_0 \bmod 2^s) + (a_1 \bmod 2^s)\}$.

## References

* D. Rathee, M. Rathee, N. Kumar, N. Chandran, D. Gupta, A. Rastogi, and R. Sharma,
  *CrypTFlow2: Practical 2-Party Secure Inference*, ACM CCS 2020, §4.1.1, Corollary 4.2 and
  Algorithm 5, arXiv:2010.06457v1.
-/

namespace Cslib.Crypto.PPML.ShareDivision

/-- **Exact arithmetic right shift of two additive shares.** For `0 < s < ℓ` and
`a₀ + a₁ = a` in `ZMod (2 ^ ℓ)`, arithmetic right shift is `rdiv x ((2 : ℤ) ^ s)`:
divide the signed two's-complement lift by `2 ^ s`, rounding toward negative infinity,
then reduce modulo `2 ^ ℓ`. The unsigned low part of share `aᵦ` is `aᵦ.val % 2 ^ s`.

The signed wrap-around correction `corr a a₀ a₁` is `-1` when `a` is negative and both
shares are nonnegative, `1` when `a` is nonnegative and both shares are negative, and
`0` otherwise; negativity means the unsigned lift is at least `2 ^ (ℓ - 1)`.
The sum of the shifted shares, `corr · 2 ^ (ℓ - s)`, and the low-part carry equals
the shift of `a` exactly, for every pair of shares, with no failure event or `±1` error.
This is the power-of-two specialization of `rdiv_add_rdiv_add_correction`.

Source: Rathee et al., *CrypTFlow2: Practical 2-Party Secure Inference*,
[arXiv:2010.06457v1](https://arxiv.org/abs/2010.06457v1), rendered p. 8,
§4.1.1, Corollary 4.2 and Algorithm 5; ACM CCS 2020, DOI 10.1145/3372297.3417274. -/
public theorem rdiv_pow_two_add_rdiv_pow_two_add_correction
    (ℓ s : ℕ) (hs : 0 < s) (hsℓ : s < ℓ) (a a₀ a₁ : ZMod (2 ^ ℓ))
    (ha : a₀ + a₁ = a) :
    rdiv a₀ ((2 : ℤ) ^ s) + rdiv a₁ ((2 : ℤ) ^ s) +
        ((corr a a₀ a₁ * (2 : ℤ) ^ (ℓ - s) +
          (if 2 ^ s ≤ a₀.val % 2 ^ s + a₁.val % 2 ^ s then 1 else 0) : ℤ) :
          ZMod (2 ^ ℓ)) =
      rdiv a ((2 : ℤ) ^ s) := by
  have _ := hs
  set d : ℤ := (2 : ℤ) ^ s
  have hd_pos : 0 < d := by positivity
  have hdn : d < ((2 ^ ℓ : ℕ) : ℤ) := by
    have hlt : 2 ^ s < 2 ^ ℓ := Nat.pow_lt_pow_right (by omega) hsℓ
    simp only [d]; exact_mod_cast hlt
  have hpow : ((2 ^ ℓ : ℕ) : ℤ) = (2 : ℤ) ^ (ℓ - s) * d := by
    have hnat : 2 ^ ℓ = 2 ^ (ℓ - s) * 2 ^ s := by
      rw [← Nat.pow_add, Nat.sub_add_cancel hsℓ.le]
    simp only [d]; exact_mod_cast hnat
  have hmod_zero : ((2 ^ ℓ : ℕ) : ℤ) % d = 0 := by
    rw [hpow, Int.mul_emod_left]
  have hdiv_eq : ((2 ^ ℓ : ℕ) : ℤ) / d = (2 : ℤ) ^ (ℓ - s) := by
    rw [hpow, Int.mul_ediv_cancel _ hd_pos.ne']
  have hrem_eq : remainderSum d a a₀ a₁ =
      ((a₀.val % 2 ^ s + a₁.val % 2 ^ s : ℕ) : ℤ) := by
    unfold remainderSum
    rw [hmod_zero, mul_zero, sub_zero]
    push_cast [d]
    rfl
  have hB : shareQuotients d a₀ a₁ = 0 := by
    unfold shareQuotients
    rw [hmod_zero, mul_zero, sub_zero, mul_zero, sub_zero]
    have h0 : ((a₀.val : ℤ) % d).fdiv d = 0 := by
      rw [Int.fdiv_eq_ediv_of_nonneg _ hd_pos.le]
      exact Int.ediv_eq_zero_of_lt (Int.emod_nonneg _ hd_pos.ne') (Int.emod_lt_of_pos _ hd_pos)
    have h1 : ((a₁.val : ℤ) % d).fdiv d = 0 := by
      rw [Int.fdiv_eq_ediv_of_nonneg _ hd_pos.le]
      exact Int.ediv_eq_zero_of_lt (Int.emod_nonneg _ hd_pos.ne') (Int.emod_lt_of_pos _ hd_pos)
    rw [h0, h1, add_zero]
  have hC : 1 - comparisonCount d a a₀ a₁ =
      if 2 ^ s ≤ a₀.val % 2 ^ s + a₁.val % 2 ^ s then 1 else 0 := by
    unfold comparisonCount
    rw [hrem_eq]
    have hnn : (0 : ℤ) ≤ ((a₀.val % 2 ^ s + a₁.val % 2 ^ s : ℕ) : ℤ) := Nat.cast_nonneg _
    have hnot_neg : ¬ (((a₀.val % 2 ^ s + a₁.val % 2 ^ s : ℕ) : ℤ) < 0) := not_lt.mpr hnn
    have hnot_negd : ¬ (((a₀.val % 2 ^ s + a₁.val % 2 ^ s : ℕ) : ℤ) < -d) := by omega
    have hlt_iff :
        (((a₀.val % 2 ^ s + a₁.val % 2 ^ s : ℕ) : ℤ) < d) ↔
          a₀.val % 2 ^ s + a₁.val % 2 ^ s < 2 ^ s := by
      have : d = ((2 ^ s : ℕ) : ℤ) := by simp [d]
      rw [this]
      exact_mod_cast Iff.rfl
    simp only [hnot_neg, hnot_negd, ↓reduceIte, add_zero]
    by_cases hlt : a₀.val % 2 ^ s + a₁.val % 2 ^ s < 2 ^ s
    · have h1 : ((a₀.val % 2 ^ s + a₁.val % 2 ^ s : ℕ) : ℤ) < d := hlt_iff.mpr hlt
      have h2 : ¬ 2 ^ s ≤ a₀.val % 2 ^ s + a₁.val % 2 ^ s := not_le.mpr hlt
      simp only [h1, h2, ↓reduceIte]
      omega
    · have h1 : ¬ ((a₀.val % 2 ^ s + a₁.val % 2 ^ s : ℕ) : ℤ) < d :=
        fun h => hlt (hlt_iff.mp h)
      have h2 : 2 ^ s ≤ a₀.val % 2 ^ s + a₁.val % 2 ^ s := not_lt.mp hlt
      simp only [h1, h2, ↓reduceIte]
      omega
  have hmain := rdiv_add_rdiv_add_correction hd_pos hdn ha
  rw [hdiv_eq, hB, sub_zero] at hmain
  have hcomb :
      corr a a₀ a₁ * (2 : ℤ) ^ (ℓ - s) + 1 - comparisonCount d a a₀ a₁ =
        corr a a₀ a₁ * (2 : ℤ) ^ (ℓ - s) +
          (if 2 ^ s ≤ a₀.val % 2 ^ s + a₁.val % 2 ^ s then 1 else 0) := by
    omega
  rw [hcomb] at hmain
  exact hmain

end Cslib.Crypto.PPML.ShareDivision
