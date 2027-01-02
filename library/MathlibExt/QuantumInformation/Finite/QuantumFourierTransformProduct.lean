/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.QuantumInformation.Finite.QuantumFourierTransform

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Product form of the quantum Fourier transform on a basis state

For `n ≥ 1` and `0 ≤ k < 2 ^ n`, the quantum Fourier transform of the basis state `k` is a product
state. Its entry at `y` is a product over the output bits of `y`, most significant first. A bit
`0` contributes `1 / √2`, and a bit `1` in place `j` contributes `1 / √2` times `exp (2 π i θ)`,
where `θ` is the binary fraction of the last `j` bits of `k`.

For the proof, the entry of the matrix is `2 ^ (-n / 2) exp (2 π i k y / 2 ^ n)`. The number `y` is
the sum of its binary digits weighted by powers of two, and integer multiples of `2 π i` in the
exponent contribute the factor `1`.

## Main result

* `WantedExt.QuantumInformation.QuantumFourierTransformProductWanted.qftMatrix_mulVec_basis_eq_prod`

## References

* R. de Wolf, *Quantum Computing: Lecture Notes*, arXiv:1907.09415v6 (not read; unverified)
-/

public section

namespace WantedExt.QuantumInformation.QuantumFourierTransformProductWanted

open MathlibExt.QuantumInformation.Finite.QuantumFourierTransform
open scoped BigOperators

-- A number below `2 ^ n` is the sum of its binary digits, weighted by powers of two.
private lemma sum_testBit (n m : ℕ) (hm : m < 2 ^ n) :
    ∑ i ∈ Finset.range n, (if m.testBit i then 2 ^ i else 0) = m := by
  induction n generalizing m with
  | zero =>
    have : m = 0 := by simpa using hm
    simp [this]
  | succ n ih =>
    rw [Finset.sum_range_succ']
    have h1 : m / 2 < 2 ^ n := by omega
    have h2 : ∑ i ∈ Finset.range n, (if m.testBit (i + 1) then 2 ^ (i + 1) else 0) =
        2 * (m / 2) := by
      rw [← ih (m / 2) h1, Finset.mul_sum]
      simp only [Nat.testBit_div_two]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs
      · ring
      · rfl
    rw [h2, Nat.testBit_zero, pow_zero]
    rcases Nat.mod_two_eq_zero_or_one m with h | h <;> simp [h] <;> omega

-- The binary fraction of the last `j + 1` digits of `k`.
private lemma suffix_eq (j k : ℕ) : (∑ r : Fin (j + 1),
    if k.testBit (j - r.val) then ((2 : ℝ) ^ (r.val + 1))⁻¹ else 0) =
      (k % 2 ^ (j + 1) : ℕ) / 2 ^ (j + 1) := by
  have h1 := sum_testBit (j + 1) (k % 2 ^ (j + 1)) (Nat.mod_lt _ (by positivity))
  rw [← Finset.sum_range_reflect] at h1
  rw [← h1, Nat.cast_sum, Finset.sum_div, Fin.sum_univ_eq_sum_range
    (fun r => if k.testBit (j - r) then ((2 : ℝ) ^ (r + 1))⁻¹ else 0)]
  refine Finset.sum_congr rfl fun r hr => ?_
  have hr : r < j + 1 := Finset.mem_range.1 hr
  have h2 : j + 1 - 1 - r = j - r := by omega
  rw [h2, Nat.testBit_mod_two_pow]
  have h3 : j - r < j + 1 := by omega
  simp only [h3, decide_true, Bool.true_and]
  split_ifs
  · have h4 : (2 : ℝ) ^ (j + 1) = 2 ^ (j - r) * 2 ^ (r + 1) := by
      rw [← pow_add]
      congr 1
      omega
    push_cast
    rw [h4]
    field_simp
  · simp

/-- **Product form of the quantum Fourier transform on a basis state.**
The hypothesis $n>0$ ensures that the register has at least one qubit. For $0\le k<2^n$,
write $k_1,\ldots,k_n$ for the bits of $k$, most significant first, and let
$\theta_\ell=\sum_{r=1}^{\ell} k_{n-\ell+r}2^{-r}$. Then
$A_{2^n}\lvert k\rangle=\bigotimes_{\ell=1}^{n}
\frac{1}{\sqrt{2}}\bigl(\lvert0\rangle+e^{2\pi i\theta_\ell}\lvert1\rangle\bigr)$.
The factors are ordered from the most significant output qubit to the least significant:
at an output string $y_1\cdots y_n$, factor $\ell$ contributes its coefficient at $y_\ell$.

Source: R. de Wolf, *Quantum Computing: Lecture Notes*, arXiv:1907.09415v6, §4.5. -/
theorem qftMatrix_mulVec_basis_eq_prod (n : ℕ) (_hn : 0 < n) (k : Fin (2 ^ n)) :
    Matrix.mulVec (qftMatrix (2 ^ n)) (Pi.single k (1 : ℂ)) =
      fun y : Fin (2 ^ n) =>
        ∏ j : Fin n,
          let suffix : ℝ :=
            ∑ r : Fin (j.val + 1),
              if k.val.testBit (j.val - r.val) then ((2 : ℝ) ^ (r.val + 1))⁻¹ else 0
          ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
            (if y.val.testBit (n - (j.val + 1)) then
               Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (suffix : ℂ))
             else 1) := by
  funext y
  rw [Matrix.mulVec_single_one, Matrix.col_apply, qftMatrix_apply]
  -- the phase of one output bit
  have hbit (j : Fin n) : Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
      ((k.val * 2 ^ (n - (j.val + 1)) : ℕ) : ℂ) / (2 : ℂ) ^ n) =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((∑ r : Fin (j.val + 1),
        if k.val.testBit (j.val - r.val) then ((2 : ℝ) ^ (r.val + 1))⁻¹ else 0 : ℝ) : ℂ)) := by
    rw [suffix_eq]
    have hn : n = (j.val + 1) + (n - (j.val + 1)) := by omega
    have h2 : (2 : ℂ) ^ n = 2 ^ (j.val + 1) * 2 ^ (n - (j.val + 1)) := by
      rw [← pow_add, ← hn]
    rw [h2]
    have h3 : (k.val : ℂ) = (k.val % 2 ^ (j.val + 1) : ℕ) +
        2 ^ (j.val + 1) * (k.val / 2 ^ (j.val + 1) : ℕ) := by
      exact_mod_cast (Nat.mod_add_div k.val (2 ^ (j.val + 1))).symm
    rw [Complex.exp_eq_exp_iff_exists_int]
    generalize k.val / 2 ^ (j.val + 1) = m at h3
    refine ⟨m, ?_⟩
    push_cast at h3 ⊢
    rw [h3]
    have h4 : (2 : ℂ) ^ (j.val + 1) ≠ 0 := pow_ne_zero _ two_ne_zero
    have h5 : (2 : ℂ) ^ (n - (j.val + 1)) ≠ 0 := pow_ne_zero _ two_ne_zero
    field_simp
  have hy : ((y.val : ℕ) : ℂ) = ∑ j : Fin n,
      if y.val.testBit (n - (j.val + 1)) then (2 : ℂ) ^ (n - (j.val + 1)) else 0 := by
    have h1 := sum_testBit n y.val y.isLt
    rw [← Fin.sum_univ_eq_sum_range
      (fun i => if y.val.testBit i then 2 ^ i else 0), ← Equiv.sum_comp Fin.revPerm] at h1
    have h2 := congrArg (Nat.cast (R := ℂ)) h1
    rw [Nat.cast_sum] at h2
    rw [← h2]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Fin.revPerm_apply, Fin.val_rev]
    split_ifs <;> simp
  have hexp : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (y.val : ℂ) * (k.val : ℂ) /
      ((2 ^ n : ℕ) : ℂ)) = ∏ j : Fin n, if y.val.testBit (n - (j.val + 1)) then
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
          ((k.val * 2 ^ (n - (j.val + 1)) : ℕ) : ℂ) / (2 : ℂ) ^ n) else 1 := by
    have h1 : 2 * (Real.pi : ℂ) * Complex.I * (y.val : ℂ) * (k.val : ℂ) / ((2 ^ n : ℕ) : ℂ) =
        ∑ j : Fin n, if y.val.testBit (n - (j.val + 1)) then
          2 * (Real.pi : ℂ) * Complex.I * ((k.val * 2 ^ (n - (j.val + 1)) : ℕ) : ℂ) /
            (2 : ℂ) ^ n else 0 := by
      rw [hy, Finset.mul_sum, Finset.sum_mul, Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs
      · push_cast
        ring
      · simp
    rw [h1, Complex.exp_sum]
    refine Finset.prod_congr rfl fun j _ => ?_
    split_ifs <;> simp
  have hsqrt : ((Real.sqrt ((2 ^ n : ℕ) : ℝ) : ℝ) : ℂ)⁻¹ =
      ∏ _j : Fin n, ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, inv_pow]
    congr 1
    rw [Nat.cast_pow, Nat.cast_ofNat, ← Complex.ofReal_pow]
    congr 1
    rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity), ← mul_pow,
      Real.mul_self_sqrt (by norm_num)]
  rw [hexp, hsqrt, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [hbit]

end WantedExt.QuantumInformation.QuantumFourierTransformProductWanted
