/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.RingTheory.Binomial
public import MathlibExt.Combinatorics.Enumerative.BinomialHarmonicStirling
public import MathlibExt.Combinatorics.Enumerative.OddHarmonicBinomialConvolution
public import MathlibExt.Combinatorics.Enumerative.CentralBinomHarmonicRecurrence
public import MathlibExt.Combinatorics.Enumerative.CentralBinomHarmonicSums
public import MathlibExt.Combinatorics.Enumerative.RStirlingSecond
public import MathlibExt.Combinatorics.Enumerative.StirlingSecondExpDeriv
public import MathlibExt.NumberTheory.Harmonic.OddHarmonic
public import MathlibExt.Combinatorics.Enumerative.CentralBinomEvenHarmonicRecurrence
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sums of central binomial coefficients with harmonic and odd harmonic numbers

Complete proofs of the remaining two `theorem_wanted` statements from
`WantedExt/Combinatorics/Enumerative/CentralBinomHarmonicSumsWanted.lean`, from Kunle Adegoke and
Robert Frontczak, *Three Classes of Combinatorial Sums Involving Central Binomial Coefficients and
Harmonic Numbers*, INTEGERS 26 (2026), Article A109 (arXiv 2505.09636):

* `centralBinomPowSum_oddHarmonic_recursion` (Theorem 1), proved by telescoping the normalized
  central binomial weight multiplied by `(2k + 1) O_k + 1` and expanding `(k - 1)^r`.
* `sum_centralBinom_one_sub_oddHarmonic_eq_rStirling` (Proposition 3), proved by specializing
  `sum_choose_harmonic_diff_rStirling` (Theorem 4) at `t = 1 / 2`.
-/

namespace MetaMathlibExt

@[expose] public section

open Finset

namespace CentralBinomHarmonicSumsCompleteHelpers

/-! ### Part 1: Helpers for `centralBinomPowSum_oddHarmonic_recursion` -/

private def weight (k : ℕ) : ℚ := (k.centralBinom : ℚ) / 4 ^ k

private def oddBoundary (k : ℕ) : ℚ := weight k * ((2 * (k : ℚ) + 1) * oddHarmonic k + 1)

private theorem weight_succ_mul (k : ℕ) :
    (2 * (k : ℚ) + 1) * weight k = 2 * ((k + 1 : ℕ) : ℚ) * weight (k + 1) := by
  have h : ((k : ℚ) + 1) * (k + 1).centralBinom = 2 * (2 * (k : ℚ) + 1) * k.centralBinom := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ k
  simp only [weight, pow_succ, Nat.cast_add, Nat.cast_one]
  field_simp
  linear_combination -2 * h

private theorem oddBoundary_eq_succ (k : ℕ) :
    oddBoundary k = 2 * ((k + 1 : ℕ) : ℚ) * weight (k + 1) * oddHarmonic (k + 1) := by
  have hodd : 2 * (k : ℚ) + 1 ≠ 0 := by positivity
  unfold oddBoundary
  rw [oddHarmonic_succ]
  have hw := weight_succ_mul k
  have h1 : (2 * (k : ℚ) + 1) * weight k * oddHarmonic k + weight k =
      (2 * (k : ℚ) + 1) * weight k * (oddHarmonic k + 1 / (2 * (k : ℚ) + 1)) := by
    field_simp
  calc weight k * ((2 * (k : ℚ) + 1) * oddHarmonic k + 1)
      = (2 * (k : ℚ) + 1) * weight k * oddHarmonic k + weight k := by ring
    _ = (2 * (k : ℚ) + 1) * weight k * (oddHarmonic k + 1 / (2 * (k : ℚ) + 1)) := h1
    _ = 2 * ((k + 1 : ℕ) : ℚ) * weight (k + 1) * (oddHarmonic k + 1 / (2 * (k : ℚ) + 1)) := by
        rw [hw]

private theorem oddBoundary_succ_sub (k : ℕ) :
    oddBoundary (k + 1) - oddBoundary k = weight (k + 1) * (oddHarmonic (k + 1) + 1) := by
  rw [oddBoundary_eq_succ k]
  unfold oddBoundary
  push_cast
  ring

private theorem oddHarmonicSum_zero (n : ℕ) :
    centralBinomPowSum oddHarmonic 0 n = weight n * ((2 * n + 1) * oddHarmonic n - 2 * n) := by
  induction n with
  | zero => simp [centralBinomPowSum_zero, weight]
  | succ n ih =>
    rw [centralBinomPowSum_succ, ih]
    simp only [pow_zero, mul_one]
    change weight n * ((2 * (n : ℚ) + 1) * oddHarmonic n - 2 * n) +
        weight (n + 1) * oddHarmonic (n + 1) =
      weight (n + 1) * ((2 * ((n + 1 : ℕ) : ℚ) + 1) * oddHarmonic (n + 1) - 2 * ((n + 1 : ℕ) : ℚ))
    have h1 := oddBoundary_eq_succ n
    unfold oddBoundary at h1
    have hw := weight_succ_mul n
    push_cast at h1 hw ⊢
    linear_combination h1 - hw

private theorem weighted_oddBoundary_succ_sub (r k : ℕ) :
    let x : ℚ := (k + 1 : ℕ)
    ((x ^ r + 2 * x * (x ^ r - (x - 1) ^ r)) * oddHarmonic (k + 1) + x ^ r) * weight (k + 1) =
      x ^ r * oddBoundary (k + 1) - (k : ℚ) ^ r * oddBoundary k := by
  dsimp only
  have hx : ((k + 1 : ℕ) : ℚ) - 1 = (k : ℚ) := by push_cast; ring
  rw [hx]
  have h1 := oddBoundary_succ_sub k
  have h2 := oddBoundary_eq_succ k
  linear_combination -((k + 1 : ℕ) : ℚ) ^ r * h1 -
    (((k + 1 : ℕ) : ℚ) ^ r - (k : ℚ) ^ r) * h2

private theorem weighted_odd_telescope (n r : ℕ) (hr : 1 ≤ r) :
    (∑ k ∈ range (n + 1),
      (((k : ℚ) ^ r + 2 * k * ((k : ℚ) ^ r - ((k : ℚ) - 1) ^ r)) * oddHarmonic k +
        (k : ℚ) ^ r) * weight k) =
      (n : ℚ) ^ r * oddBoundary n := by
  induction n with
  | zero =>
    have hr₀ : r ≠ 0 := by omega
    simp [weight, zero_pow hr₀]
  | succ n ih =>
    rw [sum_range_succ, ih, weighted_oddBoundary_succ_sub]
    ring

private theorem oddHarmonicKernel (x : ℚ) (r : ℕ) (hr : 1 ≤ r) :
    x ^ r + 2 * x * (x ^ r - (x - 1) ^ r) = (2 * (r : ℚ) + 1) * x ^ r -
      2 * ∑ j ∈ Icc 1 (r - 1), (r.choose (j + 1) : ℚ) * (-1) ^ (j + 1) * x ^ (r - j) := by
  cases r with
  | zero => omega
  | succ r =>
    let f : ℕ → ℚ := fun j => ((r + 1).choose j : ℚ) * (-1) ^ j * x ^ (r + 1 - j)
    have hex : (x - 1) ^ (r + 1) = ∑ j ∈ range (r + 1 + 1), f j := by
      rw [show x - 1 = -1 + x by ring, add_pow]
      exact sum_congr rfl fun j _ => by dsimp [f]; ring
    rw [hex, sum_range_succ' f, sum_range_succ' (fun j => f (j + 1))]
    have hIcc : Icc 1 r = Ico 1 (r + 1) := by
      ext j
      simp only [mem_Icc, mem_Ico]
      omega
    have htail : x * (∑ j ∈ range r, f (j + 1 + 1)) =
        ∑ j ∈ Icc 1 r, ((r + 1).choose (j + 1) : ℚ) * (-1) ^ (j + 1) * x ^ (r + 1 - j) := by
      rw [hIcc, sum_Ico_eq_sum_range, mul_sum, Nat.add_sub_cancel]
      refine sum_congr rfl fun j hj => ?_
      have hj' := mem_range.mp hj
      dsimp [f]
      rw [show j + 1 + 1 = 1 + j + 1 by omega,
        show r + 1 - (1 + j) = (r + 1 - (1 + j + 1)) + 1 by omega,
        pow_succ x (r + 1 - (1 + j + 1))]
      ring
    simp only [show r.succ - 1 = r from Nat.succ_sub_one r, Nat.cast_succ]
    rw [← htail]
    simp only [f, zero_add, Nat.choose_zero_right, Nat.choose_one_right, Nat.sub_zero,
      Nat.add_sub_cancel, pow_zero, pow_one, Nat.cast_one, Nat.cast_add, one_mul, mul_one]
    ring

private theorem sum_weighted_pow (a : ℕ → ℚ) (n : ℕ) (s : Finset ℕ) (b : ℕ → ℚ) (e : ℕ → ℕ) :
    (∑ k ∈ range (n + 1), weight k * ((∑ j ∈ s, b j * (k : ℚ) ^ e j) * a k)) =
      ∑ j ∈ s, b j * centralBinomPowSum a (e j) n := by
  simp only [sum_mul, mul_sum]
  rw [sum_comm]
  simp only [centralBinomPowSum, weight, mul_sum]
  exact sum_congr rfl fun j _ => sum_congr rfl fun k _ => by ring

/-! ### Part 2: Helpers for `sum_centralBinom_one_sub_oddHarmonic_eq_rStirling` -/

open Complex

private theorem half_ne_int (m : ℤ) : (1 / 2 : ℂ) ≠ m := by
  intro h
  have hr := congrArg re h
  norm_num at hr
  have hz : (2 : ℤ) * m = 1 := by
    exact_mod_cast (show (2 : ℝ) * (m : ℝ) = 1 by linarith)
  omega

private theorem digamma_half_add_one (m : ℤ) :
    digamma (1 / 2 + (m : ℂ) + 1) = digamma (1 / 2 + (m : ℂ)) + (1 / 2 + (m : ℂ))⁻¹ := by
  apply digamma_apply_add_one
  intro j hj
  exact half_ne_int (-(j : ℤ) - m) (by push_cast; linear_combination hj)

private theorem digamma_half_sub (n : ℕ) :
    digamma (1 / 2) - digamma (1 / 2 - (n : ℂ)) = -2 * (oddHarmonic n : ℂ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := digamma_half_add_one (-((n : ℤ) + 1))
    push_cast at h
    simp only [← sub_eq_add_neg] at h
    rw [show (1 / 2 - ((n : ℂ) + 1) + 1) = 1 / 2 - n by ring] at h
    rw [Nat.cast_succ, oddHarmonic_succ]
    push_cast
    have hrecip : (1 / 2 - ((n : ℂ) + 1))⁻¹ = -2 * (1 / (2 * (n : ℂ) + 1)) := by
      rw [show (1 : ℂ) / 2 - (n + 1) = -(2 * n + 1) / 2 by ring, inv_div, div_neg]
      ring
    rw [hrecip] at h
    linear_combination ih + h

private theorem digamma_half_add (n : ℕ) :
    digamma (1 / 2 + (n : ℂ)) - digamma (1 / 2) = 2 * (oddHarmonic n : ℂ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := digamma_half_add_one (n : ℤ)
    simp only [Int.cast_natCast] at h
    rw [Nat.cast_succ, ← add_assoc, oddHarmonic_succ]
    push_cast
    have hrecip : (1 / 2 + (n : ℂ))⁻¹ = 2 * (1 / (2 * (n : ℂ) + 1)) := by
      rw [show (1 : ℂ) / 2 + n = (2 * n + 1) / 2 by ring, inv_div]
      ring
    rw [hrecip] at h
    linear_combination ih + h

private theorem choose_sub_half_diagonal_scaled (n : ℕ) :
    (4 : ℂ) ^ n * Ring.choose ((n : ℂ) - 1 / 2) n = (n.centralBinom : ℂ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hchoose := Ring.choose_smul_choose ((n : ℂ) + 1 / 2) (show 1 ≤ n + 1 by omega)
    simp only [Nat.choose_one_right, nsmul_eq_mul, Nat.cast_succ, Ring.choose_one_right,
      Nat.add_sub_cancel, Nat.cast_zero, zero_add] at hchoose
    rw [show (n : ℂ) + 1 / 2 - 1 = (n : ℂ) - 1 / 2 by ring] at hchoose
    have hcentral : ((n : ℂ) + 1) * ((n + 1).centralBinom : ℂ) =
        2 * (2 * (n : ℚ) + 1 : ℂ) * (n.centralBinom : ℂ) := by
      exact_mod_cast Nat.succ_mul_centralBinom_succ n
    apply mul_left_cancel₀ (a := (n : ℂ) + 1) (by exact_mod_cast Nat.succ_ne_zero n)
    push_cast at hcentral ⊢
    rw [pow_succ, show (n : ℂ) + 1 - 1 / 2 = (n : ℂ) + 1 / 2 by ring]
    linear_combination 4 ^ n * 4 * hchoose + (4 * ((n : ℂ) + 1 / 2)) * ih - hcentral

private theorem choose_sub_half_scaled (n k : ℕ) (hk : k ≤ n) :
    Ring.choose ((n : ℂ) - 1 / 2) (n - k) =
      (n.centralBinom : ℂ) / 4 ^ n * (n.choose k : ℂ) * 4 ^ k / (k.centralBinom : ℂ) := by
  have h := Ring.choose_smul_choose ((n : ℂ) - 1 / 2) (Nat.sub_le n k)
  rw [nsmul_eq_mul, Nat.choose_symm hk, Nat.sub_sub_self hk,
    Nat.cast_sub hk, show (n : ℂ) - 1 / 2 - ((n : ℂ) - k) = k - 1 / 2 by ring] at h
  have h4n : (4 : ℂ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  have hck : (k.centralBinom : ℂ) ≠ 0 := by exact_mod_cast Nat.centralBinom_ne_zero k
  have hscaled : (4 : ℂ) ^ n * Ring.choose ((n : ℂ) - 1 / 2) (n - k) * (k.centralBinom : ℂ) =
      (n.centralBinom : ℂ) * (n.choose k : ℂ) * 4 ^ k := by
    rw [← choose_sub_half_diagonal_scaled n, ← choose_sub_half_diagonal_scaled k]
    linear_combination -((4 : ℂ) ^ n * 4 ^ k) * h
  rw [eq_div_iff hck, div_mul_eq_mul_div, div_mul_eq_mul_div, eq_div_iff h4n]
  linear_combination hscaled

private theorem choose_half_scaled (k : ℕ) (hk : 1 ≤ k) :
    (4 : ℂ) ^ k * (2 * (k : ℂ) - 1) * Ring.choose (1 / 2 : ℂ) k =
      (-1 : ℂ) ^ (k - 1) * (k.centralBinom : ℂ) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  clear hk
  rw [Nat.add_sub_cancel]
  induction m with
  | zero => norm_num [Nat.centralBinom]
  | succ m ih =>
    have hchoose := Ring.choose_smul_choose (1 / 2 : ℂ) (Nat.le_succ (m + 1))
    simp only [Nat.choose_succ_self_right, nsmul_eq_mul, show m + 1 + 1 - (m + 1) = 1 by omega,
      Ring.choose_one_right, Nat.succ_eq_add_one] at hchoose
    have hcentral : ((m + 1 : ℕ) + 1 : ℂ) * ((m + 1 + 1).centralBinom : ℂ) =
        2 * (2 * ((m + 1 : ℕ) : ℂ) + 1) * ((m + 1).centralBinom : ℂ) := by
      exact_mod_cast Nat.succ_mul_centralBinom_succ (m + 1)
    apply mul_left_cancel₀ (a := ((m + 1 : ℕ) + 1 : ℂ)) (by exact_mod_cast Nat.succ_ne_zero (m + 1))
    push_cast at hchoose hcentral ih ⊢
    rw [pow_succ (4 : ℂ) (m + 1), pow_succ (-1 : ℂ) m]
    linear_combination 4 ^ (m + 1) * 4 * (2 * ((m : ℂ) + 1 + 1) - 1) * hchoose -
      2 * (2 * ((m : ℂ) + 1) + 1) * ih + (-1 : ℂ) ^ m * hcentral

end CentralBinomHarmonicSumsCompleteHelpers

open CentralBinomHarmonicSumsCompleteHelpers in
/-- **Recurrence for central binomial sums with odd harmonic numbers.** For a natural number $n$,
let $O_m = \sum_{i=1}^{m} 1/(2i-1)$ be the odd harmonic numbers, $c_n = \binom{2n}{n}/4^n$, and
for natural $r$ let $S_r(n) = \sum_{k=0}^{n} \binom{2k}{k} 4^{-k} k^r$ and
$S_r^O(n) = \sum_{k=0}^{n} \binom{2k}{k} 4^{-k} k^r O_k$, with $0^0 = 1$. Then
$$S_0^O(n) = c_n \big((2n+1) O_n - 2n\big),$$
and for every $r \ge 1$
$$(2r+1) S_r^O(n) = n^r c_n \big((2n+1) O_n + 1\big) - S_r(n) +
2 \sum_{j=1}^{r-1} \binom{r}{j+1} (-1)^{j+1} S_{r-j}^O(n).$$

Source: Kunle Adegoke and Robert Frontczak, *Three Classes of Combinatorial Sums Involving
Central Binomial Coefficients and Harmonic Numbers*, INTEGERS 26 (2026), Article A109,
Theorem 1 (`integers-2026-A109-thm-1`). -/
public theorem centralBinomPowSum_oddHarmonic_recursion (n : ℕ) :
    centralBinomPowSum oddHarmonic 0 n =
        (n.centralBinom : ℚ) / 4 ^ n * ((2 * n + 1) * oddHarmonic n - 2 * n) ∧
      ∀ r : ℕ, 1 ≤ r →
        (2 * r + 1) * centralBinomPowSum oddHarmonic r n =
          (n : ℚ) ^ r * ((n.centralBinom : ℚ) / 4 ^ n) * ((2 * n + 1) * oddHarmonic n + 1) -
            centralBinomPowSum 1 r n +
            2 * ∑ j ∈ Icc 1 (r - 1),
              ((r.choose (j + 1) : ℕ) : ℚ) * (-1) ^ (j + 1) *
                centralBinomPowSum oddHarmonic (r - j) n := by
  refine ⟨oddHarmonicSum_zero n, ?_⟩
  intro r hr
  let b : ℕ → ℚ := fun j => (r.choose (j + 1) : ℚ) * (-1) ^ (j + 1)
  have he (k : ℕ) :
      (((k : ℚ) ^ r + 2 * k * ((k : ℚ) ^ r - ((k : ℚ) - 1) ^ r)) * oddHarmonic k +
        (k : ℚ) ^ r) * weight k =
      (2 * (r : ℚ) + 1) * (weight k * (k : ℚ) ^ r * oddHarmonic k) -
        2 * (weight k * ((∑ j ∈ Icc 1 (r - 1), b j * (k : ℚ) ^ (r - j)) * oddHarmonic k)) +
        weight k * (k : ℚ) ^ r * (1 : ℕ → ℚ) k := by
    rw [oddHarmonicKernel _ r hr]
    dsimp only [b, Pi.one_apply]
    ring
  have ht := weighted_odd_telescope n r hr
  simp_rw [he, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_weighted_pow] at ht
  change (2 * (r : ℚ) + 1) * centralBinomPowSum oddHarmonic r n -
      2 * (∑ j ∈ Icc 1 (r - 1), b j * centralBinomPowSum oddHarmonic (r - j) n) +
      centralBinomPowSum 1 r n = (n : ℚ) ^ r * oddBoundary n at ht
  dsimp only [oddBoundary, weight, b] at ht
  linear_combination ht

open CentralBinomHarmonicSumsCompleteHelpers in
/-- **Central binomial sums weighted by $1 - O_{k-1}$, in r-Stirling form.** Let
$O_m = \sum_{j=1}^{m} \frac{1}{2j-1}$ be the odd harmonic numbers (so $O_0 = 0$) and let
${a \brace b}_c$ denote the r-Stirling numbers of the second kind. For all natural numbers $n$ and
$r$,
$$\sum_{k=1}^{n} \frac{k^r \binom{2k}{k}}{4^k (2k-1)} (1 - O_{k-1}) =
\frac{\binom{2n}{n}}{4^n} \sum_{k=0}^{\min(r,n)} (-1)^k k! {r+n-k \brace n}_{n-k}
\binom{n}{k} \frac{4^k}{\binom{2k}{k}} (O_n - O_k),$$
and in particular
$$\sum_{k=1}^{n} \frac{\binom{2k}{k}}{4^k (2k-1)} (1 - O_{k-1}) = \frac{\binom{2n}{n}}{4^n} O_n.$$

Source: Kunle Adegoke and Robert Frontczak, *Three Classes of Combinatorial Sums Involving
Central Binomial Coefficients and Harmonic Numbers*, INTEGERS 26 (2026), Article A109,
Proposition 3 (`integers-2026-A109-prop-3`). -/
public theorem sum_centralBinom_one_sub_oddHarmonic_eq_rStirling (n r : ℕ) :
    ∑ k ∈ Icc 1 n, 1 / (4 ^ k * (2 * (k : ℚ) - 1)) * (k : ℚ) ^ r * (k.centralBinom : ℚ) *
          (1 - oddHarmonic (k - 1)) =
        (n.centralBinom : ℚ) / 4 ^ n * ∑ k ∈ range (min r n + 1),
          (-1) ^ k * k.factorial * (rStirlingSecond (r + (n - k)) n (n - k) : ℚ) *
            (n.choose k : ℚ) * 4 ^ k /
            (k.centralBinom : ℚ) * (oddHarmonic n - oddHarmonic k) ∧
      ∑ k ∈ Icc 1 n, 1 / (4 ^ k * (2 * (k : ℚ) - 1)) * (k.centralBinom : ℚ) *
          (1 - oddHarmonic (k - 1)) =
        (n.centralBinom : ℚ) / 4 ^ n * oddHarmonic n := by
  have hmain : ∀ m : ℕ,
      ∑ k ∈ Icc 1 n, 1 / (4 ^ k * (2 * (k : ℚ) - 1)) * (k : ℚ) ^ m * (k.centralBinom : ℚ) *
          (1 - oddHarmonic (k - 1)) =
        (n.centralBinom : ℚ) / 4 ^ n * ∑ k ∈ range (min m n + 1),
          (-1) ^ k * k.factorial * (rStirlingSecond (m + (n - k)) n (n - k) : ℚ) *
            (n.choose k : ℚ) * 4 ^ k /
            (k.centralBinom : ℚ) * (oddHarmonic n - oddHarmonic k) := by
    intro m
    have hspec := sum_choose_harmonic_diff_rStirling n m (1 / 2 : ℂ) half_ne_int
    have hdig0 : Complex.digamma ((1 / 2 : ℂ) + 1) = Complex.digamma (1 / 2 : ℂ) + 2 := by
      have h := digamma_half_add_one 0
      simp only [Int.cast_zero, add_zero] at h
      rw [h]
      norm_num
    have hLHS : ∑ k ∈ range (n + 1),
          (-1 : ℂ) ^ k * (k : ℂ) ^ m * Ring.choose (1 / 2 : ℂ) k *
            (Complex.digamma ((1 / 2 : ℂ) + 1) - Complex.digamma ((1 / 2 : ℂ) - k + 1)) =
        (-2 : ℂ) * ∑ k ∈ Icc 1 n,
          1 / (4 ^ k * (2 * (k : ℂ) - 1)) * (k : ℂ) ^ m * (k.centralBinom : ℂ) *
            (1 - (oddHarmonic (k - 1) : ℂ)) := by
      rw [sum_range_succ']
      simp only [Nat.cast_zero, sub_zero, sub_self, mul_zero, add_zero]
      have hIcc : Icc 1 n = (range n).map ⟨Nat.succ, Nat.succ_injective⟩ := by
        ext k
        simp only [mem_Icc, mem_map, mem_range, Function.Embedding.coeFn_mk]
        constructor
        · rintro ⟨hk1, hkn⟩; exact ⟨k - 1, by omega, by omega⟩
        · rintro ⟨j, hj, rfl⟩; omega
      rw [hIcc, sum_map, mul_sum]
      refine sum_congr rfl fun j _ => ?_
      simp only [Function.Embedding.coeFn_mk, Nat.succ_eq_add_one, Nat.add_sub_cancel]
      have hch := choose_half_scaled (j + 1) (by omega)
      rw [Nat.add_sub_cancel] at hch
      have hden : (4 : ℂ) ^ (j + 1) * (2 * ((j + 1 : ℕ) : ℂ) - 1) ≠ 0 := by
        refine mul_ne_zero (pow_ne_zero _ (by norm_num)) ?_
        rw [show 2 * ((j + 1 : ℕ) : ℂ) - 1 = (2 * (j : ℕ) + 1 : ℕ) by push_cast; ring]
        exact_mod_cast Nat.succ_ne_zero (2 * j)
      have hch' : (-1 : ℂ) ^ (j + 1) * Ring.choose (1 / 2 : ℂ) (j + 1) =
          -(1 / ((4 : ℂ) ^ (j + 1) * (2 * ((j + 1 : ℕ) : ℂ) - 1)) *
            ((j + 1).centralBinom : ℂ)) := by
        apply mul_left_cancel₀ hden
        have hsq : (-1 : ℂ) ^ j * (-1 : ℂ) ^ j = 1 := by
          rw [← pow_add, ← two_mul, pow_mul]; norm_num
        rw [show (4 : ℂ) ^ (j + 1) * (2 * ((j + 1 : ℕ) : ℂ) - 1) *
            -(1 / ((4 : ℂ) ^ (j + 1) * (2 * ((j + 1 : ℕ) : ℂ) - 1)) *
              ((j + 1).centralBinom : ℂ)) = -((j + 1).centralBinom : ℂ) by
          rw [mul_neg, ← mul_assoc, mul_one_div_cancel hden, one_mul]]
        rw [pow_succ (-1 : ℂ) j]
        linear_combination -((-1 : ℂ) ^ j) * hch - ((j + 1).centralBinom : ℂ) * hsq
      have hdig : Complex.digamma ((1 / 2 : ℂ) + 1) -
            Complex.digamma ((1 / 2 : ℂ) - ((j + 1 : ℕ) : ℂ) + 1) =
          2 * (1 - (oddHarmonic j : ℂ)) := by
        have hs := digamma_half_sub j
        rw [show (1 / 2 : ℂ) - ((j + 1 : ℕ) : ℂ) + 1 = 1 / 2 - (j : ℂ) by push_cast; ring]
        linear_combination hdig0 + hs
      rw [hdig]
      linear_combination (2 * ((j + 1 : ℕ) : ℂ) ^ m * (1 - (oddHarmonic j : ℂ))) * hch'
    have hRHS : ∑ k ∈ range (min m n + 1),
          (-1 : ℂ) ^ k * k.factorial * (rStirlingSecond (m + (n - k)) n (n - k) : ℂ) *
            Ring.choose ((n : ℂ) - 1 / 2) (n - k) *
              (Complex.digamma (k - (1 / 2 : ℂ) + 1) -
                Complex.digamma (n - (1 / 2 : ℂ) + 1)) =
        (-2 : ℂ) * ((n.centralBinom : ℂ) / 4 ^ n * ∑ k ∈ range (min m n + 1),
          (-1 : ℂ) ^ k * k.factorial * (rStirlingSecond (m + (n - k)) n (n - k) : ℂ) *
            (n.choose k : ℂ) * 4 ^ k / (k.centralBinom : ℂ) *
              ((oddHarmonic n : ℂ) - (oddHarmonic k : ℂ))) := by
      rw [mul_sum, mul_sum]
      refine sum_congr rfl fun k hk => ?_
      have hkn : k ≤ n := (Nat.le_of_lt_succ (mem_range.mp hk)).trans (min_le_right m n)
      rw [choose_sub_half_scaled n k hkn]
      have hdig : Complex.digamma ((k : ℂ) - 1 / 2 + 1) -
            Complex.digamma ((n : ℂ) - 1 / 2 + 1) =
          -2 * ((oddHarmonic n : ℂ) - (oddHarmonic k : ℂ)) := by
        have hk' := digamma_half_add k
        have hn' := digamma_half_add n
        rw [show (k : ℂ) - 1 / 2 + 1 = 1 / 2 + k by ring,
          show (n : ℂ) - 1 / 2 + 1 = 1 / 2 + n by ring]
        linear_combination hk' - hn'
      rw [hdig]
      ring
    rw [hLHS, hRHS] at hspec
    have hcancel := mul_left_cancel₀ (show (-2 : ℂ) ≠ 0 by norm_num) hspec
    apply Rat.cast_injective (α := ℂ)
    push_cast
    exact hcancel
  refine ⟨hmain r, ?_⟩
  have h0 := hmain 0
  simp only [pow_zero, mul_one, zero_add, Nat.zero_min, range_one, sum_singleton,
    Nat.sub_zero, Nat.factorial_zero, Nat.cast_one, Nat.choose_zero_right,
    Nat.centralBinom_zero, div_one, oddHarmonic_zero, sub_zero, one_mul] at h0
  have hrs : rStirlingSecond n n n = 1 := by
    simpa using rStirlingSecond_add_self 0 n
  simpa [hrs] using h0

end

end MetaMathlibExt
