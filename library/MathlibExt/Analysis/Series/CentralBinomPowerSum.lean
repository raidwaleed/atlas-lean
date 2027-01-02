/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.Data.Nat.Choose.Central
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Tactic.LinearCombination

/-!
# Central binomial coefficients: self-convolution and power sums

Write $C_n = \binom{2n}{n}$. For every natural number $n$, we prove by induction that
$\sum_{k=0}^n C_k C_{n-k} = 4^n$.

For every natural number $m$ and real $x$ with $|x| < 1/4$, we evaluate
$\sum_{n=0}^\infty C_n n^m x^n$ as a finite sum involving Stirling numbers of the second kind.
We expand $n^m$ in falling factorials and use the binomial series for $(1-4x)^{-k-1/2}$
for each order $0 \le k \le m$.
-/

@[expose] public section

namespace MetaMathlibExt

open scoped BigOperators

private lemma conv_symm (N : ℕ) :
    ∑ k ∈ Finset.range (N + 1), k * (Nat.centralBinom k * Nat.centralBinom (N - k)) =
    ∑ k ∈ Finset.range (N + 1), (N - k) * (Nat.centralBinom k * Nat.centralBinom (N - k)) := by
  have h := (Finset.Nat.sum_antidiagonal_swap (n := N)
    (f := fun p => p.1 * (Nat.centralBinom p.1 * Nat.centralBinom p.2))).symm
  simp only [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Prod.swap_prod_mk] at h
  simpa only [mul_comm (Nat.centralBinom (N - _)) (Nat.centralBinom _)] using h

/-- For natural $N$, twice the self-convolution weighted by $N-k$ for $0 \le k \le N$
equals $N$ times the unweighted self-convolution. -/
private lemma two_mul_conv (N : ℕ) :
    2 * ∑ k ∈ Finset.range (N + 1), (N - k) * (Nat.centralBinom k * Nat.centralBinom (N - k)) =
    N * ∑ k ∈ Finset.range (N + 1), Nat.centralBinom k * Nat.centralBinom (N - k) := by
  rw [two_mul]
  nth_rw 1 [← conv_symm N]
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [← add_mul, Nat.add_sub_cancel' (Finset.mem_range_succ_iff.mp hk)]

/-- **Self-convolution of the central binomial coefficients.** For $n\ge0$,
$\sum_{k=0}^n\binom{2k}{k}\binom{2(n-k)}{n-k}=4^n$.

Source: Durrett, *Probability: Theory and Examples*, 5th ed., [§4.9, Lemma 4.9.4, p. 265](https://services.math.duke.edu/~rtd/PTE/PTE5_011119.pdf#page=273).
The source does not state this identity; summing that lemma over $k$, with
$u_{2m}=\binom{2m}{m}4^{-m}$, gives it. The identity and its inductive proof are derived here. -/
theorem centralBinom_self_convolution (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), Nat.centralBinom k * Nat.centralBinom (n - k) = 4 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    refine Nat.eq_of_mul_eq_mul_left (by positivity : 0 < n + 1) ?_
    have h : ∀ k ∈ Finset.range (n + 1),
        (n + 1 - k) * (Nat.centralBinom k * Nat.centralBinom (n + 1 - k)) =
          4 * ((n - k) * (Nat.centralBinom k * Nat.centralBinom (n - k))) +
            2 * (Nat.centralBinom k * Nat.centralBinom (n - k)) := fun k hk => by
      rw [Nat.sub_add_comm (Finset.mem_range_succ_iff.mp hk)]
      linear_combination Nat.centralBinom k * Nat.succ_mul_centralBinom_succ (n - k)
    rw [← two_mul_conv, Finset.sum_range_succ, Finset.sum_congr rfl h, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, ih]
    have hconv := two_mul_conv n
    rw [ih] at hconv
    simp only [Nat.sub_self, zero_mul, add_zero]
    linear_combination 4 * hconv

/-- For natural $n$, $C_n = 4^n \binom{n-1/2}{n}$ over the reals. -/
private lemma centralBinom_eq_four_pow_mul_choose (n : ℕ) :
    (Nat.centralBinom n : ℝ) = 4 ^ n * Ring.choose ((n : ℝ) - 1 / 2) n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hc := congrArg (Nat.cast : ℕ → ℝ) (Nat.succ_mul_centralBinom_succ n)
    have hb := Ring.choose_add_smul_choose ((n : ℝ) - 1 / 2) n 1
    rw [Nat.choose_one_right, nsmul_eq_mul, Nat.cast_one, Ring.choose_one_right] at hb
    refine mul_left_cancel₀ (Nat.cast_ne_zero.2 n.succ_ne_zero : ((n + 1 : ℕ) : ℝ) ≠ 0) ?_
    push_cast at hc hb ⊢
    rw [hc, ih, add_sub_right_comm, mul_left_comm ((n : ℝ) + 1), hb, pow_succ]
    ring

/-- For natural $k,n$, the product of $C_{n+k}$ and the order-$k$ falling factorial of
$n+k$ is $C_k k! 4^n \binom{k+n-1/2}{n}$ over the reals. -/
private lemma centralBinom_mul_descFactorial (k n : ℕ) :
    (Nat.centralBinom (n + k) : ℝ) * ((n + k).descFactorial k : ℕ) =
      Nat.centralBinom k * k.factorial * 4 ^ n * Ring.choose ((k + 1 / 2 : ℝ) + n - 1) n := by
  have h := Ring.choose_add_smul_choose ((k : ℝ) - 1 / 2) k n
  rw [nsmul_eq_mul, Nat.add_comm k n, Nat.choose_symm_add] at h
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul,
    centralBinom_eq_four_pow_mul_choose, centralBinom_eq_four_pow_mul_choose,
    Nat.cast_add, pow_add, show (n : ℝ) + k - 1 / 2 = k - 1 / 2 + n by ring,
    show (k : ℝ) + 1 / 2 + n - 1 = k - 1 / 2 + n by ring]
  linear_combination (4 : ℝ) ^ n * 4 ^ k * k.factorial * h

/-- For natural $k$ and real $x$ with $|x| < 1/4$, weighting $C_n x^n$ by the order-$k$
falling factorial of $n$ gives a series with sum $C_k k! (x/(1-4x))^k / \sqrt{1-4x}$. -/
private lemma hasSum_centralBinom_desc (k : ℕ) (x : ℝ) (hx : |x| < 1 / 4) :
    HasSum (fun n : ℕ => (Nat.centralBinom n : ℝ) * (n.descFactorial k : ℝ) * x ^ n)
      ((Nat.centralBinom k : ℝ) * (k.factorial : ℝ) * (x / (1 - 4 * x)) ^ k
        * (1 / Real.sqrt (1 - 4 * x))) := by
  have hpos : 0 < 1 - 4 * x := by linarith [le_abs_self x]
  rw [← hasSum_nat_add_iff' k, Finset.sum_eq_zero (fun n hn => by
    simp [Nat.descFactorial_eq_zero_iff_lt.mpr (Finset.mem_range.mp hn)]), sub_zero]
  have h := (Real.one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero (k + 1 / 2)).hasSum
    (y := 4 * x) (by
      rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm, ENNReal.ofReal_lt_one,
        Real.norm_eq_abs, abs_mul, abs_of_pos four_pos]
      linarith)
  simp only [zero_add] at h
  convert h.mul_left (Nat.centralBinom k * k.factorial * x ^ k) using 1
  · ext n
    simp only [centralBinom_mul_descFactorial, FormalMultilinearSeries.ofScalars_apply_eq,
      smul_eq_mul]
    ring
  · rw [Real.rpow_add hpos, Real.rpow_natCast, ← Real.sqrt_eq_rpow, div_pow]
    ring

/--
**Central binomial power sums via Stirling numbers.** For every natural number $m$ and every
real $x$ with $|x| < 1/4$,
$$\sum_{n=0}^{\infty} \binom{2n}{n} n^m x^n =
\frac{1}{\sqrt{1-4x}} \sum_{k=0}^{m} S(m,k) \binom{2k}{k}\, k! \left(\frac{x}{1-4x}\right)^k,$$
where $S(m,k)$ denotes the Stirling numbers of the second kind (and $n^0 = 1$ for every $n$).

The source asks for positive $m$; the identity also holds at $m = 0$, where both sides are the
generating function of the central binomial coefficients.

Proves `Wanted` entry `central_binom_power_sum_stirling`.

Source: Khristo N. Boyadzhiev, "Series with Central Binomial Coefficients,
Catalan Numbers, and Harmonic Numbers," Journal of Integer Sequences 15
(2012), Article 12.1.7, Theorem (label t3, equation 8), lines 155–160,
https://cs.uwaterloo.ca/journals/JIS/VOL15/Boyadzhiev/boyadzhiev6.tex
-/
theorem central_binom_power_sum_stirling
    (m : ℕ) (x : ℝ) (hx : |x| < 1 / 4) :
    ∑' n : ℕ, (Nat.centralBinom n : ℝ) * (n : ℝ) ^ m * x ^ n =
      1 / Real.sqrt (1 - 4 * x) *
        ∑ k ∈ Finset.range (m + 1),
          (Nat.stirlingSecond m k : ℝ) * (Nat.centralBinom k : ℝ) *
            (Nat.factorial k : ℝ) * (x / (1 - 4 * x)) ^ k := by
  have h := hasSum_sum fun j (_ : j ∈ Finset.range (m + 1)) =>
    (hasSum_centralBinom_desc j x hx).mul_left (Nat.stirlingSecond m j : ℝ)
  rw [Finset.mul_sum]
  refine ((h.congr_fun fun n => ?_).tsum_eq).trans (Finset.sum_congr rfl fun j _ => by ring)
  rw [← Nat.cast_pow, Nat.pow_eq_sum_stirlingSecond_mul_descFactorial, Nat.cast_sum,
    Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by push_cast; ring

end MetaMathlibExt
