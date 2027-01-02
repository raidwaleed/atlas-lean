/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.PSeriesComplex

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.AbelLimit
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.Bernoulli
import Mathlib.NumberTheory.Harmonic.Defs
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.Order.Filter.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Topology.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

section
/-!
# Ramanujan's Notebooks, Part I, Chapter 9, Entry 13

Entry 13 from B. C. Berndt, *Ramanujan's Notebooks, Part I* (Springer, 1985): for a natural number
`n ≥ 1` and a real `x ≠ 0` with `|x| < 2 * π`, a formula for the integral of
`u ^ n / 2 * cot (u / 2)` from `0` to `x` in terms of `ζ(n + 1)` and `C₁(x), …, Cₙ₊₁(x)`. Here
`C₁(x)` is `-log |2 * sin (x / 2)|` and, for `m ≥ 2`, `Cₘ(x)` is the sum over `k ≥ 1` of
`sin (k * x) / k ^ m` if `m` is even and of `cos (k * x) / k ^ m` if `m` is odd. The main theorem,
`ramanujan_part1_ch9_entry13_bernoulligen`, also states that the integrand is integrable from `0`
to `x`, that the series for `C₂(x), …, Cₙ₊₁(x)` are summable, and that the partial sums of
`∑ cos (k * x) / k` converge to `C₁(x)`.

The proof regularizes the series. For `0 < r < 1` and `m ≥ 0` let `Cₘ(r, x)` be the sum over
`k ≥ 1` of `r ^ k * sin (k * x) / k ^ m` if `m` is even and of `r ^ k * cos (k * x) / k ^ m` if `m`
is odd. Up to sign, `Cₘ(r, x)` is the derivative of `Cₘ₊₁(r, x)` in `x`, so repeated integration by
parts evaluates the integral of `u ^ n * C₀(r, u)`. The formula follows in the limit `r → 1`.
-/

namespace MathlibExt.Analysis.Ramanujan.Part1Ch9

namespace Entry13Bernoulligen

open scoped Nat Real BigOperators Interval Polynomial ContDiff
open Filter Finset Topology MeasureTheory

noncomputable section

def chapter9ClausenTerm (m : ℕ) (x : ℝ) (k : ℕ) : ℝ :=
  if Even m then
    Real.sin (((k + 1 : ℕ) : ℝ) * x) / (((k + 1 : ℕ) : ℝ) ^ m)
  else
    Real.cos (((k + 1 : ℕ) : ℝ) * x) / (((k + 1 : ℕ) : ℝ) ^ m)

def chapter9Clausen (m : ℕ) (x : ℝ) : ℝ :=
  if m = 0 then 0
  else if m = 1 then -Real.log |2 * Real.sin (x / 2)|
  else ∑' k : ℕ, chapter9ClausenTerm m x k

def chapter9Entry13Integrand (n : ℕ) (u : ℝ) : ℝ :=
  u ^ n / 2 * (Real.cos (u / 2) / Real.sin (u / 2))

/-- **Termwise bound for the Clausen series (Chapter 9, Entry 13).** For natural numbers $m$ and
$k$ and a real number $x$, let $t_k = \sin((k+1)x)/(k+1)^m$ if $m$ is even and
$t_k = \cos((k+1)x)/(k+1)^m$ if $m$ is odd. Then $\lvert t_k\rvert \le 1/(k+1)^m$. -/
theorem chapter9ClausenTerm_norm_bound (m : ℕ) (x : ℝ) (k : ℕ) :
    ‖chapter9ClausenTerm m x k‖ ≤ 1 / ((((k + 1 : ℕ)) : ℝ) ^ m) := by
  unfold chapter9ClausenTerm
  split_ifs <;> rw [norm_div, Real.norm_of_nonneg (by positivity : 0 ≤ ((k + 1 : ℕ) : ℝ) ^ m)] <;>
    gcongr
  exacts [Real.abs_sin_le_one _, Real.abs_cos_le_one _]

private lemma chapter9ClausenTerm_shift_summable (m : ℕ) (hm : 2 ≤ m) :
    Summable (fun k : ℕ => (1 : ℝ) / ((((k + 1 : ℕ)) : ℝ) ^ m)) := by
  have h : Summable (fun n : ℕ => (1 : ℝ) / ((n : ℝ) ^ m)) :=
    (Real.summable_one_div_nat_pow).mpr (by omega)
  exact (summable_nat_add_iff 1).mpr h

/-- **Summability of the Clausen series (Chapter 9, Entry 13).** For every natural number
$m \ge 2$ and every real $x$, the series $\sum_{k \ge 1} \sin(kx)/k^m$ (if $m$ is even) or
$\sum_{k \ge 1} \cos(kx)/k^m$ (if $m$ is odd) is summable. -/
theorem chapter9ClausenTerm_summable_of_two_le (m : ℕ) (x : ℝ) (hm : 2 ≤ m) :
    Summable (chapter9ClausenTerm m x) :=
  Summable.of_norm_bounded (chapter9ClausenTerm_shift_summable m hm)
    (chapter9ClausenTerm_norm_bound m x)

/-- **Clausen function of order zero (Chapter 9, Entry 13).** The Clausen-type functions $C_m$
of Entry 13 are defined by $C_1(x) = -\log\lvert 2\sin(x/2)\rvert$ and, for $m \ge 2$,
$C_m(x) = \sum_{k \ge 1} \sin(kx)/k^m$ for even $m$ and $C_m(x) = \sum_{k \ge 1} \cos(kx)/k^m$
for odd $m$, together with the convention $C_0 = 0$: for every real $x$, $C_0(x) = 0$. -/
theorem chapter9Clausen_zero (x : ℝ) : chapter9Clausen 0 x = 0 := by
  rfl

/-- **Clausen function of order one (Chapter 9, Entry 13).** The order-one Clausen-type function
$C_1$ of Entry 13 is the log-sine function: for every real $x$,
$C_1(x) = -\log\lvert 2\sin(x/2)\rvert$, with the convention $\log 0 = 0$, so that $C_1$ vanishes
at the integer multiples of $2\pi$. -/
theorem chapter9Clausen_one (x : ℝ) :
    chapter9Clausen 1 x = -Real.log |2 * Real.sin (x / 2)| := by
  rfl

/-- **Clausen functions of order at least two as series (Chapter 9, Entry 13).** Let $C_m$ be the
Clausen-type function of Entry 13, with $C_0 = 0$ and $C_1(x) = -\log\lvert 2\sin(x/2)\rvert$.
For every natural number $m \ge 2$ and every real $x$, $C_m(x) = \sum_{k \ge 1} \sin(kx)/k^m$ if
$m$ is even and $C_m(x) = \sum_{k \ge 1} \cos(kx)/k^m$ if $m$ is odd. -/
theorem chapter9Clausen_of_two_le (m : ℕ) (x : ℝ) (hm : 2 ≤ m) :
    chapter9Clausen m x = ∑' k : ℕ, chapter9ClausenTerm m x k := by
  unfold chapter9Clausen
  split_ifs with h0 h1
  · omega
  · omega
  · rfl

/-! ## The integrand -/

/-- If `u ≠ 0` and `|u| < 2 * π`, then `sin (u / 2) ≠ 0`. -/
private lemma sin_half_ne_zero {u : ℝ} (hu0 : u ≠ 0) (hu : |u| < 2 * Real.pi) :
    Real.sin (u / 2) ≠ 0 := by
  obtain ⟨h1, h2⟩ := abs_lt.1 hu
  exact mt (Real.sin_eq_zero_iff_of_lt_of_lt (by linarith) (by linarith)).1
    (div_ne_zero hu0 two_ne_zero)

/-- For `n ≥ 1` and `|x| < 2 * π` the integrand is interval integrable from `0` to `x`: off `u = 0`
it equals `u ^ (n - 1) * (cos (u / 2) / sinc (u / 2))`, which is continuous on that interval. -/
private lemma entry13_intervalIntegrable (n : ℕ) (x : ℝ) (hn : 1 ≤ n) (hx : |x| < 2 * Real.pi) :
    IntervalIntegrable (chapter9Entry13Integrand n) volume 0 x := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hc : ContinuousOn (fun u : ℝ => u ^ n * (Real.cos (u / 2) / Real.sinc (u / 2)))
      (Set.uIcc 0 x) := by
    refine ContinuousOn.mul (by fun_prop) (ContinuousOn.div (by fun_prop) (by fun_prop) ?_)
    intro u hu
    have h : |u| ≤ |x| := by simpa using Set.abs_sub_left_of_mem_uIcc hu
    exact (Real.sinc_pos (by rw [abs_div, abs_two]; linarith)).ne'
  refine hc.intervalIntegrable.congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [Measure.ae_ne volume (0 : ℝ)] with u hu
  unfold chapter9Entry13Integrand
  rw [Real.sinc_of_ne_zero (div_ne_zero hu two_ne_zero), div_div_eq_mul_div]
  ring

/-! ## The regularized series -/

/-- The regularized Clausen series of order `m`: the `k`-th term is multiplied by `r ^ (k + 1)`. -/
private def entry13C (m : ℕ) (r x : ℝ) : ℝ :=
  ∑' k : ℕ, r ^ (k + 1) * chapter9ClausenTerm m x k

private lemma norm_circleMap_lt_one {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) (x : ℝ) :
    ‖circleMap 0 r x‖ < 1 := by
  rw [norm_circleMap_zero, abs_of_pos hr.1]
  exact hr.2

/-- Closed form of the regularized series of order zero, for `0 < r < 1`: the right side is the
imaginary part of `w / (1 - w)` for `w = r * exp (x * I)`. -/
private lemma entry13C_zero {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) (x : ℝ) :
    entry13C 0 r x = r * Real.sin x / ((1 - r) ^ 2 + 4 * r * Real.sin (x / 2) ^ 2) := by
  have h := (Complex.hasSum_im ((hasSum_geometric_of_norm_lt_one
    (norm_circleMap_lt_one hr x)).mul_left (circleMap 0 r x))).tsum_eq
  have hD : Complex.normSq (1 - circleMap 0 r x) =
      (1 - r) ^ 2 + 4 * r * Real.sin (x / 2) ^ 2 := by
    rw [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, circleMap_zero_re, circleMap_zero_im,
      Complex.one_re, Complex.one_im, Real.sin_sq_eq_half_sub, mul_div_cancel₀ _ two_ne_zero]
    linear_combination r ^ 2 * Real.sin_sq_add_cos_sq x
  rw [← div_eq_mul_inv, Complex.div_im, hD, Complex.sub_re, Complex.sub_im, circleMap_zero_re,
    circleMap_zero_im, Complex.one_re, Complex.one_im] at h
  refine (tsum_congr fun k => ?_).trans (h.trans (by ring))
  rw [← pow_succ', circleMap_zero_pow, circleMap_zero_im]
  unfold chapter9ClausenTerm
  simp

/-- Closed form of the regularized series of order one, for `0 < r < 1`: the right side is the
real part of `-log (1 - w)` for `w = r * exp (x * I)`. -/
private lemma entry13C_one {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) (x : ℝ) :
    entry13C 1 r x = -Real.log ‖1 - circleMap 0 r x‖ := by
  rw [← Complex.log_re, ← Complex.neg_re, ← (Complex.hasSum_re
    (Complex.hasSum_taylorSeries_neg_log' (norm_circleMap_lt_one hr x))).tsum_eq]
  refine tsum_congr fun k => ?_
  rw [circleMap_zero_pow, ← Nat.cast_add_one, ← Complex.ofReal_natCast, Complex.div_ofReal_re,
    circleMap_zero_re]
  unfold chapter9ClausenTerm
  simp [mul_div_assoc]

private lemma continuous_entry13C_zero {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    Continuous (entry13C 0 r) := by
  have h0 := hr.1
  have h1 := sub_pos.2 hr.2
  rw [funext (entry13C_zero hr)]
  exact Continuous.div (by fun_prop) (by fun_prop) fun u => by positivity

/-- The derivative in `x` of the Clausen term of order `m + 1` is `-(-1) ^ m` times the one of
order `m`. -/
private lemma clausenTerm_hasDerivAt (m k : ℕ) (x : ℝ) :
    HasDerivAt (fun y => chapter9ClausenTerm (m + 1) y k)
      (-(-1) ^ m * chapter9ClausenTerm m x k) x := by
  have hl := hasDerivAt_const_mul (x := x) ((k + 1 : ℕ) : ℝ)
  unfold chapter9ClausenTerm
  rcases Nat.even_or_odd m with hm | hm
  · simp only [hm, Nat.even_add_one, not_true, ite_true, ite_false, hm.neg_one_pow]
    exact (hl.cos.div_const _).congr_deriv (by rw [pow_succ]; field_simp)
  · simp only [Nat.not_even_iff_odd.2 hm, Nat.even_add_one, not_false_iff, ite_true, ite_false,
      hm.neg_one_pow]
    exact (hl.sin.div_const _).congr_deriv (by rw [pow_succ]; field_simp)

private lemma norm_regularized_le (m : ℕ) {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) (x : ℝ) (k : ℕ) :
    ‖r ^ (k + 1) * chapter9ClausenTerm m x k‖ ≤ r ^ (k + 1) := by
  have h : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) ^ m := one_le_pow₀ (by exact_mod_cast Nat.le_add_left 1 k)
  rw [norm_mul, Real.norm_of_nonneg (pow_nonneg hr.1.le _)]
  exact mul_le_of_le_one_right (pow_nonneg hr.1.le _)
    ((chapter9ClausenTerm_norm_bound m x k).trans (div_le_one_of_le₀ h (by positivity)))

/-- For `0 < r < 1`, the derivative in `x` of the regularized series of order `m + 1` is
`-(-1) ^ m` times the one of order `m`. -/
private lemma entry13C_hasDerivAt (m : ℕ) {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) (x : ℝ) :
    HasDerivAt (entry13C (m + 1) r) (-(-1) ^ m * entry13C m r x) x := by
  have hs : Summable fun k : ℕ => r ^ (k + 1) :=
    (summable_nat_add_iff 1).2 (summable_geometric_of_lt_one hr.1.le hr.2)
  rw [entry13C, ← tsum_mul_left]
  refine hasDerivAt_tsum (y₀ := 0) hs (fun k y =>
    ((clausenTerm_hasDerivAt m k y).const_mul _).congr_deriv (mul_left_comm _ _ _))
    (fun k y => ?_) (.of_norm_bounded hs (norm_regularized_le _ hr _)) x
  rw [norm_mul, norm_neg, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  exact norm_regularized_le m hr y k

/-! ## The identity for fixed `r` -/

/-- The coefficient of `x ^ (n - j)` in the sum of the main theorem. For `j ≤ n` it equals
`(-1) ^ (j * (j + 1) / 2) * n! / (n - j)!`, and for `j > n` it is `0`. -/
private def entry13A (n j : ℕ) : ℝ := (-1) ^ (j * (j + 1) / 2) * n.descFactorial j

private lemma entry13A_succ (n j : ℕ) :
    entry13A n (j + 1) * (-1) ^ (j + 1) = entry13A n j * (n - j : ℕ) := by
  have h : (-1 : ℝ) ^ (j + 1) * (-1) ^ (j + 1) = 1 := by rw [← mul_pow]; simp
  rw [entry13A, entry13A, show (j + 1) * (j + 1 + 1) = j * (j + 1) + 2 * (j + 1) by ring,
    Nat.add_mul_div_left _ _ two_pos, pow_add, Nat.descFactorial_succ]
  push_cast
  linear_combination (-1 : ℝ) ^ (j * (j + 1) / 2) * (n - j : ℕ) * n.descFactorial j * h

/-- The regularized form of the main theorem, for `0 < r < 1`. The antiderivative comes from
repeated integration by parts: the derivatives of its summands telescope. -/
private lemma entry13_integral_eq (n : ℕ) {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) (x : ℝ) :
    ∫ u in (0 : ℝ)..x, u ^ n * entry13C 0 r u = entry13A n n * entry13C (n + 1) r 0 -
      ∑ j ∈ range (n + 1), entry13A n j * x ^ (n - j) * entry13C (j + 1) r x := by
  have hd (y : ℝ) : HasDerivAt (fun y => -∑ j ∈ range (n + 1),
      entry13A n j * y ^ (n - j) * entry13C (j + 1) r y) (y ^ n * entry13C 0 r y) y := by
    let f (j : ℕ) : ℝ := entry13A n j * (-1) ^ j * y ^ (n - j) * entry13C j r y
    refine (HasDerivAt.fun_sum fun j _ => ((hasDerivAt_pow (n - j) y).const_mul
      (entry13A n j)).fun_mul (entry13C_hasDerivAt j hr y)).fun_neg.congr_deriv ?_
    rw [show y ^ n * entry13C 0 r y = f 0 - f (n + 1) by simp [f, entry13A], ← sum_range_sub',
      ← sum_neg_distrib]
    refine sum_congr rfl fun j _ => ?_
    simp only [f]
    rw [entry13A_succ, Nat.sub_add_eq]
    ring
  have h0 : ∑ j ∈ range (n + 1), entry13A n j * (0 : ℝ) ^ (n - j) * entry13C (j + 1) r 0 =
      entry13A n n * entry13C (n + 1) r 0 := by
    rw [sum_range_succ, sum_eq_zero fun j hj => ?_, Nat.sub_self, pow_zero, mul_one, zero_add]
    rw [zero_pow (Nat.sub_ne_zero_of_lt (mem_range.1 hj)), mul_zero, zero_mul]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hd y)
    (((continuous_pow n).mul (continuous_entry13C_zero hr)).intervalIntegrable _ _), h0]
  ring

/-! ## The limit `r → 1` -/

private lemma eventually_mem_Ioo : ∀ᶠ r in 𝓝[<] (1 : ℝ), r ∈ Set.Ioo (0 : ℝ) 1 :=
  Ioo_mem_nhdsLT zero_lt_one

/-- For `n ≥ 1` and `|x| < 2 * π`, the integral of `u ^ n * entry13C 0 r u` converges to the one in
the main theorem as `r → 1` from below. The proof is by dominated convergence: the integrand is the
limit integrand times a factor in `[0, 1]`, which tends to `1` where `sin (u / 2) ≠ 0`. -/
private lemma entry13_tendsto_integral (n : ℕ) (x : ℝ) (hn : 1 ≤ n) (hx : |x| < 2 * Real.pi) :
    Tendsto (fun r : ℝ => ∫ u in (0 : ℝ)..x, u ^ n * entry13C 0 r u) (𝓝[<] 1)
      (𝓝 (∫ u in (0 : ℝ)..x, chapter9Entry13Integrand n u)) := by
  have hq {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) (u : ℝ) : u ^ n * entry13C 0 r u =
      chapter9Entry13Integrand n u * (4 * r * Real.sin (u / 2) ^ 2 /
        ((1 - r) ^ 2 + 4 * r * Real.sin (u / 2) ^ 2)) := by
    have hs : Real.sin u = 2 * Real.sin (u / 2) * Real.cos (u / 2) := by
      rw [← Real.sin_two_mul, mul_div_cancel₀ _ two_ne_zero]
    unfold chapter9Entry13Integrand
    rw [entry13C_zero hr, hs]
    rcases eq_or_ne (Real.sin (u / 2)) 0 with h | h
    · simp [h]
    · field_simp
      ring
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun u => ‖chapter9Entry13Integrand n u‖) (eventually_mem_Ioo.mono fun r hr => ?_)
    (eventually_mem_Ioo.mono fun r hr => .of_forall fun u _ => ?_)
    (entry13_intervalIntegrable n x hn hx).norm ?_
  · exact ((continuous_pow n).mul (continuous_entry13C_zero hr)).aestronglyMeasurable
  · have h0 := hr.1
    have h1 := sub_pos.2 hr.2
    rw [hq hr, norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) ((Real.norm_of_nonneg (by positivity)).trans_le
      (div_le_one_of_le₀ (le_add_of_nonneg_left (sq_nonneg _)) (by positivity)))
  · filter_upwards [Measure.ae_ne volume (0 : ℝ)] with u hu0 hu
    have h : |u| ≤ |x| := by simpa using Set.abs_sub_left_of_mem_uIcc (Set.uIoc_subset_uIcc hu)
    have hs := sin_half_ne_zero hu0 (h.trans_lt hx)
    have hc : ContinuousAt (fun r : ℝ => chapter9Entry13Integrand n u * (4 * r *
        Real.sin (u / 2) ^ 2 / ((1 - r) ^ 2 + 4 * r * Real.sin (u / 2) ^ 2))) 1 :=
      .mul (by fun_prop) (.div (by fun_prop) (by fun_prop) (by simp [hs]))
    convert (hc.tendsto.mono_left nhdsWithin_le_nhds).congr'
      (eventually_mem_Ioo.mono fun r hr => (hq hr u).symm) using 2
    simp [hs]

/-- For `x ≠ 0` and `|x| < 2 * π`, the regularized series of order one converges to
`chapter9Clausen 1 x` as `r → 1` from below. -/
private lemma tendsto_entry13C_one {x : ℝ} (hx0 : x ≠ 0) (hx : |x| < 2 * Real.pi) :
    Tendsto (entry13C 1 · x) (𝓝[<] 1) (𝓝 (chapter9Clausen 1 x)) := by
  have hc : Continuous fun r : ℝ => ‖1 - circleMap 0 r x‖ := by unfold circleMap; fun_prop
  have h1 : ‖1 - circleMap 0 1 x‖ = |2 * Real.sin (x / 2)| := by
    rw [norm_sub_rev, circleMap_zero, Complex.ofReal_one, one_mul, mul_comm,
      Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs]
  refine .congr' (eventually_mem_Ioo.mono fun r hr => (entry13C_one hr x).symm)
    (Tendsto.mono_left ?_ nhdsWithin_le_nhds)
  exact ((hc.tendsto' 1 _ h1).log
    (abs_ne_zero.2 (mul_ne_zero two_ne_zero (sin_half_ne_zero hx0 hx)))).neg

/-- For `m ≥ 2` and every real `x`, the regularized series of order `m` converges to
`chapter9Clausen m x` as `r → 1` from below. -/
private lemma tendsto_entry13C {m : ℕ} (hm : 2 ≤ m) (x : ℝ) :
    Tendsto (entry13C m · x) (𝓝[<] 1) (𝓝 (chapter9Clausen m x)) := by
  rw [chapter9Clausen_of_two_le m x hm]
  refine tendsto_tsum_of_dominated_convergence (chapter9ClausenTerm_shift_summable m hm)
    (fun k => ?_) (eventually_mem_Ioo.mono fun r hr k => ?_)
  · have hc : Continuous fun r : ℝ => r ^ (k + 1) * chapter9ClausenTerm m x k := by fun_prop
    exact (hc.tendsto' 1 _ (by simp)).mono_left nhdsWithin_le_nhds
  · rw [norm_mul, norm_pow, Real.norm_of_nonneg hr.1.le]
    exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hr.1.le hr.2.le)).trans
      (chapter9ClausenTerm_norm_bound m x k)

/-! ## The constant term -/

/-- The constant term of the main theorem, for `n ≥ 1`. For odd `n` both sides are zero. -/
private lemma entry13_const_term (n : ℕ) (hn : 1 ≤ n) :
    entry13A n n * chapter9Clausen (n + 1) 0 =
      Real.cos (n * Real.pi / 2) * n.factorial * (riemannZeta ((n + 1 : ℕ) : ℂ)).re := by
  rw [chapter9Clausen_of_two_le _ _ (by omega), entry13A, Nat.descFactorial_self]
  unfold chapter9ClausenTerm
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · have hs : (-1 : ℝ) ^ (2 * m * (2 * m + 1) / 2) = (-1) ^ m := by
      rw [mul_assoc, Nat.mul_div_cancel_left _ two_pos, pow_mul',
        (odd_two_mul_add_one m).neg_one_pow]
    have hc : Real.cos ((2 * m : ℕ) * Real.pi / 2) = (-1) ^ m := by
      rw [← Real.cos_nat_mul_pi, Nat.cast_mul, Nat.cast_two, mul_assoc, mul_div_cancel_left₀ _
        two_ne_zero]
    rw [hs, hc, zeta_eq_tsum_one_div_nat_add_one_cpow (by
      rw [Complex.natCast_re]; exact_mod_cast Nat.lt_succ_of_le hn),
      ← Complex.ofReal_re (∑' k : ℕ, _), Complex.ofReal_tsum]
    simp only [Complex.cpow_natCast]
    simp
  · have hc : Real.cos ((2 * m + 1 : ℕ) * Real.pi / 2) = 0 := by
      rw [show ((2 * m + 1 : ℕ) : ℝ) * Real.pi / 2 = m * Real.pi + Real.pi / 2 by push_cast; ring,
        Real.cos_add_pi_div_two, Real.sin_nat_mul_pi, neg_zero]
    rw [hc]
    simp [show Even (2 * m + 1 + 1) from ⟨m + 1, by ring⟩]

/-! ## The partial sums of the series of order one -/

/-- If `sin (x / 2) ≠ 0`, the partial sums of `∑ cos ((i + 1) * x)` are bounded: multiplied by
`2 * sin (x / 2)` they telescope. -/
private lemma norm_sum_cos_le {x : ℝ} (hs : Real.sin (x / 2) ≠ 0) (n : ℕ) :
    ‖∑ i ∈ range n, Real.cos (((i + 1 : ℕ) : ℝ) * x)‖ ≤ 2 / ‖2 * Real.sin (x / 2)‖ := by
  have h : 2 * Real.sin (x / 2) * ∑ i ∈ range n, Real.cos (((i + 1 : ℕ) : ℝ) * x) =
      Real.sin ((n + 1 / 2) * x) - Real.sin (x / 2) := by
    induction n with
    | zero => simp [div_eq_inv_mul]
    | succ n ih =>
      rw [sum_range_succ, mul_add, ih, Real.two_mul_sin_mul_cos,
        show x / 2 - ((n + 1 : ℕ) : ℝ) * x = -((n + 1 / 2) * x) by push_cast; ring, Real.sin_neg,
        show x / 2 + ((n + 1 : ℕ) : ℝ) * x = (((n + 1 : ℕ) : ℝ) + 1 / 2) * x by ring]
      ring
  rw [le_div_iff₀ (norm_pos_iff.2 (mul_ne_zero two_ne_zero hs)), mul_comm, ← norm_mul, h]
  exact (norm_sub_le _ _).trans ((add_le_add (Real.abs_sin_le_one _)
    (Real.abs_sin_le_one _)).trans_eq one_add_one_eq_two)

/-- For `x ≠ 0` and `|x| < 2 * π`, the partial sums of `∑ cos (k * x) / k` converge to
`chapter9Clausen 1 x`: they converge by Dirichlet's test, and Abel's theorem gives the limit. -/
private lemma entry13_conjunct2 (x : ℝ) (hx0 : x ≠ 0) (hx : |x| < 2 * Real.pi) :
    Tendsto (fun N : ℕ => ∑ k ∈ range N, Real.cos (((k + 1 : ℕ) : ℝ) * x) / ((k + 1 : ℕ) : ℝ))
      atTop (𝓝 (chapter9Clausen 1 x)) := by
  obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete
    (Antitone.cauchySeq_series_mul_of_tendsto_zero_of_bounded
      (f := fun k : ℕ => (1 : ℝ) / ((k + 1 : ℕ) : ℝ))
      (fun a b hab => one_div_le_one_div_of_le (by positivity) (by gcongr))
      ((tendsto_add_atTop_iff_nat 1).2 tendsto_one_div_atTop_nhds_zero_nat)
      (norm_sum_cos_le (sin_half_ne_zero hx0 hx)))
  simp only [smul_eq_mul, one_div_mul_eq_div] at hl
  have h := (tendsto_id.mono_left nhdsWithin_le_nhds).mul
    (Real.tendsto_tsum_powerSeries_nhdsWithin_lt hl)
  rw [one_mul] at h
  rwa [tendsto_nhds_unique (h.congr fun r => ?_) (tendsto_entry13C_one hx0 hx)] at hl
  rw [entry13C, ← tsum_mul_left]
  refine tsum_congr fun k => ?_
  unfold chapter9ClausenTerm
  rw [ite_eq_right Nat.not_even_one, pow_one, id_eq]
  ring

/-- **Integrals of $u^n \cot(u/2)$ via Clausen functions (Chapter 9, Entry 13).** For real $x$
let $C_1(x) = -\log\lvert 2\sin(x/2)\rvert$ and, for $m \ge 2$, let
$C_m(x) = \sum_{k \ge 1} \sin(kx)/k^m$ if $m$ is even and $C_m(x) = \sum_{k \ge 1} \cos(kx)/k^m$
if $m$ is odd. Let $n \ge 1$ be a natural number and $x$ a nonzero real number with
$\lvert x\rvert < 2\pi$. Then the function $u \mapsto \frac{u^n}{2}\cot\frac{u}{2}$ is integrable
on the interval between $0$ and $x$; the partial sums $\sum_{k=1}^{N} \cos(kx)/k$ converge to
$C_1(x)$ as $N \to \infty$; for every natural number $m$ with $2 \le m \le n + 1$ the series
defining $C_m(x)$ is summable; and, with $\zeta$ the Riemann zeta function,
$$
\int_0^x \frac{u^n}{2}\cot\frac{u}{2}\,du = \cos\frac{n\pi}{2}\,n!\,\zeta(n+1) -
\sum_{j=0}^{n} (-1)^{j(j+1)/2}\,\frac{n!}{(n-j)!}\,x^{n-j}\,C_{j+1}(x).
$$

Source: Bruce C. Berndt, Ramanujan's Notebooks, Part I, Chapter 9.
-/
theorem ramanujan_part1_ch9_entry13_bernoulligen (n : ℕ) (x : ℝ)
    (hn : 1 ≤ n) (hx0 : x ≠ 0) (hx : |x| < 2 * Real.pi) :
    IntervalIntegrable (chapter9Entry13Integrand n) volume 0 x ∧
      Tendsto
        (fun N : ℕ => ∑ k ∈ range N,
          Real.cos (((k + 1 : ℕ) : ℝ) * x) / ((k + 1 : ℕ) : ℝ))
        atTop (𝓝 (chapter9Clausen 1 x)) ∧
      (∀ m : ℕ, 2 ≤ m → m ≤ n + 1 →
        Summable (chapter9ClausenTerm m x)) ∧
      (∫ u in (0 : ℝ)..x, chapter9Entry13Integrand n u) =
        Real.cos (n * Real.pi / 2) * n.factorial *
            (riemannZeta ((n + 1 : ℕ) : ℂ)).re -
          ∑ j ∈ range (n + 1),
            (-1 : ℝ) ^ (j * (j + 1) / 2) *
              (n.factorial : ℝ) / ((n - j).factorial : ℝ) *
              x ^ (n - j) * chapter9Clausen (j + 1) x := by
  refine ⟨entry13_intervalIntegrable n x hn hx, entry13_conjunct2 x hx0 hx,
    fun m hm _ => chapter9ClausenTerm_summable_of_two_le m x hm, ?_⟩
  have hC (j : ℕ) : Tendsto (entry13C (j + 1) · x) (𝓝[<] 1) (𝓝 (chapter9Clausen (j + 1) x)) := by
    rcases j.eq_zero_or_pos with rfl | hj
    exacts [tendsto_entry13C_one hx0 hx, tendsto_entry13C (by omega) x]
  -- Both sides of `entry13_integral_eq` converge as `r → 1`.
  rw [tendsto_nhds_unique_of_eventuallyEq (entry13_tendsto_integral n x hn hx)
    (((tendsto_entry13C (by omega) 0).const_mul (entry13A n n)).sub
      (tendsto_finsetSum (range (n + 1)) fun j _ => (hC j).const_mul (entry13A n j * x ^ (n - j))))
    (eventually_mem_Ioo.mono fun r hr => entry13_integral_eq n hr x), entry13_const_term n hn]
  refine congrArg _ (sum_congr rfl fun j hj => ?_)
  have h : ((n - j).factorial : ℝ) ≠ 0 := by positivity
  rw [entry13A, ← Nat.factorial_mul_descFactorial (mem_range_succ_iff.1 hj), Nat.cast_mul]
  field_simp

end
end Entry13Bernoulligen
end MathlibExt.Analysis.Ramanujan.Part1Ch9
end
