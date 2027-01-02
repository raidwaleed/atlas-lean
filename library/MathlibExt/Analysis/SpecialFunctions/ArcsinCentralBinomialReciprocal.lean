/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Choose.Central

@[expose] public section

namespace MetaMathlibExt

/-- The coefficient `4 ^ (n + 1) / ((n + 1) * (2 * (n + 1)).choose (n + 1))` of `x ^ (2 * n + 1)`
in the power series that defines `arcsinSum x`. -/
private noncomputable def arcsinCoeff (n : ℕ) : ℝ :=
  4 ^ (n + 1) / ((n + 1) * (n + 1).centralBinom : ℕ)

private lemma arcsinCoeff_succ (n : ℕ) :
    (2 * n + 3) * arcsinCoeff (n + 1) = (2 * n + 2) * arcsinCoeff n := by
  have h : ((n + 1).centralBinom : ℝ) ≠ 0 := by exact_mod_cast (n + 1).centralBinom_ne_zero
  rw [arcsinCoeff, arcsinCoeff, Nat.succ_mul_centralBinom_succ]
  push_cast
  field_simp
  ring

private lemma norm_arcsinCoeff_le (n : ℕ) : ‖arcsinCoeff n‖ ≤ 2 := by
  have h := Nat.four_pow_le_two_mul_self_mul_centralBinom (n + 1) n.succ_pos
  rw [mul_assoc] at h
  rw [arcsinCoeff, Real.norm_of_nonneg (by positivity)]
  exact div_le_of_le_mul₀ (by positivity) two_pos.le (by exact_mod_cast h)

/-- The sum of the power series with terms `arcsinCoeff n * x ^ (2 * n + 1)`, which converges for
`|x| < 1` by `arcsinSum_aux`. The series in `arcsin_central_binomial_reciprocal_series` is `x`
times this one. -/
private noncomputable def arcsinSum (x : ℝ) : ℝ := ∑' n : ℕ, arcsinCoeff n * x ^ (2 * n + 1)

/-- For `|x| < 1`, the power series that defines `arcsinSum x` converges, and its termwise
derivative converges to the derivative of `arcsinSum` at `x`. -/
private lemma arcsinSum_aux {x : ℝ} (hx : |x| < 1) :
    HasSum (fun n : ℕ => arcsinCoeff n * x ^ (2 * n + 1)) (arcsinSum x) ∧
      ∃ s, HasSum (fun n : ℕ => arcsinCoeff n * ((2 * n + 1) * x ^ (2 * n))) s ∧
        HasDerivAt arcsinSum s x := by
  obtain ⟨r, hxr, hr⟩ := exists_between hx
  have hr0 : 0 < r := (abs_nonneg x).trans_lt hxr
  have hr2 : ‖r ^ 2‖ < 1 := by
    rwa [Real.norm_of_nonneg (sq_nonneg r), sq_lt_one_iff_abs_lt_one, abs_of_pos hr0]
  have hu : Summable fun n : ℕ => 2 * ((2 * (n : ℝ) + 1) * r ^ (2 * n)) := by
    refine (((summable_pow_mul_geometric_of_norm_lt_one 1 hr2).mul_left 4).add
      ((summable_geometric_of_norm_lt_one hr2).mul_left 2)).congr fun n => ?_
    rw [pow_mul]
    ring
  have hd (n : ℕ) (y : ℝ) (_ : y ∈ Set.Ioo (-r) r) :
      HasDerivAt (fun z => arcsinCoeff n * z ^ (2 * n + 1))
        (arcsinCoeff n * ((2 * n + 1) * y ^ (2 * n))) y := by
    simpa using (hasDerivAt_pow (2 * n + 1) y).const_mul (arcsinCoeff n)
  have hb (n : ℕ) (y : ℝ) (hy : y ∈ Set.Ioo (-r) r) :
      ‖arcsinCoeff n * ((2 * n + 1) * y ^ (2 * n))‖ ≤ 2 * ((2 * n + 1) * r ^ (2 * n)) := by
    rw [norm_mul, norm_mul, norm_pow, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * n + 1)]
    gcongr
    exacts [norm_arcsinCoeff_le n, (abs_lt.2 hy).le]
  have h0 : (0 : ℝ) ∈ Set.Ioo (-r) r := by simpa using hr0
  have hs : Summable fun n : ℕ => arcsinCoeff n * (0 : ℝ) ^ (2 * n + 1) := by simp [summable_zero]
  have hxr' := abs_lt.1 hxr
  exact ⟨(summable_of_summable_hasDerivAt_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo
      hd hb h0 hs hxr').hasSum, _, (Summable.of_norm_bounded hu fun n => hb n x hxr').hasSum,
    hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo hd hb h0 hs hxr'⟩

/-- For `|x| < 1`, the derivative of `arcsinSum` at `x` is `(2 + x * arcsinSum x) / (1 - x ^ 2)`. -/
private lemma hasDerivAt_arcsinSum {x : ℝ} (hx : |x| < 1) :
    HasDerivAt arcsinSum ((2 + x * arcsinSum x) / (1 - x ^ 2)) x := by
  obtain ⟨h1, s, h2, h3⟩ := arcsinSum_aux hx
  -- Compare coefficients in `s = 2 + (x ^ 2 * s + x * arcsinSum x)`.
  have h := ((hasSum_nat_add_iff' 1).2 h2).unique
    (((h2.mul_left (x ^ 2)).add (h1.mul_left x)).congr_fun fun n => by
      push_cast
      linear_combination x ^ (2 * n + 2) * arcsinCoeff_succ n)
  have h0 : ∑ n ∈ Finset.range 1, arcsinCoeff n * ((2 * n + 1) * x ^ (2 * n)) = 2 := by
    norm_num [arcsinCoeff, Nat.centralBinom]
  refine h3.congr_deriv ((eq_div_iff (sub_pos.2 ((sq_lt_one_iff_abs_lt_one x).2 hx)).ne').2 ?_)
  linear_combination h + h0

/-- For `|x| < 1`, `arcsinSum x` equals `2 * arcsin x / √(1 - x ^ 2)`. -/
private lemma arcsinSum_eq {x : ℝ} (hx : |x| < 1) :
    arcsinSum x = 2 * Real.arcsin x / √(1 - x ^ 2) := by
  have hpos {y : ℝ} (hy : |y| < 1) : 0 < 1 - y ^ 2 := sub_pos.2 ((sq_lt_one_iff_abs_lt_one y).2 hy)
  have hd (y : ℝ) (hy : y ∈ Set.Ioo (-1) 1) :
      HasDerivAt (fun z => arcsinSum z * √(1 - z ^ 2) - 2 * Real.arcsin z) 0 y := by
    refine (((hasDerivAt_arcsinSum (abs_lt.2 hy)).mul
      (((hasDerivAt_pow 2 y).const_sub 1).sqrt (hpos (abs_lt.2 hy)).ne')).sub
      ((Real.hasDerivAt_arcsin hy.1.ne' hy.2.ne).const_mul 2)).congr_deriv ?_
    rw [div_mul_eq_mul_div, mul_div_assoc, Real.sqrt_div_self']
    push_cast
    ring
  have h := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun y hy => (hd y hy).differentiableAt.differentiableWithinAt) (fun y hy => (hd y hy).deriv)
    (abs_lt.1 hx) (by norm_num : (0 : ℝ) ∈ Set.Ioo (-1) 1)
  rw [eq_div_iff (Real.sqrt_pos.2 (hpos hx)).ne']
  simpa [arcsinSum, sub_eq_zero] using h

/--
**Lehmer's central binomial series for arcsin.** For every real number $x$ with $|x| < 1$, the
series
$$\sum_{m=1}^{\infty} \frac{(2x)^{2m}}{m \binom{2m}{m}}$$
converges unconditionally, and its sum is $\dfrac{2x}{\sqrt{1 - x^2}} \arcsin x$.

The source attributes the identity to D. H. Lehmer.

Proves `Wanted` entry `arcsin_central_binomial_reciprocal_series`.

Source: B. Sury, Tianming Wang, and Feng-Zhen Zhao, "Identities
Involving Reciprocals of Binomial Coefficients," Journal of Integer
Sequences 7 (2004), Article 04.2.8, Theorem, lines 365–371,
https://cs.uwaterloo.ca/journals/JIS/VOL7/Sury/sury99.tex
-/
theorem arcsin_central_binomial_reciprocal_series
    (x : ℝ)
    (hx : |x| < 1) :
    HasSum (fun m : ℕ =>
        (2 * x) ^ (2 * (m + 1)) / ((↑(m + 1) : ℝ) * ↑(Nat.choose (2 * (m + 1)) (m + 1))))
      ((2 * x / Real.sqrt (1 - x ^ 2)) * Real.arcsin x) := by
  have h := (arcsinSum_aux hx).1.mul_left x
  rw [arcsinSum_eq hx] at h
  convert h using 1
  · funext m
    rw [arcsinCoeff, Nat.centralBinom_eq_two_mul_choose, mul_pow, pow_mul 2]
    push_cast
    ring
  · ring

end MetaMathlibExt
