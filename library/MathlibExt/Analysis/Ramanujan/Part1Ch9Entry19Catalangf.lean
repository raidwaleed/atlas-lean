/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
import Mathlib.Analysis.SpecialFunctions.Integrals.Log
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.RingTheory.Binomial
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section

section
/-!
# Ramanujan's Notebooks, Part I, Chapter 9

Statements of entries from B. C. Berndt, *Ramanujan's Notebooks, Part I*
(Springer, 1985), with proofs.

This module proves `ramanujan_part1_ch9_entry19_catalangf`. For real `u` with `|u| ≤ 1`, let
`S u = ∑ C(2 k, k) u ^ (2 k + 1) / (2 ^ (2 k) (2 k + 1) ^ 2)` and
`T u = ∑ (-1) ^ k u ^ (2 k + 1) / (2 k + 1) ^ 2`, where both sums are over `k ≥ 0`. For
`0 ≤ x ≤ π / 4`, the theorem says that `2 cos x > 0`, that the series for `S (cos x) + S (sin x)`
and for `T (tan x)` are summable, and that
`S (cos x) + S (sin x) = π / 2 * log (2 cos x) + T (tan x)`.

The proof shows that the difference of the two sides is continuous on `[0, π / 4]`, has derivative
`0` on `(0, π / 4)` and vanishes at `0`:

* The power series of `arcsin` follows from the binomial series of `1 / √(1 - u ^ 2)`, and Mathlib
  has the power series of `arctan`. Differentiating `S` and `T` term by term then gives
  `S' u = arcsin u / u` and `T' u = arctan u / u` for `0 < |u| < 1`. So `S (sin θ)` has derivative
  `θ cot θ` for `0 < θ < π / 2`, which also covers `S (cos x) = S (sin (π / 2 - x))`.
* The difference at `0` is `S 1 - π / 2 * log 2`. It vanishes because `S (sin θ) - θ log (sin θ)`
  has derivative `-log (sin θ)` for `0 < θ < π / 2`, and the integral of `log (sin θ)` over
  `[0, π / 2]` is `-(π / 2) * log 2`.
-/

namespace MathlibExt.Analysis.Ramanujan.Part1Ch9

namespace Entry19Catalangf

noncomputable section

def chapter9Entry19CentralTerm (x : ℝ) (k : ℕ) : ℝ :=
  (Nat.choose (2 * k) k : ℝ) *
      (Real.cos x ^ (2 * k + 1) + Real.sin x ^ (2 * k + 1)) /
    ((2 : ℝ) ^ (2 * k) * (((2 * k + 1 : ℕ) : ℝ) ^ 2))

def chapter9Entry19TanTerm (x : ℝ) (k : ℕ) : ℝ :=
  (-1 : ℝ) ^ k * Real.tan x ^ (2 * k + 1) /
    (((2 * k + 1 : ℕ) : ℝ) ^ 2)

section Proof

open Real Set

/-! ### Odd series with bounded coefficients -/

/-- The series `∑ aₖ u ^ (2 k + 1) / (2 k + 1) ^ p` over `k ≥ 0`, or `0` if it is not summable. -/
private def oddSeries (a : ℕ → ℝ) (p : ℕ) (u : ℝ) : ℝ :=
  ∑' k : ℕ, a k * u ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ) ^ p

/-- The series `∑ aₖ u ^ (2 k) / (2 k + 1) ^ p` over `k ≥ 0`, or `0` if it is not summable. -/
private def evenSeries (a : ℕ → ℝ) (p : ℕ) (u : ℝ) : ℝ :=
  ∑' k : ℕ, a k * u ^ (2 * k) / ((2 * k + 1 : ℕ) : ℝ) ^ p

private theorem oddSeries_zero (a : ℕ → ℝ) (p : ℕ) : oddSeries a p 0 = 0 := by simp [oddSeries]

private theorem evenSeries_eq_div (a : ℕ → ℝ) (p : ℕ) {u : ℝ} (hu : u ≠ 0) :
    evenSeries a p u = oddSeries a p u / u := by
  rw [evenSeries, oddSeries, ← tsum_div_const]
  exact tsum_congr fun k => by rw [pow_succ]; field_simp

section BoundedCoefficients

variable {a : ℕ → ℝ} (ha : ∀ k, |a k| ≤ 1) {u r : ℝ}
include ha

private theorem norm_term_le (hu : |u| ≤ r) (m p k : ℕ) :
    ‖a k * u ^ m / ((2 * k + 1 : ℕ) : ℝ) ^ p‖ ≤ r ^ m / ((2 * k + 1 : ℕ) : ℝ) ^ p := by
  rw [norm_div, norm_mul, norm_pow, norm_pow, Real.norm_natCast]
  gcongr
  exact (mul_le_of_le_one_left (by positivity) (ha k)).trans
    (pow_le_pow_left₀ (abs_nonneg u) hu m)

private theorem norm_oddTerm_le (hu : |u| ≤ 1) (k : ℕ) :
    ‖a k * u ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ) ^ 2‖ ≤ 1 / ((k + 1 : ℕ) : ℝ) ^ 2 :=
  (norm_term_le ha hu (2 * k + 1) 2 k).trans (by rw [one_pow]; gcongr; omega)

private theorem summable_oddTerm (hu : |u| ≤ 1) :
    Summable fun k => a k * u ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ) ^ 2 :=
  .of_norm_bounded ((summable_nat_add_iff 1).2 (summable_one_div_nat_pow.2 one_lt_two))
    (norm_oddTerm_le ha hu)

private theorem continuousOn_oddSeries : ContinuousOn (oddSeries a 2) (Icc (-1) 1) :=
  continuousOn_tsum (fun k => by fun_prop)
    ((summable_nat_add_iff 1).2 (summable_one_div_nat_pow.2 one_lt_two))
    fun k _ hu => norm_oddTerm_le ha (abs_le.2 hu) k

/-- If `|aₖ| ≤ 1` for all `k` and `|u| < 1`, then the odd series with exponent `p + 1` can be
differentiated term by term at `u`: its derivative is the even series with exponent `p`. -/
private theorem hasDerivAt_oddSeries (p : ℕ) (hu : |u| < 1) :
    HasDerivAt (oddSeries a (p + 1)) (evenSeries a p u) u := by
  obtain ⟨r, hur, hr⟩ := exists_between hu
  have hr0 : 0 < r := (abs_nonneg u).trans_lt hur
  have hd (k : ℕ) (y : ℝ) :
      HasDerivAt (fun u => a k * u ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ) ^ (p + 1))
        (a k * y ^ (2 * k) / ((2 * k + 1 : ℕ) : ℝ) ^ p) y := by
    refine (((hasDerivAt_pow (2 * k + 1) y).const_mul (a k)).div_const _).congr_deriv ?_
    rw [Nat.add_sub_cancel]
    field_simp
    ring
  refine hasDerivAt_tsum_of_isPreconnected (t := Ioo (-r) r) (y₀ := 0)
    (summable_geometric_of_lt_one (sq_nonneg r) (pow_lt_one₀ hr0.le hr two_ne_zero)) isOpen_Ioo
    isPreconnected_Ioo (fun k y _ => hd k y) (fun k y hy => ?_) (by simp [hr0]) (by simp)
    (abs_lt.1 hur)
  rw [← pow_mul]
  exact (norm_term_le ha (abs_lt.2 hy).le (2 * k) p k).trans
    (div_le_self (by positivity) (one_le_pow₀ (by simp)))

end BoundedCoefficients

/-! ### The arcsine and arctangent series -/

/-- The normalized central binomial coefficient `C(2 k, k) / 2 ^ (2 k)`. -/
private def centralCoeff (k : ℕ) : ℝ := (Nat.choose (2 * k) k : ℝ) / 2 ^ (2 * k)

private theorem abs_centralCoeff_le_one (k : ℕ) : |centralCoeff k| ≤ 1 := by
  rw [centralCoeff, abs_of_nonneg (by positivity)]
  exact div_le_one_of_le₀ (by exact_mod_cast Nat.choose_le_two_pow (2 * k) k) (by positivity)

private theorem ascPochhammer_eval_half (n : ℕ) :
    (ascPochhammer ℝ n).eval (1 / 2) = n.factorial * centralCoeff n := by
  induction n with
  | zero => simp [centralCoeff]
  | succ n ih =>
    have h : ((n : ℝ) + 1) * Nat.choose (2 * (n + 1)) (n + 1) =
        2 * (2 * n + 1) * Nat.choose (2 * n) n := by
      exact_mod_cast Nat.succ_mul_centralBinom_succ n
    rw [ascPochhammer_succ_eval, ih, centralCoeff, centralCoeff, Nat.factorial_succ]
    push_cast
    field_simp
    linear_combination (-2 * 2 ^ (2 * n)) * h

private theorem choose_half (n : ℕ) :
    Ring.choose ((1 / 2 : ℝ) + (n : ℝ) - 1) n = centralCoeff n := by
  have h := Ring.factorial_nsmul_multichoose_eq_ascPochhammer (1 / 2 : ℝ) n
  rw [Polynomial.ascPochhammer_smeval_eq_eval, ascPochhammer_eval_half, nsmul_eq_mul,
    Ring.multichoose_eq] at h
  exact mul_left_cancel₀ (by positivity) h

/-- The binomial series `∑ C(2 k, k) / 2 ^ (2 k) * u ^ (2 k) = 1 / √(1 - u ^ 2)` for `|u| < 1`. -/
private theorem evenSeries_centralCoeff_zero {u : ℝ} (hu : |u| < 1) :
    evenSeries centralCoeff 0 u = 1 / √(1 - u ^ 2) := by
  have hmem : u ^ 2 ∈ Metric.eball (0 : ℝ) 1 := by
    rw [mem_eball_zero_iff, eNorm_pow, eNorm_eq_ofReal_abs]
    exact pow_lt_one₀ zero_le (ENNReal.ofReal_lt_one.2 hu) two_ne_zero
  have h := (one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero (1 / 2)).hasSum hmem
  simp only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, choose_half, zero_add,
    ← pow_mul, ← sqrt_eq_rpow] at h
  simpa [evenSeries] using h.tsum_eq

/-- The arcsine series `∑ C(2 k, k) / 2 ^ (2 k) * u ^ (2 k + 1) / (2 k + 1) = arcsin u` for
`|u| < 1`. -/
private theorem oddSeries_centralCoeff_one {u : ℝ} (hu : |u| < 1) :
    oddSeries centralCoeff 1 u = arcsin u := by
  have h1 (v : ℝ) (hv : v ∈ Ioo (-1) 1) :
      HasDerivAt (oddSeries centralCoeff 1) (1 / √(1 - v ^ 2)) v :=
    evenSeries_centralCoeff_zero (abs_lt.2 hv) ▸
      hasDerivAt_oddSeries abs_centralCoeff_le_one 0 (abs_lt.2 hv)
  have h2 (v : ℝ) (hv : v ∈ Ioo (-1) 1) : HasDerivAt arcsin (1 / √(1 - v ^ 2)) v :=
    hasDerivAt_arcsin hv.1.ne' hv.2.ne
  exact isOpen_Ioo.eqOn_of_deriv_eq isPreconnected_Ioo
    (fun v hv => (h1 v hv).differentiableAt.differentiableWithinAt)
    (fun v hv => (h2 v hv).differentiableAt.differentiableWithinAt)
    (fun v hv => (h1 v hv).deriv.trans (h2 v hv).deriv.symm) (x := 0) (by simp)
    (by simp [oddSeries_zero]) (abs_lt.1 hu)

private theorem abs_neg_one_pow_le_one (k : ℕ) : |(-1 : ℝ) ^ k| ≤ 1 := (abs_neg_one_pow k).le

/-- The arctangent series `∑ (-1) ^ k * u ^ (2 k + 1) / (2 k + 1) = arctan u` for `|u| < 1`. -/
private theorem oddSeries_neg_one_pow_one {u : ℝ} (hu : |u| < 1) :
    oddSeries (fun k => (-1) ^ k) 1 u = arctan u := by
  simpa [oddSeries] using (hasSum_arctan (x := u) hu).tsum_eq

/-! ### The series in `sin θ` -/

/-- The series `S (sin θ) = ∑ C(2 k, k) sin θ ^ (2 k + 1) / (2 ^ (2 k) (2 k + 1) ^ 2)`. -/
private def sinSeries (θ : ℝ) : ℝ := oddSeries centralCoeff 2 (sin θ)

private theorem sinSeries_zero : sinSeries 0 = 0 := by simp [sinSeries, oddSeries_zero]

private theorem continuous_sinSeries : Continuous sinSeries :=
  (continuousOn_oddSeries abs_centralCoeff_le_one).comp_continuous continuous_sin sin_mem_Icc

/-- For `0 < θ < π / 2`, the derivative of `sinSeries` at `θ` is `θ cot θ`. -/
private theorem hasDerivAt_sinSeries {θ : ℝ} (h0 : 0 < θ) (h1 : θ < π / 2) :
    HasDerivAt sinSeries (θ * (cos θ / sin θ)) θ := by
  have hpos := sin_pos_of_pos_of_lt_pi h0 (by linarith)
  have hlt : |sin θ| < 1 := by
    rw [abs_of_pos hpos, ← sin_pi_div_two]
    exact sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) le_rfl h1
  refine ((hasDerivAt_oddSeries abs_centralCoeff_le_one 1 hlt).comp θ
    (hasDerivAt_sin θ)).congr_deriv ?_
  rw [evenSeries_eq_div _ _ hpos.ne', oddSeries_centralCoeff_one hlt,
    arcsin_sin (by linarith) h1.le]
  ring

/-- The function `θ * log (sin θ)` is continuous on `[0, π / 2]`, where it equals
`θ * log θ + θ * log (sinc θ)`. -/
private theorem continuousOn_mul_log_sin :
    ContinuousOn (fun θ => θ * log (sin θ)) (Icc 0 (π / 2)) := by
  have hsinc : ∀ θ ∈ Icc 0 (π / 2), 0 < sinc θ := fun θ hθ =>
    sinc_pos (by rw [abs_of_nonneg hθ.1]; linarith [hθ.2, pi_pos])
  refine (continuous_mul_log.continuousOn.add (continuousOn_id.mul
    (continuous_sinc.continuousOn.log fun θ hθ => (hsinc θ hθ).ne'))).congr fun θ hθ => ?_
  rcases eq_or_ne θ 0 with rfl | h0
  · simp
  · simp only [Pi.add_apply, Pi.mul_apply, id]
    rw [← mul_add, ← log_mul h0 (hsinc θ hθ).ne', sinc_of_ne_zero h0, mul_div_cancel₀ _ h0]

/-- The value of `sinSeries` at `π / 2` is `π / 2 * log 2`. It is minus the integral of
`log (sin θ)` over `[0, π / 2]`, because `sinSeries θ - θ * log (sin θ)` has derivative
`-log (sin θ)` for `0 < θ < π / 2`. -/
private theorem sinSeries_pi_div_two : sinSeries (π / 2) = π / 2 * log 2 := by
  have hd : ∀ θ ∈ Ioo 0 (π / 2),
      HasDerivAt (sinSeries - fun θ => θ * log (sin θ)) (-log (sin θ)) θ := fun θ hθ => by
    have hs := sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, pi_pos])
    refine ((hasDerivAt_sinSeries hθ.1 hθ.2).sub
      ((hasDerivAt_id' θ).mul ((hasDerivAt_sin θ).log hs.ne'))).congr_deriv ?_
    ring
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le pi_div_two_pos.le
    (continuous_sinSeries.continuousOn.sub continuousOn_mul_log_sin) hd
    intervalIntegrable_log_sin.neg
  rw [intervalIntegral.integral_neg, integral_log_sin_zero_pi_div_two] at h
  simp only [Pi.sub_apply, sin_pi_div_two, log_one, mul_zero, sub_zero, sinSeries_zero,
    zero_mul] at h
  linarith

/-! ### The series in `tan x` -/

/-- The series `T (tan x) = ∑ (-1) ^ k tan x ^ (2 k + 1) / (2 k + 1) ^ 2`, or `0` if it is not
summable. -/
private def tanSeries (x : ℝ) : ℝ := oddSeries (fun k => (-1) ^ k) 2 (tan x)

private theorem abs_tan_lt_one {x : ℝ} (h0 : 0 ≤ x) (h1 : x < π / 4) : |tan x| < 1 := by
  rw [abs_of_nonneg (tan_nonneg_of_nonneg_of_le_pi_div_two h0 (by linarith [pi_pos])),
    ← tan_pi_div_four]
  exact tan_lt_tan_of_nonneg_of_lt_pi_div_two h0 (by linarith [pi_pos]) h1

private theorem abs_tan_le_one {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ π / 4) : |tan x| ≤ 1 := by
  rcases h1.eq_or_lt with rfl | h1
  · simp
  · exact (abs_tan_lt_one h0 h1).le

private theorem cos_pos_of_le_pi_div_four {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ π / 4) : 0 < cos x :=
  cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [pi_pos]⟩

private theorem continuousOn_tanSeries : ContinuousOn tanSeries (Icc 0 (π / 4)) :=
  (continuousOn_oddSeries abs_neg_one_pow_le_one).comp
    (continuousOn_tan.mono fun _ hx => (cos_pos_of_le_pi_div_four hx.1 hx.2).ne')
    fun _ hx => abs_le.1 (abs_tan_le_one hx.1 hx.2)

/-- For `0 < x < π / 4`, the derivative of `tanSeries` at `x` is `x / (sin x cos x)`. -/
private theorem hasDerivAt_tanSeries {x : ℝ} (h0 : 0 < x) (h1 : x < π / 4) :
    HasDerivAt tanSeries (x / (sin x * cos x)) x := by
  have hsin := sin_pos_of_pos_of_lt_pi h0 (by linarith [pi_pos])
  have hcos := cos_pos_of_le_pi_div_four h0.le h1.le
  have hlt := abs_tan_lt_one h0.le h1
  refine ((hasDerivAt_oddSeries abs_neg_one_pow_le_one 1 hlt).comp x
    (hasDerivAt_tan hcos.ne')).congr_deriv ?_
  rw [evenSeries_eq_div _ _ (tan_pos_of_pos_of_lt_pi_div_two h0 (by linarith)).ne',
    oddSeries_neg_one_pow_one hlt, arctan_tan (by linarith) (by linarith), tan_eq_sin_div_cos]
  field_simp

/-! ### The identity -/

/-- The difference of the two sides of the identity, where `sinSeries (π / 2 - x)` is the series in
`cos x`. -/
private def gap (x : ℝ) : ℝ :=
  sinSeries (π / 2 - x) + sinSeries x - (π / 2 * log (2 * cos x) + tanSeries x)

private theorem continuousOn_gap : ContinuousOn gap (Icc 0 (π / 4)) := by
  have hlog : ContinuousOn (fun x => log (2 * cos x)) (Icc 0 (π / 4)) :=
    .log (by fun_prop) fun x hx => (mul_pos two_pos (cos_pos_of_le_pi_div_four hx.1 hx.2)).ne'
  exact ((continuous_sinSeries.comp (continuous_const.sub continuous_id)).add
    continuous_sinSeries).continuousOn.sub
      ((continuousOn_const.mul hlog).add continuousOn_tanSeries)

private theorem hasDerivAt_gap {x : ℝ} (h0 : 0 < x) (h1 : x < π / 4) : HasDerivAt gap 0 x := by
  have hsin := sin_pos_of_pos_of_lt_pi h0 (by linarith [pi_pos])
  have hcos := cos_pos_of_le_pi_div_four h0.le h1.le
  have h2 := (hasDerivAt_sinSeries (θ := π / 2 - x) (by linarith) (by linarith)).comp x
    ((hasDerivAt_id' x).const_sub (π / 2))
  have h3 := (((hasDerivAt_cos x).const_mul 2).log (by positivity)).const_mul (π / 2)
  refine ((h2.add (hasDerivAt_sinSeries h0 (by linarith))).sub
    (h3.add (hasDerivAt_tanSeries h0 h1))).congr_deriv ?_
  rw [cos_pi_div_two_sub, sin_pi_div_two_sub]
  field_simp
  linear_combination 2 * x * sin_sq_add_cos_sq x

/-- The identity for `0 ≤ x ≤ π / 4`. -/
private theorem sinSeries_add_sinSeries {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ π / 4) :
    sinSeries (π / 2 - x) + sinSeries x = π / 2 * log (2 * cos x) + tanSeries x := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f := gap) (f' := fun _ => 0) h0
    (continuousOn_gap.mono (Icc_subset_Icc_right h1))
    (fun y hy => hasDerivAt_gap hy.1 (hy.2.trans_le h1)) intervalIntegrable_const
  have h2 : gap 0 = 0 := by
    simp [gap, sinSeries_pi_div_two, sinSeries_zero, tanSeries, oddSeries_zero]
  rw [intervalIntegral.integral_zero, h2, sub_zero] at h
  exact sub_eq_zero.1 h.symm

end Proof

/-- **The central binomial series in $\cos x$ plus that in $\sin x$.** Let $x$ be a real number
with $0 \le x \le \pi/4$. Then $2\cos x > 0$, the series
$C(x) = \sum_{k=0}^{\infty} \binom{2k}{k} \frac{\cos^{2k+1} x + \sin^{2k+1} x}
{2^{2k} (2k+1)^2}$ and $T(x) = \sum_{k=0}^{\infty} (-1)^k \frac{\tan^{2k+1} x}{(2k+1)^2}$ are
both summable, and $C(x) = \frac{\pi}{2} \log(2\cos x) + T(x)$.

Source: Bruce C. Berndt, Ramanujan's Notebooks, Part I, Chapter 9.
-/
theorem ramanujan_part1_ch9_entry19_catalangf (x : ℝ)
    (hx0 : 0 ≤ x) (hx : x ≤ Real.pi / 4) :
    0 < 2 * Real.cos x ∧
      Summable (chapter9Entry19CentralTerm x) ∧
      Summable (chapter9Entry19TanTerm x) ∧
      (∑' k : ℕ, chapter9Entry19CentralTerm x k) =
        Real.pi / 2 * Real.log (2 * Real.cos x) +
          ∑' k : ℕ, chapter9Entry19TanTerm x k := by
  have h : HasSum (chapter9Entry19CentralTerm x) (sinSeries (Real.pi / 2 - x) + sinSeries x) := by
    rw [sinSeries, sinSeries, Real.sin_pi_div_two_sub]
    refine ((summable_oddTerm abs_centralCoeff_le_one (Real.abs_cos_le_one x)).hasSum.add
      (summable_oddTerm abs_centralCoeff_le_one (Real.abs_sin_le_one x)).hasSum).congr_fun
        fun k => ?_
    unfold chapter9Entry19CentralTerm centralCoeff
    field_simp
  exact ⟨mul_pos two_pos (cos_pos_of_le_pi_div_four hx0 hx), h.summable,
    summable_oddTerm abs_neg_one_pow_le_one (abs_tan_le_one hx0 hx),
    h.tsum_eq.trans (sinSeries_add_sinSeries hx0 hx)⟩

end
end Entry19Catalangf
end MathlibExt.Analysis.Ramanujan.Part1Ch9
end
