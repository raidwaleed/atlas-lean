/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.NumberTheory.Bernoulli
public import Mathlib.NumberTheory.Harmonic.Defs
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.Order.Filter.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Topology.Basic
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathlibExt.Analysis.SpecialFunctions.Trigonometric.TanBounds

@[expose] public section

section
/-!
# Ramanujan's Notebooks, Part I, Chapter 9

Statements of entries from B. C. Berndt, *Ramanujan's Notebooks, Part I*
(Springer, 1985), with proofs.

The proof of Entry 32 integrates one function in two ways. Let `t` be real with `|t| < 1` and let
`s = 2 * t / (1 + t ^ 2)`. For real `θ`, the imaginary part of `Complex.arctan (t * exp (θ * I))` is
the sum over `k` of `(-1) ^ k * t ^ (2 * k + 1) * sin ((2 * k + 1) * θ) / (2 * k + 1)`, and also the
sum over `k` of `(s * sin θ) ^ (2 * k + 1) / (2 * (2 * k + 1))`. Integrating both series over
`[0, π]` gives the identity with `t` for `tan x` and `s` for `sin (2 * x)`, and continuity extends
it to `|t| ≤ 1`.
-/

namespace MathlibExt.Analysis.Ramanujan.Part1Ch9

namespace Entry32Lambertdivisor

open scoped Nat Real BigOperators Interval Polynomial ContDiff
open Asymptotics Filter Finset Complex Topology MeasureTheory

noncomputable section

def chapter9Entry19TanTerm (x : ℝ) (k : ℕ) : ℝ :=
  (-1 : ℝ) ^ k * Real.tan x ^ (2 * k + 1) /
    (((2 * k + 1 : ℕ) : ℝ) ^ 2)

def chapter9Entry32LeftTerm (x : ℝ) (k : ℕ) : ℝ :=
  (2 : ℝ) ^ (2 * k) * (k.factorial : ℝ) ^ 2 *
      Real.sin (2 * x) ^ (2 * k + 1) /
    (((2 * k).factorial : ℝ) * (((2 * k + 1 : ℕ) : ℝ) ^ 2))

/-- The coefficient of `sin (2 * x) ^ (2 * k + 1)` in `chapter9Entry32LeftTerm x k`, written as the
integral of `sin ^ (2 * k + 1)` over `[0, π]` divided by `2 * (2 * k + 1)`; see `leftTerm_eq`. -/
private def leftCoeff (k : ℕ) : ℝ := (∫ θ in 0..π, Real.sin θ ^ (2 * k + 1)) / (2 * k + 1) / 2

private lemma integral_sin_pow_succ (k : ℕ) : ∫ θ in 0..π, Real.sin θ ^ (2 * (k + 1) + 1) =
    (2 * k + 2) / (2 * k + 3) * ∫ θ in 0..π, Real.sin θ ^ (2 * k + 1) := by
  rw [integral_sin_pow_odd, integral_sin_pow_odd, prod_range_succ]
  ring

private lemma leftTerm_eq (x : ℝ) : chapter9Entry32LeftTerm x =
    fun k : ℕ => leftCoeff k * Real.sin (2 * x) ^ (2 * k + 1) := by
  have h (k : ℕ) : ∫ θ in 0..π, Real.sin θ ^ (2 * k + 1) =
      2 * 2 ^ (2 * k) * (k.factorial : ℝ) ^ 2 / ((2 * k).factorial * (2 * k + 1)) := by
    induction k with
    | zero => norm_num
    | succ k ih =>
      rw [integral_sin_pow_succ, ih, show 2 * (k + 1) = 2 * k + 1 + 1 by ring]
      simp only [Nat.factorial_succ]
      push_cast
      field_simp
      ring
  funext k
  unfold chapter9Entry32LeftTerm
  rw [leftCoeff, h]
  push_cast
  field_simp

private lemma tanTerm_eq (x : ℝ) : chapter9Entry19TanTerm x =
    fun k : ℕ => (-1) ^ k / (2 * k + 1) ^ 2 * Real.tan x ^ (2 * k + 1) := by
  funext k
  unfold chapter9Entry19TanTerm
  push_cast
  ring

/-- The coefficients `leftCoeff k` are summable: each is at most three times the decrease of the
integral of `sin ^ (2 * k + 1)` over `[0, π]` from `k` to `k + 1`. -/
private lemma summable_leftCoeff : Summable leftCoeff := by
  let w (k : ℕ) : ℝ := ∫ θ in 0..π, Real.sin θ ^ (2 * k + 1)
  have h0 (k : ℕ) : 0 ≤ w k := (integral_sin_pow_pos _).le
  have h : Summable fun k => w k - w (k + 1) :=
    summable_of_sum_range_le (fun k => sub_nonneg.2 (integral_sin_pow_antitone (by omega)))
      fun n => (sum_range_sub' w n).trans_le (sub_le_self _ (h0 n))
  refine .of_nonneg_of_le (fun k => div_nonneg (div_nonneg (h0 k) (by positivity)) zero_le_two)
    (fun k => ?_) (h.mul_left 3)
  change w k / (2 * k + 1) / 2 ≤ 3 * (w k - w (k + 1))
  rw [show w (k + 1) = (2 * k + 2) / (2 * k + 3) * w k from integral_sin_pow_succ k]
  field_simp
  linarith [h0 k, mul_nonneg (h0 k) k.cast_nonneg]

private lemma summable_inv_sq : Summable fun k : ℕ => (-1 : ℝ) ^ k / (2 * k + 1) ^ 2 :=
  .of_norm <| ((Real.summable_one_div_nat_pow.2 one_lt_two).comp_injective
    (i := fun k : ℕ => 2 * k + 1) fun a b h => by simpa using h).congr fun k => by simp

/-- If `a` is summable, then `∑ a k * s ^ (2 * k + 1)` is summable for `|s| ≤ 1`, and its sum is
continuous in `s` on `[-1, 1]`. -/
private lemma odd_series {a : ℕ → ℝ} (ha : Summable a) :
    (∀ s : ℝ, |s| ≤ 1 → Summable fun k => a k * s ^ (2 * k + 1)) ∧
      ContinuousOn (fun s => ∑' k, a k * s ^ (2 * k + 1)) (Set.Icc (-1) 1) := by
  have h (k : ℕ) (s : ℝ) (hs : |s| ≤ 1) : ‖a k * s ^ (2 * k + 1)‖ ≤ ‖a k‖ := by
    rw [norm_mul, norm_pow]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hs)
  exact ⟨fun s hs => .of_norm_bounded ha.norm fun k => h k s hs,
    continuousOn_tsum (fun k => by fun_prop) ha.norm fun k s hs => h k s (abs_le.2 hs)⟩

/-- If `c` is summable, every `g k` is continuous with `|g k θ| ≤ 1` for every real `θ`, and
`∑ c k * g k θ` has the sum `f θ` for every real `θ`, then this series may be integrated over
`[0, π]` term by term. -/
private lemma hasSum_integral {c : ℕ → ℝ} {g : ℕ → ℝ → ℝ} {f : ℝ → ℝ} (hc : Summable c)
    (hg : ∀ k, Continuous (g k)) (hg1 : ∀ k θ, |g k θ| ≤ 1)
    (h : ∀ θ, HasSum (fun k => c k * g k θ) (f θ)) :
    HasSum (fun k => c k * ∫ θ in 0..π, g k θ) (∫ θ in 0..π, f θ) := by
  simp_rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.hasSum_integral_of_dominated_convergence (fun k _ => ‖c k‖)
    (fun k => (continuous_const.mul (hg k)).aestronglyMeasurable)
    (fun k => .of_forall fun θ _ => ?_) (.of_forall fun _ _ => hc.norm) intervalIntegrable_const
    (.of_forall fun θ _ => h θ)
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (hg1 k θ)

private lemma integral_sin_odd_mul (k : ℕ) :
    ∫ θ in 0..π, Real.sin ((2 * k + 1) * θ) = 2 / (2 * k + 1) := by
  rw [intervalIntegral.integral_comp_mul_left _ (by positivity), integral_sin, mul_zero,
    Real.cos_zero, show (2 * k + 1) * π = k * (2 * π) + π by ring, Real.cos_nat_mul_two_pi_add_pi,
    smul_eq_mul]
  ring

/-- If `‖z‖ < 1` and `q = 2 * z.im / (1 + ‖z‖ ^ 2)`, then the imaginary part of `Complex.arctan z`
is the sum over `k` of `q ^ (2 * k + 1) / (2 * (2 * k + 1))`; both are
`(log (1 + q) - log (1 - q)) / 4`. -/
private lemma hasSum_arctan_im {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun k : ℕ => (2 * z.im / (1 + ‖z‖ ^ 2)) ^ (2 * k + 1) / (2 * k + 1) / 2)
      (Complex.arctan z).im := by
  generalize hq : 2 * z.im / (1 + ‖z‖ ^ 2) = q
  rw [div_eq_iff (by positivity)] at hq
  have hy := abs_le.1 (abs_im_le_norm z)
  have hq1 : |q| < 1 := abs_lt.2 ⟨by nlinarith, by nlinarith⟩
  have hq2 := abs_lt.1 hq1
  have h0 : 1 - z * I ≠ 0 := sub_ne_zero.2 fun h => hz.ne (by simpa using congrArg norm h.symm)
  have h : ‖(1 + z * I) / (1 - z * I)‖ ^ 2 = (1 - q) / (1 + q) := by
    rw [Complex.sq_norm, normSq_apply] at hq
    rw [norm_div, div_pow, Complex.sq_norm, Complex.sq_norm,
      div_eq_div_iff (normSq_pos.2 h0).ne' (by linarith), normSq_apply, normSq_apply]
    simp
    linear_combination -2 * hq
  convert (Real.hasSum_log_sub_log_of_abs_lt_one hq1).div_const 4 using 1
  · ext k
    ring
  · have h' := congrArg Real.log h
    rw [Real.log_pow, Real.log_div (by linarith) (by linarith)] at h'
    simp [Complex.arctan, log_re] at h' ⊢
    linarith

/-- For `|t| < 1`, both sides are the integral over `[0, π]` of the imaginary part of
`Complex.arctan (t * exp (θ * I))`, expanded in powers of `2 * t / (1 + t ^ 2) * sin θ` on the left
and of `t * exp (θ * I)` on the right. -/
private lemma tsum_leftCoeff_eq_of_lt {t : ℝ} (ht : |t| < 1) :
    ∑' k : ℕ, leftCoeff k * (2 * t / (1 + t ^ 2)) ^ (2 * k + 1) =
      2 * ∑' k : ℕ, (-1 : ℝ) ^ k / (2 * k + 1) ^ 2 * t ^ (2 * k + 1) := by
  have hz (θ : ℝ) : ‖(t * Complex.exp (θ * I) : ℂ)‖ = |t| := by simp
  have h1 (θ : ℝ) : HasSum (fun k : ℕ => (2 * t / (1 + t ^ 2)) ^ (2 * k + 1) / (2 * k + 1) / 2 *
      Real.sin θ ^ (2 * k + 1)) (Complex.arctan (t * Complex.exp (θ * I))).im := by
    refine (hasSum_arctan_im ((hz θ).trans_lt ht)).congr_fun fun k => ?_
    rw [hz, sq_abs, im_ofReal_mul, exp_ofReal_mul_I_im]
    ring
  have h2 (θ : ℝ) : HasSum (fun k : ℕ => (-1) ^ k * t ^ (2 * k + 1) / (2 * k + 1 : ℕ) *
      Real.sin ((2 * k + 1) * θ)) (Complex.arctan (t * Complex.exp (θ * I))).im := by
    refine (Complex.hasSum_im (Complex.hasSum_arctan ((hz θ).trans_lt ht))).congr_fun fun k => ?_
    rw [← exp_ofReal_mul_I_im, ← im_ofReal_mul, mul_pow, ← Complex.exp_nat_mul]
    push_cast
    ring_nf
  -- `h1` at `θ = π / 2` shows that its coefficients are summable.
  have h3 := hasSum_integral (by simpa using (h1 (π / 2)).summable) (fun k => by fun_prop)
    (fun k θ => (abs_pow _ _).trans_le (pow_le_one₀ (abs_nonneg _) (Real.abs_sin_le_one θ))) h1
  have h4 := hasSum_integral (Real.hasSum_arctan ht).summable (fun k => by fun_prop)
    (fun k θ => Real.abs_sin_le_one _) h2
  rw [← tsum_mul_left]
  refine (tsum_congr fun k => ?_).trans ((h3.tsum_eq.trans h4.tsum_eq.symm).trans
    (tsum_congr fun k => ?_))
  · rw [leftCoeff]
    ring
  · rw [integral_sin_odd_mul]
    push_cast
    field_simp

/-- The identity of `tsum_leftCoeff_eq_of_lt` for `|t| ≤ 1`: both sides are continuous in `t` on
`[-1, 1]`. -/
private lemma tsum_leftCoeff_eq {t : ℝ} (ht : |t| ≤ 1) :
    ∑' k : ℕ, leftCoeff k * (2 * t / (1 + t ^ 2)) ^ (2 * k + 1) =
      2 * ∑' k : ℕ, (-1 : ℝ) ^ k / (2 * k + 1) ^ 2 * t ^ (2 * k + 1) := by
  refine Set.EqOn.of_subset_closure (s := Set.Ioo (-1) 1)
    (fun t ht => tsum_leftCoeff_eq_of_lt (abs_lt.2 ht))
    ((odd_series summable_leftCoeff).2.comp (f := fun t => 2 * t / (1 + t ^ 2)) ?_ fun t _ => ?_)
    ((odd_series summable_inv_sq).2.const_mul 2) Set.Ioo_subset_Icc_self
    (closure_Ioo (by norm_num)).ge (abs_le.1 ht)
  · fun_prop (disch := intros; positivity)
  · have hp : 0 < 1 + t ^ 2 := by positivity
    exact ⟨by rw [le_div_iff₀ hp]; nlinarith [sq_nonneg (t + 1)],
      by rw [div_le_iff₀ hp]; nlinarith [sq_nonneg (t - 1)]⟩

/-- **Ramanujan's sine series in odd powers of the tangent (Entry 32).** Let $x$ be real with
$|x| \le \pi/4$. Then $\cos x > 0$, the series
$\sum_{k \ge 0} \frac{2^{2k} (k!)^2}{(2k)!\,(2k+1)^2} \sin^{2k+1}(2x)$ and
$\sum_{k \ge 0} \frac{(-1)^k \tan^{2k+1} x}{(2k+1)^2}$ converge absolutely, and the first sum
equals twice the second.

Source: Bruce C. Berndt, Ramanujan's Notebooks, Part I, Chapter 9.
-/
theorem ramanujan_part1_ch9_entry32_lambertdivisor (x : ℝ) (hx : |x| ≤ Real.pi / 4) :
    0 < Real.cos x ∧
      Summable (chapter9Entry32LeftTerm x) ∧
      Summable (chapter9Entry19TanTerm x) ∧
      (∑' k : ℕ, chapter9Entry32LeftTerm x k) =
        2 * ∑' k : ℕ, chapter9Entry19TanTerm x k := by
  have ht := Real.abs_tan_le_one_of_abs_le_pi_div_four hx
  rw [leftTerm_eq, tanTerm_eq]
  refine ⟨Real.cos_pos_of_mem_Ioo (abs_lt.1 (hx.trans_lt (by linarith [Real.pi_pos]))),
    (odd_series summable_leftCoeff).1 _ (Real.abs_sin_le_one _),
    (odd_series summable_inv_sq).1 _ ht, ?_⟩
  rw [← tsum_leftCoeff_eq ht, Real.sin_eq_two_mul_tan_half_div_one_add_tan_half_sq (2 * x),
    mul_div_cancel_left₀ x two_ne_zero]

end
end Entry32Lambertdivisor
end MathlibExt.Analysis.Ramanujan.Part1Ch9
end
