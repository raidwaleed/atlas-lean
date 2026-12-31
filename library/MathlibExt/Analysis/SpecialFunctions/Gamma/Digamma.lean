/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.PSeries

public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Series and analyticity facts for Gamma and digamma

For `x > 0`, the digamma series `∑ (1/(j+1) - 1/(x+j+1))` sums to `ψ(x+1) + γ`, where
`ψ = (log ∘ Gamma)'`, and for `y > 0` its termwise derivative at `y` gives the trigamma series
`ψ'(y+1) = ∑ 1/(y+j+1)²`. The sum comes from comparing `ψ` with `log`: `log ∘ Gamma` is convex on
`(0, ∞)`, so `ψ(x) ≤ log x ≤ ψ(x+1)` for `x > 0`, as in Mathlib's proof of `Real.deriv_Gamma_nat`.

The file also proves that `Complex.Gamma` and `Complex.digamma` are analytic away from the
nonpositive integers, that the complex derivative of `Gamma` restricts to the real one on
`(0, ∞)`, that `∑ 1/(z+k+1)²` converges absolutely for every complex `z` (a term whose denominator
vanishes is read as `0`), and that for `1 < s.re` the complex digamma function satisfies
the expansion `ψ(s) + γ = ∑ j, (1/(j+1) - 1/(j+s))` (as a `HasSum` statement). Finally it
evaluates the trigamma function `ψ'` at `1/2` and `1` and proves `ψ'(z + 1) = ψ'(z) - 1/z²` for
`0 < z.re`. On the positive reals it writes `Complex.digamma` as `Γ'/Γ` and proves
`ψ(x + 1) = ψ(x) + 1/x`.
-/

@[expose] public section

open scoped Real
open Filter Finset Topology

noncomputable section

namespace Real

/-- **Summability of the Basel series.** The series of real numbers
$\sum_{j \ge 0} \frac{1}{(j+1)^2}$ is summable. -/
theorem summable_one_div_add_nat_succ_sq : Summable (fun j : ℕ => 1 / ((j : ℝ) + 1) ^ 2) := by
  simpa using (summable_pow_div_add (1 : ℝ) 2 1 one_lt_two).of_norm

section RCLike

variable {𝕜 : Type*} [RCLike 𝕜] {z : 𝕜}

/-- For `z` real or complex with `0 ≤ re z` and `j : ℕ`, `j + 1 ≤ ‖z + j + 1‖`. -/
private lemma add_one_le_norm (hz : 0 ≤ RCLike.re z) (j : ℕ) : (j : ℝ) + 1 ≤ ‖z + j + 1‖ := by
  refine le_trans ?_ (RCLike.re_le_norm _)
  simpa [add_assoc] using hz

/-- For `z` real or complex with `0 ≤ re z` and `j : ℕ`, `z + j + 1 ≠ 0`. -/
private lemma add_add_one_ne_zero (hz : 0 ≤ RCLike.re z) (j : ℕ) : z + j + 1 ≠ 0 :=
  norm_pos_iff.1 (j.cast_add_one_pos.trans_le (add_one_le_norm hz j))

/-- For `z` real or complex with `0 ≤ re z`, the series `∑ (1 / (j + 1) - 1 / (z + j + 1))` over
`j : ℕ` is summable. -/
private lemma summable_one_div_sub (hz : 0 ≤ RCLike.re z) :
    Summable fun j : ℕ => 1 / ((j : 𝕜) + 1) - 1 / (z + j + 1) := by
  refine .of_norm_bounded (summable_one_div_add_nat_succ_sq.mul_left ‖z‖) fun j => ?_
  have h1 : (j : ℝ) + 1 ≤ ‖(j : 𝕜) + 1‖ := by simpa using add_one_le_norm (z := (0 : 𝕜)) (by simp) j
  have h2 := add_one_le_norm hz j
  rw [div_sub_div _ _ j.cast_add_one_ne_zero (add_add_one_ne_zero hz j),
    show 1 * (z + j + 1) - (j + 1) * 1 = z by ring, norm_div, norm_mul, mul_one_div, sq]
  gcongr

/-- For `z` real or complex with `0 < re z`, the function
`w ↦ ∑ (1 / (j + 1) - 1 / (w + j + 1))` has derivative `∑ 1 / (z + j + 1) ^ 2` at `z`, both sums
over `j : ℕ`. -/
private lemma hasDerivAt_tsum_one_div_sub (hz : 0 < RCLike.re z) :
    HasDerivAt (fun w : 𝕜 => ∑' j : ℕ, (1 / ((j : 𝕜) + 1) - 1 / (w + j + 1)))
      (∑' j : ℕ, 1 / (z + j + 1) ^ 2) z := by
  refine hasDerivAt_tsum_of_isPreconnected (t := {w : 𝕜 | 0 < RCLike.re w})
    (g' := fun (j : ℕ) (w : 𝕜) => 1 / (w + j + 1) ^ 2) summable_one_div_add_nat_succ_sq
    (isOpen_lt continuous_const RCLike.continuous_re)
    ((convex_Ioi 0).linear_preimage RCLike.reLm).isPreconnected
    (fun j w hw => ?_) (fun j w hw => ?_) hz (summable_one_div_sub hz.le) hz
  · have h := (((hasDerivAt_id' w).add_const (j : 𝕜)).add_const 1).fun_inv
      (add_add_one_ne_zero hw.le j)
    simpa only [one_div, neg_div, neg_neg] using h.const_sub (1 / ((j : 𝕜) + 1))
  · rw [norm_div, norm_one, norm_pow]
    gcongr
    exact add_one_le_norm hw.le j

end RCLike

/-- For `x > 0`, the function `log ∘ Γ` has derivative `Γ'(x) / Γ(x)` at `x`. -/
private lemma hasDerivAt_log_Gamma {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t => Real.log (Real.Gamma t)) (deriv Real.Gamma x / Real.Gamma x) x :=
  (differentiableOn_Gamma_Ioi.hasDerivAt (Ioi_mem_nhds hx)).log (Gamma_pos_of_pos hx).ne'

/-- For `x > 0`, `log Γ(x + 1) = log Γ(x) + log x`. -/
private lemma log_Gamma_add_one {x : ℝ} (hx : 0 < x) :
    Real.log (Real.Gamma (x + 1)) = Real.log (Real.Gamma x) + Real.log x := by
  rw [Gamma_add_one hx.ne', log_mul hx.ne' (Gamma_pos_of_pos hx).ne', add_comm]

/-- For `x > 0`, the derivative of `log ∘ Γ` at `x + 1` is its derivative at `x` plus `1 / x`. -/
private lemma deriv_log_Gamma_add_one {x : ℝ} (hx : 0 < x) :
    deriv (fun t => Real.log (Real.Gamma t)) (x + 1) =
      deriv (fun t => Real.log (Real.Gamma t)) x + 1 / x := by
  rw [← deriv_comp_add_const, (hasDerivAt_log_Gamma hx).deriv, one_div]
  refine (((hasDerivAt_log_Gamma hx).add (hasDerivAt_log hx.ne')).congr_of_eventuallyEq ?_).deriv
  filter_upwards [Ioi_mem_nhds hx] with t ht using log_Gamma_add_one ht

/-- For `x > 0`, `log x` lies between the derivatives of `log ∘ Γ` at `x` and at `x + 1`: it is the
slope of `log ∘ Γ` from `x` to `x + 1`, and `log ∘ Γ` is convex on `(0, ∞)`. -/
private lemma log_mem_Icc_deriv_log_Gamma {x : ℝ} (hx : 0 < x) :
    Real.log x ∈ Set.Icc (deriv (fun t => Real.log (Real.Gamma t)) x)
      (deriv (fun t => Real.log (Real.Gamma t)) (x + 1)) := by
  have hx1 : 0 < x + 1 := by positivity
  have hs : slope (log ∘ Gamma) x (x + 1) = log x := by
    simp [slope_def_field, log_Gamma_add_one hx]
  rw [← hs, (hasDerivAt_log_Gamma hx).deriv, (hasDerivAt_log_Gamma hx1).deriv]
  exact ⟨convexOn_log_Gamma.le_slope_of_hasDerivAt hx hx1 (lt_add_one x) (hasDerivAt_log_Gamma hx),
    convexOn_log_Gamma.slope_le_of_hasDerivAt hx hx1 (lt_add_one x) (hasDerivAt_log_Gamma hx1)⟩

/-- **Digamma series on the positive reals.** For every real $x > 0$, the series
$\sum_{j=0}^{\infty} \left(\frac{1}{j+1} - \frac{1}{x+j+1}\right)$ has sum $\psi(x+1) + \gamma$,
where $\psi = (\log \Gamma)'$ with $\Gamma$ the real Gamma function, and $\gamma$ is the
Euler–Mascheroni constant. -/
theorem hasSum_digamma_series (x : ℝ) (hx : 0 < x) :
    HasSum (fun j : ℕ => 1 / ((j : ℝ) + 1) - 1 / (x + (j : ℝ) + 1))
      (deriv (fun t => Real.log (Real.Gamma t)) (x + 1)
        + Real.eulerMascheroniConstant) := by
  have hlog (y : ℝ) : Tendsto (fun N : ℕ => Real.log (N + y) - Real.log N) atTop (𝓝 0) :=
    (tendsto_log_comp_add_sub_log y).comp tendsto_natCast_atTop_atTop
  -- `ψ(N + x + 1) - log N` tends to `0`, since `log (N + x) ≤ ψ(N + x + 1) ≤ log (N + x + 1)`
  have hψ : Tendsto (fun N : ℕ => deriv (fun t => Real.log (Real.Gamma t)) (N + x + 1) -
      Real.log N) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le (hlog x) (hlog (x + 1))
      (fun N => sub_le_sub_right (log_mem_Icc_deriv_log_Gamma (by positivity)).2 _) fun N => ?_
    simpa only [add_assoc] using
      sub_le_sub_right (log_mem_Icc_deriv_log_Gamma (by positivity : 0 < N + x + 1)).1 _
  -- the first `N` terms sum to `ψ(x + 1) + (H_N - ψ(N + x + 1))`, where `H_N - log N` tends to `γ`
  rw [(summable_one_div_sub (𝕜 := ℝ) hx.le).hasSum_iff_tendsto_nat]
  have h := (tendsto_harmonic_sub_log.sub hψ).const_add
    (deriv (fun t => Real.log (Real.Gamma t)) (x + 1))
  rw [sub_zero] at h
  refine h.congr fun N => ?_
  rw [sub_sub_sub_cancel_right]
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ← ih, harmonic_succ]
    push_cast
    rw [add_right_comm (N : ℝ) 1 x, deriv_log_Gamma_add_one (by positivity : 0 < N + x + 1)]
    ring

/-- **Derivative of the digamma series.** For every real $y > 0$, the real function
$z \mapsto \sum_{j=0}^{\infty} \left(\frac{1}{j+1} - \frac{1}{z+j+1}\right)$ is differentiable
at $y$ with derivative $\sum_{j=0}^{\infty} \frac{1}{(y+j+1)^2}$. -/
theorem hasDerivAt_tsum_digamma_series (y : ℝ) (hy : 0 < y) :
    HasDerivAt (fun z => ∑' j : ℕ, (1 / ((j : ℝ) + 1) - 1 / (z + (j : ℝ) + 1)))
      (∑' j : ℕ, 1 / (y + (j : ℝ) + 1) ^ 2) y :=
  hasDerivAt_tsum_one_div_sub hy

/-- **Trigamma series.** For every real $y > 0$, the second derivative of $\log \Gamma$ at
$y + 1$ equals $\sum_{j=0}^{\infty} \frac{1}{(y + j + 1)^2}$, where $\Gamma$ is the real Gamma
function. -/
theorem deriv_deriv_log_Gamma_add_one (y : ℝ) (hy : 0 < y) :
    deriv (deriv (fun t => Real.log (Real.Gamma t))) (y + 1)
      = ∑' j : ℕ, 1 / (y + (j : ℝ) + 1) ^ 2 := by
  rw [← deriv_comp_add_const]
  refine (((hasDerivAt_tsum_digamma_series y hy).sub_const
    Real.eulerMascheroniConstant).congr_of_eventuallyEq ?_).deriv
  filter_upwards [Ioi_mem_nhds hy] with z hz
  rw [(hasSum_digamma_series z hz).tsum_eq, add_sub_cancel_right]

/-- **Logarithmic derivative of the real Gamma function.** For every real $u > 0$, the
derivative of $\log \Gamma$ at $u$ equals $\Gamma'(u) / \Gamma(u)$, where $\Gamma$ is the real
Gamma function. -/
theorem deriv_log_Gamma (u : ℝ) (hu : 0 < u) :
    deriv (fun t => Real.log (Real.Gamma t)) u
      = deriv Real.Gamma u / Real.Gamma u :=
  (hasDerivAt_log_Gamma hu).deriv

end Real

namespace Complex

/-- A complex number with positive real part is not a nonpositive integer. -/
private lemma ne_neg_natCast {z : ℂ} (hz : 0 < z.re) (m : ℕ) : z ≠ -(m : ℂ) :=
  fun h => hz.not_ge (by simp [h])

/-- **Analyticity of the Gamma function.** The complex Gamma function is analytic at every
$w \in \mathbb{C}$ that is not a nonpositive integer. -/
theorem analyticAt_Gamma (w : ℂ) (hw : ∀ m : ℕ, w ≠ -((m : ℕ) : ℂ)) :
    AnalyticAt ℂ Complex.Gamma w := by
  simpa [Pi.inv_def] using
    (differentiable_one_div_Gamma.analyticAt w).inv (inv_ne_zero (Complex.Gamma_ne_zero hw))

/-- **Analyticity of the digamma function.** The digamma function $\psi = \Gamma'/\Gamma$, where
$\Gamma$ is the complex Gamma function, is complex analytic at every $w \in \mathbb{C}$ that is
not a nonpositive integer. -/
theorem analyticAt_digamma (w : ℂ) (hw : ∀ m : ℕ, w ≠ -((m : ℕ) : ℂ)) :
    AnalyticAt ℂ Complex.digamma w := by
  have hG := analyticAt_Gamma w hw
  exact (AnalyticAt.deriv hG).div hG (Complex.Gamma_ne_zero hw)

/-- **Complex and real derivatives of Gamma agree on the positive reals.** For every real
$t > 0$, the derivative of the complex Gamma function at $t$ equals the derivative of the real
Gamma function at $t$. -/
theorem deriv_Gamma_ofReal (t : ℝ) (ht : 0 < t) :
    deriv Complex.Gamma (↑t) = ↑(deriv Real.Gamma t) := by
  have h := (differentiableAt_Gamma t (ne_neg_natCast (by simpa using ht))).hasDerivAt.comp_ofReal
  simp only [Complex.Gamma_ofReal] at h
  exact h.unique (Real.differentiableOn_Gamma_Ioi.hasDerivAt (Ioi_mem_nhds ht)).ofReal_comp

/-- **The digamma function at a positive real.** For every real $x > 0$, the complex digamma
function $\psi = \Gamma'/\Gamma$ at $x$ is the real number $\Gamma'(x)/\Gamma(x)$ formed with the
real Gamma function.

Source: derived here. -/
theorem digamma_ofReal_of_pos (x : ℝ) (hx : 0 < x) :
    Complex.digamma (x : ℂ) = ((deriv Real.Gamma x / Real.Gamma x : ℝ) : ℂ) := by
  rw [Complex.digamma_def, logDeriv_apply, deriv_Gamma_ofReal x hx, Complex.Gamma_ofReal,
    Complex.ofReal_div]

/-- **Digamma recurrence on the positive reals.** For every real $x > 0$, the real Gamma function
satisfies
$$
\frac{\Gamma'(x + 1)}{\Gamma(x + 1)} = \frac{\Gamma'(x)}{\Gamma(x)} + \frac{1}{x},
$$
that is, $\psi(x + 1) = \psi(x) + 1/x$ for the digamma function $\psi = \Gamma'/\Gamma$. This is the
real case of Mathlib's `Complex.digamma_apply_add_one`.

Source: [NIST, *Digital Library of Mathematical Functions* (§5.5(i), (5.5.2))][nistdlmf]. -/
theorem _root_.Real.deriv_Gamma_div_Gamma_add_one (x : ℝ) (hx : 0 < x) :
    deriv Real.Gamma (x + 1) / Real.Gamma (x + 1) =
      deriv Real.Gamma x / Real.Gamma x + 1 / x := by
  rw [← Real.deriv_log_Gamma x hx, ← Real.deriv_log_Gamma (x + 1) (by positivity)]
  exact Real.deriv_log_Gamma_add_one hx

/-- **Absolute convergence of the trigamma series.** For every complex number $z$, the series
$\sum_{k \ge 0} \frac{1}{(z + k + 1)^2}$ converges absolutely, that is, the series of absolute
values $\sum_{k \ge 0} \left|\frac{1}{(z + k + 1)^2}\right|$ is summable, where a term whose
denominator vanishes is read as $0$.

Because of this convention no hypothesis excluding the poles $z = -(k + 1)$ is needed. -/
theorem summable_norm_one_div_add_nat_succ_sq (z : ℂ) :
    Summable (fun k : ℕ => ‖(1 / (z + (k + 1 : ℕ)) ^ 2 : ℂ)‖) := by
  -- the terms from `N` on, where `0 ≤ re (z + N)`, are bounded by those of `∑ 1 / (k + 1) ^ 2`
  obtain ⟨N, hN⟩ := exists_nat_ge (-z.re)
  rw [← summable_nat_add_iff N]
  refine Real.summable_one_div_add_nat_succ_sq.of_nonneg_of_le (fun _ => norm_nonneg _) fun k => ?_
  rw [norm_div, norm_one, norm_pow]
  gcongr
  convert Real.add_one_le_norm (z := z + N) (by simpa using neg_le_iff_add_nonneg'.1 hN) k using 2
  push_cast
  ring

/-- **Terms of the complex digamma series.** For $j \in \mathbb{N}$ and $s \in \mathbb{C}$, the
$j$-th term of the complex digamma series at $s$ is $\frac{1}{j+1} - \frac{1}{j+s}$, where
$1/0$ is read as $0$. -/
def digammaSeriesTerm (j : ℕ) (s : ℂ) : ℂ :=
  1 / ((j : ℂ) + 1) - 1 / ((j : ℂ) + s)

/-- **Complex digamma series.** For $s \in \mathbb{C}$, the digamma series function at $s$ is
$\sum_{j=0}^{\infty} \left(\frac{1}{j+1} - \frac{1}{j+s}\right)$, the sum of the terms of the
complex digamma series at $s$.

The value is taken to be $0$ when the series is not summable, and a term with $j + s = 0$ uses
$1/0 = 0$. -/
def digammaSeriesFun (s : ℂ) : ℂ := ∑' j : ℕ, digammaSeriesTerm j s

/-- For `j : ℕ` and `s : ℂ`, the `j`-th term of the digamma series at `s` is
`1 / (j + 1) - 1 / (s - 1 + j + 1)`. -/
private lemma digammaSeriesTerm_eq_sub_one (j : ℕ) (s : ℂ) :
    digammaSeriesTerm j s = 1 / ((j : ℂ) + 1) - 1 / (s - 1 + j + 1) := by
  rw [digammaSeriesTerm, sub_add_eq_add_sub, sub_add_cancel, add_comm s]

/-- **Summability of the digamma series terms.** For every complex number $s$ with
$\operatorname{Re} s > 1$, the sequence of digamma series terms
$\frac{1}{j+1} - \frac{1}{j+s}$, for $j = 0, 1, 2, \dots$, is summable. -/
theorem summable_digammaSeriesTerm (s : ℂ) (hs : 1 < s.re) :
    Summable (fun j : ℕ => digammaSeriesTerm j s) := by
  simpa only [digammaSeriesTerm_eq_sub_one] using
    Real.summable_one_div_sub (z := s - 1) (by simpa using hs.le)

/-- For `s : ℂ` with `1 < re s`, the digamma series function is complex differentiable at `s`. -/
private lemma differentiableAt_digammaSeriesFun {s : ℂ} (hs : 1 < s.re) :
    DifferentiableAt ℂ digammaSeriesFun s := by
  have h := (Real.hasDerivAt_tsum_one_div_sub (z := s - 1) (by simpa using hs)).comp_sub_const s 1
  simp only [← digammaSeriesTerm_eq_sub_one] at h
  exact h.differentiableAt

/-- **Series expansion of the complex digamma function.** For every complex number $s$ with
$\operatorname{Re} s > 1$, the series
$\sum_{j=0}^{\infty} \left(\frac{1}{j+1} - \frac{1}{j+s}\right)$ of the terms of the complex
digamma series at $s$ has sum $\psi(s) + \gamma$, where $\psi = \Gamma'/\Gamma$ is the complex
digamma function, the logarithmic derivative of the complex Gamma function, and $\gamma$ is the
Euler–Mascheroni constant. -/
theorem hasSum_digamma_series (s : ℂ) (hs : 1 < s.re) :
    HasSum (fun j : ℕ => digammaSeriesTerm j s)
      (Complex.digamma s + (Real.eulerMascheroniConstant : ℂ)) := by
  -- identity theorem on `1 < re s`: both sides are analytic there and agree at the real points
  suffices h : Set.EqOn digammaSeriesFun
      (fun s => Complex.digamma s + (Real.eulerMascheroniConstant : ℂ)) {s | 1 < s.re} from
    (summable_digammaSeriesTerm s hs).hasSum_iff.2 (h hs)
  refine AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq (z₀ := ((2 : ℝ) : ℂ))
    (DifferentiableOn.analyticOnNhd (fun s hs =>
      (differentiableAt_digammaSeriesFun hs).differentiableWithinAt)
      (isOpen_lt continuous_const continuous_re))
    (fun s hs => (analyticAt_digamma s (ne_neg_natCast (one_pos.trans hs))).add analyticAt_const)
    (convex_halfSpace_re_gt 1).isPreconnected (by simp) ?_
  have ht : Tendsto Complex.ofReal (𝓝[≠] 2) (𝓝[≠] ((2 : ℝ) : ℂ)) :=
    continuous_ofReal.continuousWithinAt.tendsto_nhdsWithin fun t ht => ofReal_injective.ne ht
  refine ht.frequently (Eventually.frequently ?_)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds one_lt_two)] with t ht
  have h := hasSum_ofReal.2 (Real.hasSum_digamma_series (t - 1) (sub_pos.2 ht))
  rw [sub_add_cancel, Real.deriv_log_Gamma t (one_pos.trans ht), ofReal_add,
    ← digamma_ofReal_of_pos t (one_pos.trans ht)] at h
  refine (tsum_congr fun j => ?_).trans h.tsum_eq
  simp [digammaSeriesTerm_eq_sub_one]

/-- **Derivative of the digamma function in the right half-plane.** At every complex $z$ with
$\operatorname{Re} z > 0$, the digamma function $\psi$ has derivative $\psi'(z)$. -/
theorem hasDerivAt_digamma_of_re_pos (z : ℂ) (hz : 0 < z.re) :
    HasDerivAt Complex.digamma (deriv Complex.digamma z) z :=
  (Complex.analyticAt_digamma z (ne_neg_natCast hz)).differentiableAt.hasDerivAt

/-- **The trigamma function at one half.** The derivative of the digamma function $\psi$ at
$\tfrac12$ is $\psi'(\tfrac12) = \pi^2/2$, by differentiating the reflection formula
$\psi(1 - z) = \psi(z) + \pi \cot(\pi z)$ at $z = \tfrac12$. -/
theorem deriv_digamma_one_half :
    deriv Complex.digamma (1 / 2) = (Real.pi : ℂ) ^ 2 / 2 := by
  have hd := hasDerivAt_digamma_of_re_pos (1 / 2) (by norm_num)
  have hl := (hasDerivAt_digamma_of_re_pos (1 - (1 / 2 : ℂ)) (by norm_num)).comp (1 / 2)
    ((hasDerivAt_id' (1 / 2 : ℂ)).const_sub 1)
  have hc : HasDerivAt (fun z : ℂ => (Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * z))
      (-(Real.pi : ℂ) ^ 2) (1 / 2) := by
    have hi := (hasDerivAt_id' (1 / 2 : ℂ)).const_mul (Real.pi : ℂ)
    have he : (Real.pi : ℂ) * (1 / 2) = (Real.pi : ℂ) / 2 := by ring
    have hs : Complex.sin ((Real.pi : ℂ) * (1 / 2)) ≠ 0 := by
      rw [he, Complex.sin_pi_div_two]
      norm_num
    have h := (((Complex.hasDerivAt_cos _).comp _ hi).div
      ((Complex.hasDerivAt_sin _).comp _ hi) hs).const_mul (Real.pi : ℂ)
    convert h using 1
    · rfl
    · simp only [Function.comp_apply]
      rw [he, Complex.sin_pi_div_two, Complex.cos_pi_div_two]
      ring
  have heq : (fun z : ℂ => Complex.digamma (1 - z)) =ᶠ[𝓝 (1 / 2 : ℂ)]
      (fun z : ℂ => Complex.digamma z + (Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * z)) := by
    have hn : {z : ℂ | 0 < z.re ∧ z.re < 1} ∈ 𝓝 (1 / 2 : ℂ) :=
      ((isOpen_lt continuous_const Complex.continuous_re).inter
        (isOpen_lt Complex.continuous_re continuous_const)).mem_nhds (by norm_num)
    filter_upwards [hn] with z ⟨h0, h1⟩
    refine Complex.digamma_one_sub fun m he => ?_
    rw [he, Complex.intCast_re] at h0 h1
    norm_cast at h0 h1
    omega
  have he := (hl.congr_of_eventuallyEq heq.symm).unique (hd.add hc)
  norm_num at he
  linear_combination (-1 / 2 : ℂ) * he

/-- **The trigamma function at one.** The derivative of the digamma function $\psi$ at $1$ is
$\psi'(1) = \pi^2/6$, by differentiating the duplication formula
$\psi(2z) = \tfrac12 (\psi(z) + \psi(z + \tfrac12)) + \log 2$ at $z = \tfrac12$. -/
theorem deriv_digamma_one :
    deriv Complex.digamma 1 = (Real.pi : ℂ) ^ 2 / 6 := by
  have hhalf := hasDerivAt_digamma_of_re_pos (1 / 2) (by norm_num)
  have hone := hasDerivAt_digamma_of_re_pos ((1 / 2 : ℂ) + 1 / 2) (by norm_num)
  have hl := (hasDerivAt_digamma_of_re_pos (2 * (1 / 2 : ℂ)) (by norm_num)).comp (1 / 2)
    ((hasDerivAt_id' (1 / 2 : ℂ)).const_mul 2)
  have hr := ((hhalf.add
    (hone.comp (h := fun w : ℂ => w + 1 / 2) (1 / 2)
      ((hasDerivAt_id' (1 / 2 : ℂ)).add_const (1 / 2)))).const_mul
      (1 / 2 : ℂ)).add_const (Complex.log 2)
  have heq : (fun z : ℂ => Complex.digamma (2 * z)) =ᶠ[𝓝 (1 / 2 : ℂ)]
      (fun z : ℂ => (1 / 2) * (Complex.digamma z + Complex.digamma (z + 1 / 2)) +
        Complex.log 2) := by
    have hn : {z : ℂ | 0 < z.re} ∈ 𝓝 (1 / 2 : ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
    filter_upwards [hn] with z hz
    exact Complex.digamma_two_mul (ne_neg_natCast (by simpa using hz))
  have he := (hl.congr_of_eventuallyEq heq.symm).unique hr
  rw [deriv_digamma_one_half] at he
  norm_num at he
  linear_combination (2 / 3 : ℂ) * he

/-- **Recurrence for the trigamma function.** For every complex $z$ with $\operatorname{Re} z > 0$,
the derivative of the digamma function $\psi$ satisfies $\psi'(z + 1) = \psi'(z) - 1/z^2$. -/
theorem deriv_digamma_add_one (z : ℂ) (hz : 0 < z.re) :
    deriv Complex.digamma (z + 1) = deriv Complex.digamma z - 1 / z ^ 2 := by
  have hz0 : z ≠ 0 := by simpa using ne_neg_natCast hz 0
  have hl := (hasDerivAt_digamma_of_re_pos (z + 1)
    (by simpa using (by linarith : 0 < z.re + 1))).comp z
    ((hasDerivAt_id' z).add_const 1)
  have hr := (hasDerivAt_digamma_of_re_pos z hz).add ((hasDerivAt_id' z).inv hz0)
  have heq : (fun w : ℂ => Complex.digamma (w + 1)) =ᶠ[𝓝 z]
      (fun w : ℂ => Complex.digamma w + w⁻¹) := by
    have hn : {w : ℂ | 0 < w.re} ∈ 𝓝 z :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hz
    filter_upwards [hn] with w hw
    exact Complex.digamma_apply_add_one w (ne_neg_natCast hw)
  simpa only [mul_one, sub_eq_add_neg, neg_div, one_div] using
    hl.unique (hr.congr_of_eventuallyEq heq)

end Complex

end
