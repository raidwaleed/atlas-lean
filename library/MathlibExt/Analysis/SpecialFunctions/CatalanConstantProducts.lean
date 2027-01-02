/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

/-
Authors: Adam Kiezun, Muse Spark 1.3, Codex
-/

public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

@[expose] public section

section

namespace MetaMathlibExt

/-! # Infinite product formulas for Catalan's constant
-/

open Filter Topology MeasureTheory Set

/-- The term `u ^ 2 / (4 * (n + 1) ^ 2 - u ^ 2)` of the alternating series in `hasSum_cscTerm`. -/
private noncomputable def cscTerm (u : ℝ) (n : ℕ) : ℝ := u ^ 2 / (4 * (n + 1) ^ 2 - u ^ 2)

/-- If `0 ≤ u ≤ 1`, then the denominator of `cscTerm u n` is positive. -/
private lemma cscTerm_den_pos {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (n : ℕ) :
    0 < 4 * ((n : ℝ) + 1) ^ 2 - u ^ 2 := by
  nlinarith [hu.1, hu.2, n.cast_nonneg (α := ℝ)]

private lemma intervalIntegrable_cscTerm (n : ℕ) :
    IntervalIntegrable (cscTerm · n) volume 0 1 :=
  ContinuousOn.intervalIntegrable_of_Icc zero_le_one
    (ContinuousOn.div (by fun_prop) (by fun_prop) fun _ hu => (cscTerm_den_pos hu n).ne')

private lemma integral_cscTerm (n : ℕ) : ∫ u in (0 : ℝ)..1, cscTerm u n =
    (n + 1) * Real.log ((2 * n + 3) / (2 * n + 1)) - 1 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun u : ℝ => ((n : ℝ) + 1) *
    (Real.log ((n + 1) * 2 + u) - Real.log ((n + 1) * 2 - u)) - u) (fun u hu => ?_)
    (intervalIntegrable_cscTerm n), Real.log_div (by positivity) (by positivity)]
  · ring_nf
  · have hd : 4 * ((n : ℝ) + 1) ^ 2 - u ^ 2 = ((n + 1) * 2 + u) * ((n + 1) * 2 - u) := by ring
    have h := (cscTerm_den_pos (uIcc_of_le (zero_le_one' ℝ) ▸ hu) n).ne'
    rw [hd] at h
    have h1 := left_ne_zero_of_mul h
    have h2 := right_ne_zero_of_mul h
    refine (((((hasDerivAt_id' u).const_add _).log h1).sub (((hasDerivAt_id' u).const_sub _).log
      h2)).const_mul _ |>.sub (hasDerivAt_id' u)).congr_deriv ?_
    rw [cscTerm, hd]
    field_simp
    ring

/-- If the real sequence `a` is antitone and nonnegative, then every partial sum of the alternating
series `∑ (-1) ^ n * a n` lies between `0` and `a 0`. -/
private lemma alternating_sum_mem_Icc (N : ℕ) {a : ℕ → ℝ} (ha : Antitone a) (h0 : ∀ n, 0 ≤ a n) :
    ∑ n ∈ Finset.range N, (-1 : ℝ) ^ n * a n ∈ Icc 0 (a 0) := by
  induction N generalizing a with
  | zero => simpa using h0 0
  | succ N ih =>
    have h := ih (a := fun n => a (n + 1)) (fun _ _ h => ha (Nat.succ_le_succ h)) fun n => h0 _
    have h1 := ha zero_le_one
    simp only [Finset.sum_range_succ', pow_succ, mul_neg_one, neg_mul, Finset.sum_neg_distrib,
      pow_zero, one_mul, mem_Icc, zero_add] at h ⊢
    constructor <;> linarith [h.1, h.2]

/-- Integration of an alternating series over `[0, 1]`, by dominated convergence. Suppose that each
function `u ↦ a u n` is interval integrable on `[0, 1]` and that, for each `u ∈ (0, 1]`, the
sequence `a u` is nonnegative and antitone with `a u 0 ≤ 1`. If for almost every `u ∈ (0, 1]` the
series `∑ (-1) ^ n * a u n` has sum `f u`, then the partial sums of `∑ (-1) ^ n * ∫₀¹ a u n du`
converge to `∫₀¹ f u du`. -/
private lemma tendsto_sum_integral {a : ℝ → ℕ → ℝ} {f : ℝ → ℝ}
    (hi : ∀ n, IntervalIntegrable (a · n) volume 0 1)
    (h0 : ∀ u ∈ Ioc (0 : ℝ) 1, ∀ n, 0 ≤ a u n) (ha : ∀ u ∈ Ioc (0 : ℝ) 1, Antitone (a u))
    (h1 : ∀ u ∈ Ioc (0 : ℝ) 1, a u 0 ≤ 1)
    (hf : ∀ᵐ u, u ∈ Ioc (0 : ℝ) 1 → HasSum (fun n : ℕ => (-1 : ℝ) ^ n * a u n) (f u)) :
    Tendsto (fun N => ∑ n ∈ Finset.range N, (-1 : ℝ) ^ n * ∫ u in (0 : ℝ)..1, a u n) atTop
      (𝓝 (∫ u in (0 : ℝ)..1, f u)) := by
  rw [← uIoc_of_le (zero_le_one' ℝ)] at h0 ha h1 hf
  have h := intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
    (.of_forall fun N => (IntervalIntegrable.sum (Finset.range N) fun n _ =>
      (hi n).const_mul ((-1 : ℝ) ^ n)).aestronglyMeasurable_restrict_uIoc)
    (.of_forall fun N => .of_forall fun u hu => ?_) intervalIntegrable_const
    (hf.mono fun u h hu => by simpa using (h hu).tendsto_sum_nat)
  · simpa [intervalIntegral.integral_finsetSum fun n _ => (hi n).const_mul _] using h
  · have h := alternating_sum_mem_Icc N (ha u hu) (h0 u hu)
    simpa [abs_of_nonneg h.1] using h.2.trans (h1 u hu)

open Complex in
/-- Partial fractions of the cosecant: if the complex number `z` is not an integer, then
`∑ (-1) ^ n * cotTerm z n = 1 / z - π / sin (π * z)`, where
`cotTerm z n = 1 / (z - (n + 1)) + 1 / (z + (n + 1))`. -/
private lemma hasSum_alternating_cotTerm {z : ℂ} (hz : z ∈ integerComplement) :
    HasSum (fun n : ℕ => (-1) ^ n * cotTerm z n) (1 / z - Real.pi / sin (Real.pi * z)) := by
  have hz2 : z / 2 ∈ integerComplement := fun ⟨n, hn⟩ => hz ⟨2 * n, by push_cast; rw [hn]; ring⟩
  have hc {w : ℂ} (hw : w ∈ integerComplement) :=
    (summable_cotTerm hw).hasSum_iff_tendsto_nat.2 (tendsto_logDeriv_euler_cot_sub hw)
  -- the terms with odd index are half the terms for `z / 2`
  have ho : HasSum (fun k => cotTerm z (2 * k + 1))
      ((Real.pi * cot (Real.pi * (z / 2)) - 1 / (z / 2)) / 2) :=
    ((hc hz2).div_const 2).congr_fun fun k => by
      simp only [cotTerm, add_div, div_div]
      push_cast
      ring_nf
  obtain ⟨E, he⟩ := (summable_cotTerm hz).comp_injective (mul_right_injective₀ two_ne_zero)
  obtain rfl := eq_sub_of_add_eq ((he.even_add_odd ho).unique (hc hz))
  convert HasSum.even_add_odd (f := fun n : ℕ => (-1) ^ n * cotTerm z n)
    (by simpa [Function.comp_def] using he) (by simpa [pow_succ] using ho.neg) using 1
  have h0 := integerComplement.ne_zero hz
  have h1 := sin_pi_mul_ne_zero hz
  rw [show (Real.pi : ℂ) * z = 2 * (Real.pi * (z / 2)) by ring, sin_two_mul] at h1 ⊢
  have h2 := right_ne_zero_of_mul (left_ne_zero_of_mul h1)
  have h3 := right_ne_zero_of_mul h1
  rw [cot, cot, cos_two_mul, sin_two_mul]
  generalize (Real.pi : ℂ) * (z / 2) = w at *
  field_simp
  ring

/-- Partial fractions of the cosecant on `(0, 1]`: if `0 < u ≤ 1`, then
`∑ (-1) ^ n * cscTerm u n = (sinc (π / 2 * u))⁻¹ / 2 - 1 / 2`. -/
private lemma hasSum_cscTerm {u : ℝ} (hu : u ∈ Ioc (0 : ℝ) 1) :
    HasSum (fun n : ℕ => (-1) ^ n * cscTerm u n)
      ((Real.sinc (Real.pi / 2 * u))⁻¹ / 2 - 1 / 2) := by
  have hz : (u / 2 : ℂ) ∈ Complex.integerComplement := by
    rintro ⟨n, hn⟩
    have h : (n : ℝ) = u / 2 := by exact_mod_cast hn
    have h0 : (0 : ℝ) < n := by linarith [hu.1]
    have h1 : (n : ℝ) < 1 := by linarith [hu.2]
    norm_cast at h0 h1
    omega
  rw [← Complex.hasSum_ofReal]
  convert (hasSum_alternating_cotTerm hz).mul_left (-(u / 4 : ℂ)) using 1
  · ext n
    rw [cscTerm, cotTerm_identity hz]
    push_cast
    rw [show (4 * (n + 1) ^ 2 - u ^ 2 : ℂ) = -4 * ((u / 2 + (n + 1)) * (u / 2 - (n + 1))) by ring]
    generalize (u / 2 + (n + 1) : ℂ) * (u / 2 - (n + 1)) = x
    ring
  · have h0 := hu.1
    have h1 := Complex.ofReal_ne_zero.2 h0.ne'
    rw [Real.sinc_of_ne_zero (by positivity)]
    push_cast
    rw [show (Real.pi / 2 * u : ℂ) = Real.pi * (u / 2) by ring]
    field_simp
    ring

/-- If `G` is the sum of `∑ (-1) ^ n / (2 * n + 1) ^ 2`, then `∫₀¹ arctan t / t dt = G`. -/
private lemma integral_arctan_div {G : ℝ}
    (hG : HasSum (fun n : ℕ => (-1 : ℝ) ^ n / ((2 * (n : ℝ) + 1) ^ 2)) G) :
    ∫ t in (0 : ℝ)..1, Real.arctan t / t = G := by
  have h := tendsto_sum_integral (a := fun t n => t ^ (2 * n) / (2 * (n : ℝ) + 1))
    (f := fun t => Real.arctan t / t) (fun n => Continuous.intervalIntegrable (by fun_prop) _ _)
    (fun t ht n => by have := ht.1; positivity)
    (fun t ht k l hkl => div_le_div₀ (by have := ht.1; positivity)
      (pow_le_pow_of_le_one ht.1.le ht.2 (by omega)) (by positivity) (by gcongr))
    (fun t _ => by simp) ?_
  · refine tendsto_nhds_unique (h.congr fun N => Finset.sum_congr rfl fun n _ => ?_)
      hG.tendsto_sum_nat
    rw [intervalIntegral.integral_div, integral_pow, one_pow, zero_pow (by omega), sub_zero]
    push_cast
    field_simp
  · filter_upwards [Measure.ae_ne volume (1 : ℝ)] with t ht1 ht
    have h0 := ht.1.ne'
    refine ((Real.hasSum_arctan ?_).div_const t).congr_fun fun n => ?_
    · rw [Real.norm_of_nonneg ht.1.le]
      exact ht.2.lt_of_ne ht1
    · push_cast
      field_simp
      ring

/-- If `G` is the sum of `∑ (-1) ^ n / (2 * n + 1) ^ 2`, then
`∫₀¹ ((sinc (π / 2 * u))⁻¹ / 2 - 1 / 2) du = 2 * G / π - 1 / 2`. -/
private lemma integral_inv_sinc {G : ℝ}
    (hG : HasSum (fun n : ℕ => (-1 : ℝ) ^ n / ((2 * (n : ℝ) + 1) ^ 2)) G) :
    ∫ u in (0 : ℝ)..1, ((Real.sinc (Real.pi / 2 * u))⁻¹ / 2 - 1 / 2) = 2 * G / Real.pi - 1 / 2 := by
  -- the substitution `x = 2 * arctan t`
  have hs : ∫ x in (0 : ℝ)..Real.pi / 2, (Real.sinc x)⁻¹ = 2 * G := by
    have h := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg (a := 0) (b := 1)
      (f := fun t => 2 * Real.arctan t) (g := fun x => (Real.sinc x)⁻¹)
      (by fun_prop) (fun t _ => (Real.hasDerivAt_arctan t).const_mul 2) fun t _ => by positivity
    rw [Real.arctan_zero, Real.arctan_one, mul_zero,
      show 2 * (Real.pi / 4) = Real.pi / 2 by ring] at h
    rw [← h, ← integral_arctan_div hG, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [Measure.ae_ne volume (0 : ℝ)] with t ht _
    have hc := (Real.cos_arctan_pos t).ne'
    rw [Function.comp_apply, Real.sinc_of_ne_zero (mul_ne_zero two_ne_zero
      (Real.arctan_eq_zero_iff.not.2 ht)), Real.sin_two_mul, ← Real.tan_mul_cos hc,
      Real.tan_arctan, ← Real.cos_sq_arctan]
    field_simp
  have hi : IntervalIntegrable (fun u => (Real.sinc (Real.pi / 2 * u))⁻¹) volume 0 1 :=
    ContinuousOn.intervalIntegrable_of_Icc zero_le_one <| .inv₀ (by fun_prop) fun u hu =>
      (Real.sinc_pos (abs_lt.2 ⟨by nlinarith [Real.pi_pos, hu.1],
        by nlinarith [Real.pi_pos, hu.2]⟩)).ne'
  -- the substitution `x = π / 2 * u`
  rw [intervalIntegral.integral_sub (hi.div_const 2) intervalIntegrable_const,
    intervalIntegral.integral_div, intervalIntegral.integral_const,
    intervalIntegral.integral_comp_mul_left (fun x => (Real.sinc x)⁻¹) (by positivity), mul_zero,
    mul_one, hs, smul_eq_mul, smul_eq_mul]
  ring

/-- The product of the factors `(1 - 2 / (2 * n + 1)) ^ (n * (-1) ^ n)` for `1 ≤ n ≤ N`. -/
private noncomputable def catProd (N : ℕ) : ℝ :=
  ∏ n ∈ Finset.Icc 1 N, (1 - 2 / (2 * (n : ℝ) + 1)) ^ ((n : ℤ) * (-1 : ℤ) ^ n)

private lemma catProd_succ (N : ℕ) : catProd (N + 1) =
    catProd N * ((2 * N + 3) / (2 * N + 1) : ℝ) ^ ((-1 : ℤ) ^ N * (N + 1 : ℕ)) := by
  rw [catProd, Finset.prod_Icc_succ_top (by omega), ← catProd,
    show (1 : ℝ) - 2 / (2 * (N + 1 : ℕ) + 1) = ((2 * N + 3) / (2 * N + 1) : ℝ)⁻¹ by
      push_cast; field_simp; ring, inv_zpow', pow_succ]
  congr 2
  ring

/-- `catProd N` as the exponential of `∑ n < N, (-1) ^ n * (∫₀¹ cscTerm u n du + 1)`, written as
two sums. -/
private lemma catProd_eq_exp (N : ℕ) : catProd N = Real.exp
    (∑ n ∈ Finset.range N, (-1 : ℝ) ^ n * (∫ u in (0 : ℝ)..1, cscTerm u n) +
      ∑ n ∈ Finset.range N, (-1) ^ n) := by
  induction N with
  | zero => simp [catProd]
  | succ N ih =>
    rw [catProd_succ, ih, Finset.sum_range_succ, Finset.sum_range_succ, integral_cscTerm,
      ← Real.rpow_intCast, Real.rpow_def_of_pos (by positivity), ← Real.exp_add]
    push_cast
    ring_nf

private lemma catProd_two_mul_add_one (m : ℕ) : catProd (2 * m + 1) =
    catProd (2 * m) * ((4 * m + 3) / (4 * m + 1)) ^ (2 * m + 1) := by
  rw [catProd_succ, Even.neg_one_pow ⟨m, by ring⟩, one_mul, zpow_natCast]
  push_cast
  ring_nf

/-- The product of the first `2 * m` factors in closed form. -/
private lemma catProd_two_mul (m : ℕ) : catProd (2 * m) =
    (∏ k ∈ Finset.range m, (4 * (k : ℝ) + 3) ^ (4 * k + 3)) /
      (∏ k ∈ Finset.range m, (4 * (k : ℝ) + 1) ^ (4 * k + 1)) / (4 * m + 1) ^ (2 * m) := by
  induction m with
  | zero => simp [catProd]
  | succ m ih =>
    have h : ∏ k ∈ Finset.range m, (4 * (k : ℝ) + 1) ^ (4 * k + 1) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun k _ => by positivity
    rw [mul_add_one, catProd_succ, catProd_two_mul_add_one, ih, Odd.neg_one_pow ⟨m, rfl⟩,
      neg_one_mul, zpow_neg, zpow_natCast, Finset.prod_range_succ, Finset.prod_range_succ, div_pow,
      div_pow]
    push_cast
    field_simp
    ring

/--
**Infinite products for exponentials of Catalan's constant.** Let $G$ be the sum of the series
$\sum_{n \ge 0} (-1)^n / (2n+1)^2$ (Catalan's constant). Then, as $m \to \infty$,

$$
\prod_{n=1}^{2m} \left(1 - \frac{2}{2n+1}\right)^{n(-1)^n} \to e^{2G/\pi - 1/2},
$$

$$
\prod_{n=1}^{2m+1} \left(1 - \frac{2}{2n+1}\right)^{n(-1)^n} \to e^{2G/\pi + 1/2},
$$

and

$$
\left(\frac{\prod_{k=0}^{m-1} (4k+3)^{4k+3}}{\prod_{k=0}^{m-1} (4k+1)^{4k+1}}\right)^2
\frac{(4m+3)^{2m+1}}{(4m+1)^{6m+1}} \to e^{4G/\pi}.
$$

The products $\prod_{k=0}^{m-1} (4k+3)^{4k+3}$ and $\prod_{k=0}^{m-1} (4k+1)^{4k+1}$ are the
source's $3^3 \cdot 7^7 \cdots (4m-1)^{4m-1}$ and $1^1 \cdot 5^5 \cdots (4m-3)^{4m-3}$.

Proof: Following Kachi and Tzermias, Proposition (catalan), dominated convergence reduces the
product limit to the cosecant integral. The substitutions $x = \pi u/2$ and $x = 2 \arctan t$,
followed by the arctangent power series, evaluate it in terms of $G$.

Source: Yasuyuki Kachi and Pavlos Tzermias, "Infinite Products Involving
ζ(3) and Catalan's Constant," Journal of Integer Sequences 15 (2012),
Article 12.9.4, Proposition (label catalan), equations (labels catalani,
catalanii, catalaniii), lines 147–165,
https://cs.uwaterloo.ca/journals/JIS/VOL15/Tzermias/tzermias2.tex
-/
public theorem catalan_constant_product_formulas
    (G : ℝ) (hG : HasSum (fun n : ℕ => (-1 : ℝ) ^ n / ((2 * (n : ℝ) + 1) ^ 2)) G) :
    (Filter.Tendsto (fun m : ℕ => ∏ n ∈ Finset.Icc 1 (2 * m),
        (1 - 2 / (2 * (n : ℝ) + 1)) ^ ((n : ℤ) * (-1 : ℤ) ^ n))
      Filter.atTop (nhds (Real.exp (2 * G / Real.pi - 1 / 2)))) ∧
    (Filter.Tendsto (fun m : ℕ => ∏ n ∈ Finset.Icc 1 (2 * m + 1),
        (1 - 2 / (2 * (n : ℝ) + 1)) ^ ((n : ℤ) * (-1 : ℤ) ^ n))
      Filter.atTop (nhds (Real.exp (2 * G / Real.pi + 1 / 2)))) ∧
    Filter.Tendsto (fun m : ℕ =>
        ((∏ k ∈ Finset.range m, (4 * (k : ℝ) + 3) ^ (4 * k + 3)) /
          (∏ k ∈ Finset.range m, (4 * (k : ℝ) + 1) ^ (4 * k + 1))) ^ 2 *
        (4 * (m : ℝ) + 3) ^ (2 * m + 1) / (4 * (m : ℝ) + 1) ^ (6 * m + 1))
      Filter.atTop (nhds (Real.exp (4 * G / Real.pi))) := by
  have hd {u : ℝ} (hu : u ∈ Ioc (0 : ℝ) 1) := cscTerm_den_pos (Ioc_subset_Icc_self hu)
  have hL := tendsto_sum_integral intervalIntegrable_cscTerm
    (fun u hu n => div_nonneg (sq_nonneg u) (hd hu n).le)
    (fun u hu k l hkl => div_le_div_of_nonneg_left (sq_nonneg u) (hd hu k) (by gcongr))
    (fun u hu => (div_le_one (hd hu 0)).2 (by push_cast; nlinarith [hu.1, hu.2]))
    (.of_forall fun u => hasSum_cscTerm)
  rw [integral_inv_sinc hG] at hL
  have h2 : Tendsto (fun m : ℕ => 2 * m) atTop atTop := tendsto_id.const_mul_atTop' two_pos
  have hP : Tendsto (fun m => catProd (2 * m)) atTop (𝓝 (Real.exp (2 * G / Real.pi - 1 / 2))) :=
    (hL.comp h2).rexp.congr fun m => by simp [catProd_eq_exp]
  have hQ : Tendsto (fun m => catProd (2 * m + 1)) atTop
      (𝓝 (Real.exp (2 * G / Real.pi + 1 / 2))) := by
    rw [show 2 * G / Real.pi + 1 / 2 = 2 * G / Real.pi - 1 / 2 + 1 by ring]
    exact ((hL.comp ((tendsto_add_atTop_nat 1).comp h2)).add_const 1).rexp.congr fun m => by
      simp [catProd_eq_exp]
  have hR := hP.mul hQ
  rw [← Real.exp_add, show 2 * G / Real.pi - 1 / 2 + (2 * G / Real.pi + 1 / 2) =
    4 * G / Real.pi by ring] at hR
  refine ⟨hP, hQ, hR.congr fun m => ?_⟩
  rw [catProd_two_mul_add_one, catProd_two_mul, div_pow (4 * (m : ℝ) + 3)]
  field_simp
  ring

end MetaMathlibExt
end
