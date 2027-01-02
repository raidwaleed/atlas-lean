/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import MathlibExt.Analysis.HarmonicAnalysis.OscillatoryIntegral
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Truncated Poisson summation

For `a < b` and a real phase `f` of class `C²` on `ℝ` with `f'' ≥ 0` on `[a, b]`, the
exponential sum over the integers of `(a, b]` equals the sum, over the integers `ν` with
`⌈f'(a)⌉ - 1 ≤ ν ≤ ⌊f'(b)⌋ + 1`, of the integrals of `e(f(x) - ν x)` over `[a, b]`, up to
`O(1 + log (f'(b) - f'(a) + 2))`
(van der Corput's lemma; E. C. Titchmarsh, *The Theory of the Riemann Zeta-Function*, Lemma 4.7).
-/

noncomputable section

namespace MetaMathlibExt.ZetaTwelfthMomentFiveSevenths.Internal

open Complex
open scoped Real
open MathlibExt.Analysis.OscillatoryIntegral

/- The additive character `e(x) = exp(2πix)`. -/
private def ec (x : ℝ) : ℂ := cexp (2 * π * I * (x : ℂ))

private lemma norm_ec (x : ℝ) : ‖ec x‖ = 1 := by
  rw [ec, show (2 * π * I * (x : ℂ)) = ((2 * π * x : ℝ) : ℂ) * I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

private lemma ec_add (x y : ℝ) : ec (x + y) = ec x * ec y := by
  rw [ec, ec, ec, ← Complex.exp_add]; congr 1; push_cast; ring

private lemma ec_int (k : ℤ) : ec k = 1 := by
  rw [ec, show (2 * π * I * ((k : ℝ) : ℂ)) = (k : ℂ) * (2 * π * I) by push_cast; ring,
    Complex.exp_int_mul_two_pi_mul_I]

/- `F'(x) ⌊x⌋` is interval integrable for continuous `F'`. -/
private lemma intervalIntegrable_mul_floor {F' : ℝ → ℂ} (hF' : Continuous F') (u v : ℝ) :
    IntervalIntegrable (fun x => F' x * (⌊x⌋ : ℂ)) MeasureTheory.volume u v := by
  have hmono : Monotone (fun x : ℝ => ((⌊x⌋ : ℤ) : ℝ)) := fun x y hxy => by
    simp only; exact_mod_cast Int.floor_mono hxy
  have hfl : IntervalIntegrable (fun x : ℝ => (((⌊x⌋ : ℤ) : ℝ) : ℂ)) MeasureTheory.volume u v := by
    have h := hmono.intervalIntegrable (μ := MeasureTheory.volume) (a := u) (b := v)
    rw [intervalIntegrable_iff] at h ⊢
    exact h.ofReal
  have := hfl.continuousOn_mul hF'.continuousOn
  simpa only [Complex.ofReal_intCast] using this

/- For `a ≤ b` and `F` with continuous derivative `F'` on `ℝ`:
`∫_a^b F'(x) ⌊x⌋ dx = F(b) ⌊b⌋ - F(a) ⌊a⌋ - ∑_{a < n ≤ b} F(n)`. -/
private lemma integral_deriv_mul_floor {F F' : ℝ → ℂ} (hF : ∀ x, HasDerivAt F (F' x) x)
    (hF' : Continuous F') : ∀ (k : ℕ) {a b : ℝ}, a ≤ b → (⌊b⌋ - ⌊a⌋).toNat = k →
    ∫ x in a..b, F' x * (⌊x⌋ : ℂ) =
      F b * ⌊b⌋ - F a * ⌊a⌋ - ∑ n ∈ Finset.Ioc ⌊a⌋ ⌊b⌋, F n := by
  have hFc : Continuous F := continuous_iff_continuousAt.2 fun x => (hF x).continuousAt
  have hint : ∀ u v, IntervalIntegrable F' MeasureTheory.volume u v :=
    fun u v => hF'.intervalIntegrable u v
  have hconst : ∀ {u v : ℝ} (m : ℤ), u ≤ v → (∀ x, u < x → x < v → ⌊x⌋ = m) →
      ∫ x in u..v, F' x * (⌊x⌋ : ℂ) = (F v - F u) * m := by
    intro u v m huv hm
    have h1 : ∫ x in u..v, F' x * (⌊x⌋ : ℂ) = ∫ x in u..v, F' x * (m : ℂ) := by
      apply intervalIntegral.integral_congr_ae
      have hv : ∀ᵐ x ∂MeasureTheory.volume, x ≠ v := by
        rw [MeasureTheory.ae_iff]; simp
      filter_upwards [hv] with x hxv hx
      rw [Set.uIoc_of_le huv] at hx
      rw [hm x hx.1 (lt_of_le_of_ne hx.2 hxv)]
    rw [h1, intervalIntegral.integral_mul_const,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hF x) (hint u v)]
  intro k
  induction k with
  | zero =>
    intro a b hab hk
    have hfl : ⌊b⌋ = ⌊a⌋ := le_antisymm (by omega) (Int.floor_mono hab)
    rw [hconst ⌊a⌋ hab fun x hx1 hx2 => le_antisymm (by rw [← hfl]; exact Int.floor_mono hx2.le)
      (Int.floor_mono hx1.le), hfl, Finset.Ioc_self, Finset.sum_empty]
    ring
  | succ k ih =>
    intro a b hab hk
    set c : ℝ := ⌊a⌋ + 1 with hc
    have hac : a < c := Int.lt_floor_add_one a
    have hcfl : ⌊c⌋ = ⌊a⌋ + 1 := by rw [hc]; exact_mod_cast Int.floor_intCast (⌊a⌋ + 1)
    have hlt : ⌊a⌋ < ⌊b⌋ := by omega
    have hcb : c ≤ b := by
      have : ((⌊a⌋ + 1 : ℤ) : ℝ) ≤ ⌊b⌋ := by exact_mod_cast hlt
      push_cast at this
      linarith [Int.floor_le b]
    have h1 := hconst (u := a) (v := c) ⌊a⌋ hac.le fun x hx1 hx2 =>
      Int.floor_eq_iff.mpr ⟨(Int.floor_le a).trans hx1.le, by rw [← hc]; exact hx2⟩
    have h2 := ih hcb (by rw [hcfl]; omega)
    have hsplit : ∫ x in a..b, F' x * (⌊x⌋ : ℂ) =
        (∫ x in a..c, F' x * (⌊x⌋ : ℂ)) + ∫ x in c..b, F' x * (⌊x⌋ : ℂ) := by
      have hI := intervalIntegrable_mul_floor hF'
      rw [intervalIntegral.integral_add_adjacent_intervals (hI a c) (hI c b)]
    rw [hsplit, h1, h2, hcfl]
    have hsum : ∑ n ∈ Finset.Ioc ⌊a⌋ ⌊b⌋, F n =
        F (⌊a⌋ + 1 : ℤ) + ∑ n ∈ Finset.Ioc (⌊a⌋ + 1) ⌊b⌋, F n := by
      have e : Finset.Ioc ⌊a⌋ ⌊b⌋ = insert (⌊a⌋ + 1) (Finset.Ioc (⌊a⌋ + 1) ⌊b⌋) := by
        ext n; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
      rw [e, Finset.sum_insert (by simp)]
    rw [hsum, hc]
    push_cast
    ring

/- The Dirichlet kernel `1 + ∑_{1 ≤ m ≤ N} (e(mx) + e(-mx))`. -/
private def dirK (N : ℕ) (x : ℝ) : ℂ :=
  1 + ∑ m ∈ Finset.Icc 1 N, (ec (m * x) + ec (-(m * x)))

private lemma sum_Icc_int_eq_dirK (N : ℕ) (x : ℝ) :
    ∑ ν ∈ Finset.Icc (-(N : ℤ)) N, ec (ν * x) = dirK N x := by
  induction N with
  | zero => simp [dirK, ec]
  | succ N ih =>
    have e : Finset.Icc (-((N + 1 : ℕ) : ℤ)) ((N + 1 : ℕ) : ℤ) =
        insert ((N + 1 : ℕ) : ℤ) (insert (-((N + 1 : ℕ) : ℤ)) (Finset.Icc (-(N : ℤ)) N)) := by
      ext ν; simp only [Finset.mem_Icc, Finset.mem_insert]; push_cast; omega
    rw [e, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp), ih, dirK, dirK,
      Finset.sum_Icc_succ_top (by omega)]
    push_cast
    ring_nf

/- `e(y/2) - e(-y/2) = 2i sin(πy)`. -/
private lemma ec_half_sub (y : ℝ) : ec (y / 2) - ec (-(y / 2)) = 2 * I * (Real.sin (π * y) :
    ℂ) := by
  rw [ec, ec, Complex.ofReal_sin, Complex.sin]
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring_nf

/- The closed form of the Dirichlet kernel. -/
private lemma dirK_mul (N : ℕ) (x : ℝ) :
    (ec (x / 2) - ec (-(x / 2))) * dirK N x =
      ec ((N + 1 / 2) * x) - ec (-((N + 1 / 2) * x)) := by
  induction N with
  | zero => simp [dirK]; ring_nf
  | succ N ih =>
    have h : dirK (N + 1) x = dirK N x + (ec ((N + 1 : ℕ) * x) + ec (-((N + 1 : ℕ) * x))) := by
      rw [dirK, dirK, Finset.sum_Icc_succ_top (by omega)]; ring
    rw [h, mul_add, ih]
    have e1 : ∀ u v : ℝ, ec u * ec v = ec (u + v) := fun u v => (ec_add u v).symm
    rw [mul_add, sub_mul, sub_mul, e1, e1, e1, e1]
    push_cast
    ring_nf

private lemma dirK_eq (N : ℕ) {x : ℝ} (hx : Real.sin (π * x) ≠ 0) :
    dirK N x = (Real.sin ((2 * N + 1) * π * x) / Real.sin (π * x) : ℝ) := by
  have h := dirK_mul N x
  rw [ec_half_sub, show ((N : ℝ) + 1 / 2) * x = ((2 * N + 1) * x) / 2 by ring, ec_half_sub] at h
  have hs : (2 * I * (Real.sin (π * x) : ℂ)) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) ?_
    exact_mod_cast hx
  have hs' : (Real.sin (π * x) : ℂ) ≠ 0 := by exact_mod_cast hx
  rw [show π * ((2 * N + 1) * x) = (2 * N + 1) * π * x by ring] at h
  rw [← mul_right_inj' hs, h, Complex.ofReal_div]
  field_simp

/- `G_N(x) = x + ∑_{1 ≤ m ≤ N} (e(mx) - e(-mx)) / (2πim)`, a primitive of the Dirichlet kernel. -/
private def dirG (N : ℕ) (x : ℝ) : ℂ :=
  x + ∑ m ∈ Finset.Icc 1 N, (ec (m * x) - ec (-(m * x))) / (2 * π * I * m)

private lemma hasDerivAt_ec_mul (c x : ℝ) : HasDerivAt (fun x : ℝ => ec (c * x)) (2 * π * I * c *
    ec (c * x)) x := by
  have h : HasDerivAt (fun x : ℝ => 2 * π * I * ((c * x : ℝ) : ℂ)) (2 * π * I * c) x := by
    have := ((hasDerivAt_id x).const_mul c).ofReal_comp.const_mul (2 * π * I)
    simpa using this
  have := h.cexp
  simp only [ec]
  convert this using 1
  ring

private lemma hasDerivAt_dirG (N : ℕ) (x : ℝ) : HasDerivAt (dirG N) (dirK N x) x := by
  have hterm : ∀ m ∈ Finset.Icc 1 N, HasDerivAt
      (fun x : ℝ => (ec (m * x) - ec (-(m * x))) / (2 * π * I * m))
      (ec (m * x) + ec (-(m * x))) x := by
    intro m hm
    have hm0 : (m : ℂ) ≠ 0 := by
      have : 1 ≤ m := (Finset.mem_Icc.mp hm).1
      exact_mod_cast (by omega : m ≠ 0)
    have hc : (2 * π * I * m : ℂ) ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero ?_) Complex.I_ne_zero) hm0
      exact_mod_cast Real.pi_ne_zero
    have h1 := hasDerivAt_ec_mul (m : ℝ) x
    have h2 := hasDerivAt_ec_mul (-(m : ℝ)) x
    have h12 := (h1.sub h2).div_const (2 * π * I * m)
    have hf : (fun y => ((fun x : ℝ => ec ((m : ℝ) * x)) - (fun x : ℝ => ec (-(m : ℝ) * x))) y /
        (2 * π * I * m)) = fun y : ℝ => (ec (m * y) - ec (-(m * y))) / (2 * π * I * m) := by
      funext y; simp only [Pi.sub_apply, neg_mul]
    rw [hf] at h12
    refine h12.congr_deriv ?_
    simp only [neg_mul]
    push_cast
    field_simp
    ring
  have hs := HasDerivAt.sum hterm
  have := (hasDerivAt_id x).ofReal_comp.add hs
  convert this using 1
  · funext y; simp [dirG]
  · simp [dirK]

/- A bound for the real integral of the Dirichlet kernel from `y` to `1/2`, for `0 < y ≤ 1/2`. -/
private lemma abs_integral_dirichlet_le (N : ℕ) {y : ℝ} (hy0 : 0 < y) (hy1 : y ≤ 1 / 2) :
    |∫ u in y..(1 / 2), Real.sin ((2 * N + 1) * π * u) / Real.sin (π * u)| ≤
      2 / ((2 * N + 1) * π * Real.sin (π * y)) := by
  set L : ℝ := (2 * N + 1) * π with hL
  have hLpos : 0 < L := by positivity
  have hsin : ∀ u ∈ Set.Icc y (1 / 2), 0 < Real.sin (π * u) := fun u hu =>
    Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos, hu.1])
      (by nlinarith [Real.pi_pos, hu.2])
  have hcos : ∀ u ∈ Set.Icc y (1 / 2), 0 ≤ Real.cos (π * u) := fun u hu =>
    Real.cos_nonneg_of_mem_Icc ⟨by nlinarith [Real.pi_pos, hu.1], by nlinarith [Real.pi_pos, hu.2]⟩
  have hyI : y ∈ Set.Icc y (1 / 2) := ⟨le_rfl, hy1⟩
  have hhI : (1 / 2 : ℝ) ∈ Set.Icc y (1 / 2) := ⟨hy1, le_rfl⟩
  set g : ℝ → ℝ := fun u => (Real.sin (π * u))⁻¹ with hg
  set g' : ℝ → ℝ := fun u => -(π * Real.cos (π * u)) / Real.sin (π * u) ^ 2 with hg'
  set v : ℝ → ℝ := fun u => -Real.cos (L * u) / L with hv
  have hgd : ∀ u ∈ Set.uIcc y (1 / 2), HasDerivAt g (g' u) u := by
    intro u hu
    rw [Set.uIcc_of_le hy1] at hu
    have hs := (hsin u hu).ne'
    have h1 : HasDerivAt (fun u => Real.sin (π * u)) (π * Real.cos (π * u)) u := by
      have := (Real.hasDerivAt_sin (π * u)).comp u ((hasDerivAt_id' u).const_mul π)
      refine this.congr_deriv ?_
      simp only [mul_one]; ring
    exact (h1.fun_inv hs).congr_deriv (by simp only [hg'])
  have hvd : ∀ u ∈ Set.uIcc y (1 / 2), HasDerivAt v (Real.sin (L * u)) u := by
    intro u _
    have := ((Real.hasDerivAt_cos (L * u)).comp u ((hasDerivAt_id' u).const_mul L)).neg.div_const L
    refine this.congr_deriv ?_
    field_simp
  have hg'c : ContinuousOn g' (Set.uIcc y (1 / 2)) := by
    rw [Set.uIcc_of_le hy1]
    refine ContinuousOn.div (by fun_prop) (by fun_prop) fun u hu => pow_ne_zero 2 (hsin u hu).ne'
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hgd hvd
    (hg'c.intervalIntegrable) ((by fun_prop : Continuous fun u => Real.sin (L *
        u)).intervalIntegrable _ _)
  have he : ∫ u in y..(1 / 2), Real.sin ((2 * N + 1) * π * u) / Real.sin (π * u) =
      ∫ u in y..(1 / 2), g u * Real.sin (L * u) := by
    refine intervalIntegral.integral_congr fun u _ => ?_
    simp only [hg, hL]; ring
  rw [he, hibp]
  have hcos0 : Real.cos (L * (1 / 2)) = 0 := by
    rw [Real.cos_eq_zero_iff]
    exact ⟨N, by rw [hL]; push_cast; ring⟩
  have hv0 : v (1 / 2) = 0 := by simp only [hv, hcos0, neg_zero, zero_div]
  have hvb : ∀ u, |v u| ≤ 1 / L := fun u => by
    simp only [hv, abs_div, abs_neg, abs_of_pos hLpos]
    exact div_le_div_of_nonneg_right (Real.abs_cos_le_one _) hLpos.le
  -- the remaining integral
  have hint : |∫ u in y..(1 / 2), g' u * v u| ≤ (g y - g (1 / 2)) / L := by
    have hbound : ∀ u ∈ Set.Ioc y (1 / 2), ‖g' u * v u‖ ≤ -g' u / L := by
      intro u hu
      have huI : u ∈ Set.Icc y (1 / 2) := ⟨hu.1.le, hu.2⟩
      have hg'n : g' u ≤ 0 := by
        simp only [hg']
        exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [hcos u huI, Real.pi_pos])
          (sq_nonneg _)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonpos hg'n]
      calc -g' u * |v u| ≤ -g' u * (1 / L) := mul_le_mul_of_nonneg_left (hvb u) (by linarith)
        _ = -g' u / L := by ring
    have h1 := intervalIntegral.norm_integral_le_of_norm_le (μ := MeasureTheory.volume) hy1
      (MeasureTheory.ae_of_all _ hbound) ((hg'c.intervalIntegrable).neg.div_const L)
    have h2 : ∫ u in y..(1 / 2), -g' u / L = (g y - g (1 / 2)) / L := by
      rw [intervalIntegral.integral_div, intervalIntegral.integral_neg,
        intervalIntegral.integral_eq_sub_of_hasDerivAt hgd hg'c.intervalIntegrable]
      ring
    rw [h2] at h1
    simpa [Real.norm_eq_abs] using h1
  have hgy : 0 < g y := inv_pos.mpr (hsin y hyI)
  have hgh : g (1 / 2) = 1 := by
    simp only [hg]; rw [show π * (1 / 2) = π / 2 by ring, Real.sin_pi_div_two, inv_one]
  have hvy : |g y * v y| ≤ g y / L := by
    rw [abs_mul, abs_of_pos hgy]
    calc g y * |v y| ≤ g y * (1 / L) := mul_le_mul_of_nonneg_left (hvb y) hgy.le
      _ = g y / L := by ring
  rw [hv0, mul_zero, zero_sub]
  have : |-(g y * v y) - ∫ u in y..(1 / 2), g' u * v u| ≤ g y / L + (g y - g (1 / 2)) / L :=
    (abs_sub _ _).trans (by rw [abs_neg]; exact add_le_add hvy hint)
  refine this.trans ?_
  rw [hgh]
  have : g y = 1 / Real.sin (π * y) := by simp [hg]
  rw [this, show 2 / ((2 * N + 1) * π * Real.sin (π * y)) = 2 * (1 / Real.sin (π * y)) / L by
    rw [hL]; field_simp]
  have : 0 < 1 / Real.sin (π * y) := by rw [← this]; exact hgy
  rw [← add_div, div_le_div_iff_of_pos_right hLpos]
  linarith

/- `R_N(x) = G_N(x) - ⌊x⌋ - 1/2`, the error of the truncated Fourier series of the sawtooth. -/
private def dirR (N : ℕ) (x : ℝ) : ℂ := dirG N x - (⌊x⌋ : ℂ) - 1 / 2

private lemma dirG_add_int (N : ℕ) (x : ℝ) (k : ℤ) : dirG N (x + k) = dirG N x + k := by
  simp only [dirG]
  have h : ∀ m ∈ Finset.Icc 1 N, (ec (m * (x + k)) - ec (-(m * (x + k)))) / (2 * π * I * m) =
      (ec (m * x) - ec (-(m * x))) / (2 * π * I * m) := by
    intro m _
    have e1 : ec (m * (x + k)) = ec (m * x) := by
      rw [show (m : ℝ) * (x + k) = m * x + ((m * k : ℤ) : ℝ) by push_cast; ring, ec_add, ec_int,
        mul_one]
    have e2 : ec (-(m * (x + k))) = ec (-(m * x)) := by
      rw [show -((m : ℝ) * (x + k)) = -(m * x) + ((-(m * k) : ℤ) : ℝ) by push_cast; ring, ec_add,
        ec_int, mul_one]
    rw [e1, e2]
  rw [Finset.sum_congr rfl h]
  push_cast; ring

private lemma dirR_add_int (N : ℕ) (x : ℝ) (k : ℤ) : dirR N (x + k) = dirR N x := by
  simp only [dirR, dirG_add_int, Int.floor_add_intCast]
  push_cast; ring

private lemma dirG_neg (N : ℕ) (x : ℝ) : dirG N (-x) = -dirG N x := by
  simp only [dirG]
  rw [neg_add, ← Finset.sum_neg_distrib]
  push_cast
  congr 1
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [show (m : ℝ) * -x = -(m * x) by ring, neg_neg]
  ring

private lemma dirR_neg (N : ℕ) {x : ℝ} (hx : Int.fract x ≠ 0) : dirR N (-x) = -dirR N x := by
  have hceil : ⌈x⌉ = ⌊x⌋ + 1 := by
    rw [Int.ceil_eq_iff]
    have h1 : 0 < Int.fract x := lt_of_le_of_ne (Int.fract_nonneg x) (Ne.symm hx)
    have h2 := Int.fract_lt_one x
    have h3 : x = ⌊x⌋ + Int.fract x := (Int.floor_add_fract x).symm
    push_cast
    constructor <;> linarith
  simp only [dirR, dirG_neg, Int.floor_neg, hceil]
  push_cast; ring

private lemma dirG_zero (N : ℕ) : dirG N 0 = 0 := by simp [dirG]

private lemma dirR_half (N : ℕ) : dirR N (1 / 2) = 0 := by
  have h : ∀ m ∈ Finset.Icc 1 N, (ec (m * (1 / 2)) - ec (-(m * (1 / 2)))) / (2 * π * I *
      m) = 0 := by
    intro m _
    have e : ec (-((m : ℝ) * (1 / 2))) = ec ((m : ℝ) * (1 / 2)) := by
      rw [show -((m : ℝ) * (1 / 2)) = m * (1 / 2) + (((-(m : ℤ)) : ℤ) : ℝ) by push_cast; ring,
        ec_add, ec_int, mul_one]
    rw [e, sub_self, zero_div]
  have hfl : ⌊(1 / 2 : ℝ)⌋ = 0 := by norm_num [Int.floor_eq_iff]
  simp only [dirR, dirG, Finset.sum_congr rfl h, Finset.sum_const_zero, hfl]
  push_cast; ring

private lemma norm_dirG_sub_le (N : ℕ) (y : ℝ) : ‖dirG N y - y‖ ≤ 2 * N * |y| := by
  simp only [dirG, add_sub_cancel_left]
  refine (norm_sum_le _ _).trans ?_
  have h : ∀ m ∈ Finset.Icc 1 N, ‖(ec (m * y) - ec (-(m * y))) / (2 * π * I * m)‖ ≤ 2 * |y| := by
    intro m hm
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (Finset.mem_Icc.mp hm).1
    have e : ec (m * y) - ec (-(m * y)) = ec (-(m * y)) * (cexp (I * ((4 * π * m * y : ℝ) : ℂ)) -
        1) := by
      rw [mul_sub, mul_one, ec, ec, ← Complex.exp_add]; congr 1; push_cast; ring
    rw [norm_div, e, norm_mul, norm_ec, one_mul]
    have h1 := Real.norm_exp_I_mul_ofReal_sub_one_le (x := 4 * π * m * y)
    have h2 : ‖(2 * π * I * m : ℂ)‖ = 2 * π * m := by
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_natCast, Complex.norm_real,
        Complex.norm_ofNat, Real.norm_of_nonneg Real.pi_pos.le, mul_one]
    rw [h2, div_le_iff₀ (by positivity)]
    refine h1.trans (le_of_eq ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < 4 * π * m)]
    ring
  refine (Finset.sum_le_sum h).trans (le_of_eq ?_)
  simp [Finset.sum_const, Nat.card_Icc]; ring

/- For `0 < y ≤ 1/2`: `‖R_N(y)‖ ≤ 1 / ((2N + 1) π y)`. -/
private lemma norm_dirR_le_of_mem (N : ℕ) {y : ℝ} (hy0 : 0 < y) (hy1 : y ≤ 1 / 2) :
    ‖dirR N y‖ ≤ 1 / ((2 * N + 1) * π * y) := by
  have hfl : ⌊y⌋ = 0 := by rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
  have hK : Continuous (dirK N) := by
    unfold dirK ec; fun_prop
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := y) (b := 1 / 2)
    (fun x _ => hasDerivAt_dirG N x) (hK.intervalIntegrable _ _)
  have hG : dirG N (1 / 2) = 1 / 2 := by
    have := dirR_half N
    have hfl2 : ⌊(1 / 2 : ℝ)⌋ = 0 := by norm_num [Int.floor_eq_iff]
    simp only [dirR, hfl2] at this
    push_cast at this
    linear_combination this
  have hsin : ∀ u ∈ Set.uIcc y (1 / 2), Real.sin (π * u) ≠ 0 := by
    intro u hu
    rw [Set.uIcc_of_le hy1] at hu
    exact (Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos, hu.1])
      (by nlinarith [Real.pi_pos, hu.2])).ne'
  have hreal : ∫ u in y..(1 / 2), dirK N u =
      ((∫ u in y..(1 / 2), Real.sin ((2 * N + 1) * π * u) / Real.sin (π * u) : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    exact intervalIntegral.integral_congr fun u hu => dirK_eq N (hsin u hu)
  have hR : dirR N y = -((∫ u in y..(1 / 2), Real.sin ((2 * N + 1) * π * u) / Real.sin (π * u) :
      ℝ) : ℂ) := by
    rw [← hreal, hftc, hG]
    simp only [dirR, hfl]
    push_cast; ring
  rw [hR, norm_neg, Complex.norm_real, Real.norm_eq_abs]
  refine (abs_integral_dirichlet_le N hy0 hy1).trans ?_
  have hj : 2 * y ≤ Real.sin (π * y) := by
    have := Real.mul_le_sin (x := π * y) (by positivity) (by nlinarith [Real.pi_pos])
    rwa [show 2 / π * (π * y) = 2 * y by field_simp] at this
  have hs : 0 < Real.sin (π * y) := lt_of_lt_of_le (by linarith) hj
  have hc : 0 < (2 * N + 1) * π := by positivity
  rw [div_le_div_iff₀ (mul_pos hc hs) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left hj hc.le]

/- Reduction of `x` to `[0, 1/2]` by periodicity and symmetry. -/
private lemma dirR_reduce (x : ℝ) : ∃ y, 0 ≤ y ∧ y ≤ 1 / 2 ∧ (Int.fract x ≠ 0 → 0 < y) ∧
    ∀ N, ‖dirR N x‖ = ‖dirR N y‖ := by
  have hx : x = Int.fract x + ⌊x⌋ := (Int.fract_add_floor x).symm
  have hper : ∀ N, dirR N x = dirR N (Int.fract x) := fun N => by
    conv_lhs => rw [hx]
    exact dirR_add_int N _ _
  set y := Int.fract x with hy
  have hy0 : 0 ≤ y := Int.fract_nonneg x
  have hy1 : y < 1 := Int.fract_lt_one x
  rcases le_total y (1 / 2) with h | h
  · exact ⟨y, hy0, h, fun hne => lt_of_le_of_ne hy0 (Ne.symm hne), fun N => by rw [hper]⟩
  · refine ⟨1 - y, by linarith, by linarith, fun _ => by linarith, fun N => ?_⟩
    have hne : Int.fract (1 - y) ≠ 0 := by
      rw [Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]
      linarith
    rw [hper, show y = -(1 - y) + ((1 : ℤ) : ℝ) by push_cast; ring, dirR_add_int, dirR_neg N hne,
      norm_neg]
    congr 2; ring

private lemma norm_dirR_le (N : ℕ) (x : ℝ) : ‖dirR N x‖ ≤ 1 := by
  obtain ⟨y, hy0, hy1, -, hy⟩ := dirR_reduce x
  rw [hy N]
  rcases hy0.eq_or_lt with h | h
  · subst h
    simp [dirR, dirG_zero]
    norm_num
  by_cases hc : 1 ≤ (2 * N + 1) * π * y
  · refine (norm_dirR_le_of_mem N h hy1).trans ?_
    rw [div_le_one (by positivity)]; exact hc
  · push Not at hc
    have hfl : ⌊y⌋ = 0 := by rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
    have e : dirR N y = (dirG N y - y) + ((y : ℂ) - 1 / 2) := by
      simp only [dirR, hfl]; push_cast; ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    have h1 := norm_dirG_sub_le N y
    have h2 : ‖((y : ℂ) - 1 / 2)‖ ≤ 1 / 2 := by
      rw [show ((y : ℂ) - 1 / 2) = ((y - 1 / 2 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
        Real.norm_eq_abs, abs_le]
      constructor <;> linarith
    rw [abs_of_pos h] at h1
    have h3 : 2 * N * y ≤ 1 / 2 := by
      have hπ : 3 < π := Real.pi_gt_three
      nlinarith
    linarith

private lemma tendsto_dirR {x : ℝ} (hx : Int.fract x ≠ 0) :
    Filter.Tendsto (fun N : ℕ => dirR N x) Filter.atTop (nhds 0) := by
  obtain ⟨y, -, hy1, hpos, hy⟩ := dirR_reduce x
  have hy0 := hpos hx
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp only [hy]
  have hlim : Filter.Tendsto (fun N : ℕ => 1 / ((2 * N + 1) * π * y)) Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun N : ℕ => (2 * (N : ℝ) + 1) * π *
        y) Filter.atTop Filter.atTop := by
      refine Filter.Tendsto.atTop_mul_const (by positivity) (Filter.Tendsto.atTop_mul_const
        Real.pi_pos ?_)
      exact Filter.tendsto_atTop_add_const_right _ _
        (Filter.Tendsto.const_mul_atTop two_pos tendsto_natCast_atTop_atTop)
    have h2 := h1.inv_tendsto_atTop
    refine h2.congr fun N => ?_
    simp only [Pi.inv_apply, one_div]
  exact squeeze_zero (fun N => norm_nonneg _) (fun N => norm_dirR_le_of_mem N hy0 hy1) hlim

/- The exact summation formula with the truncated Fourier series of the sawtooth. -/
private lemma sum_eq_integral_dirK {F F' : ℝ → ℂ} (hF : ∀ x, HasDerivAt F (F' x) x)
    (hF' : Continuous F') {a b : ℝ} (hab : a ≤ b) (N : ℕ) :
    ∑ n ∈ Finset.Ioc ⌊a⌋ ⌊b⌋, F n = (∫ x in a..b, F x * dirK N x) - F b * dirR N b +
      F a * dirR N a + ∫ x in a..b, F' x * dirR N x := by
  have hK : Continuous (dirK N) := by unfold dirK ec; fun_prop
  have hGc : Continuous (dirG N) :=
    continuous_iff_continuousAt.2 fun x => (hasDerivAt_dirG N x).continuousAt
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := a) (b := b)
    (fun x _ => hF x) (fun x _ => hasDerivAt_dirG N x) (hF'.intervalIntegrable _ _)
    (hK.intervalIntegrable _ _)
  have hfloor := integral_deriv_mul_floor hF hF' _ hab rfl
  have hI1 : IntervalIntegrable (fun x => F' x * dirG N x) MeasureTheory.volume a b :=
    (hF'.mul hGc).intervalIntegrable _ _
  have hI2 := intervalIntegrable_mul_floor hF' a b
  have hI3 : IntervalIntegrable (fun x => F' x * (1 / 2 : ℂ)) MeasureTheory.volume a b :=
    (hF'.mul continuous_const).intervalIntegrable _ _
  have hsplit : ∫ x in a..b, F' x * dirR N x = (∫ x in a..b, F' x * dirG N x) -
      (∫ x in a..b, F' x * (⌊x⌋ : ℂ)) - ∫ x in a..b, F' x * (1 / 2 : ℂ) := by
    rw [← intervalIntegral.integral_sub hI1 hI2, ← intervalIntegral.integral_sub (hI1.sub hI2) hI3]
    refine intervalIntegral.integral_congr fun x _ => ?_
    simp only [dirR]; ring
  have hhalf : ∫ x in a..b, F' x * (1 / 2 : ℂ) = (F b - F a) * (1 / 2) := by
    rw [intervalIntegral.integral_mul_const,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hF x) (hF'.intervalIntegrable _ _)]
  rw [hsplit, hhalf, hfloor, hibp]
  simp only [dirR]
  ring

/- For a phase of class `C²` with `f'' ≥ 0` on `[a, b]`, `a ≤ b`, and `ν` strictly below or
strictly above `f'` on `[a, b]` (no stationary point): the integral differs from its boundary terms
by at most `1/(2π)` times the variation of `1 / (f' - ν)`. -/
private lemma integral_far {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) {a b ν : ℝ} (hab : a ≤ b)
    (h2 : ∀ x ∈ Set.Icc a b, 0 ≤ deriv (deriv f) x)
    (hsign : (∀ x ∈ Set.Icc a b, ν < deriv f x) ∨ (∀ x ∈ Set.Icc a b, deriv f x < ν)) :
    ‖(∫ x in a..b, cexp (2 * π * (f x - ν * x) * I)) -
      (cexp (2 * π * (f b - ν * b) * I) * ((1 / (2 * π * (deriv f b - ν)) : ℝ) : ℂ) * (-I) -
        cexp (2 * π * (f a - ν * a) * I) * ((1 / (2 * π * (deriv f a - ν)) : ℝ) : ℂ) * (-I))‖ ≤
      (1 / (2 * π)) * (1 / (deriv f a - ν) - 1 / (deriv f b - ν)) := by
  have hd0 : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hd1 : Differentiable ℝ (deriv f) := (hf.iterate_deriv' 1 1).differentiable (by norm_num)
  have hc2 : Continuous (deriv (deriv f)) := (hf.iterate_deriv' 0 2).continuous
  have h2π : 0 < 2 * π := by positivity
  have hne : ∀ x ∈ Set.Icc a b, deriv f x - ν ≠ 0 := fun x hx => by
    rcases hsign with h | h
    · exact (sub_pos.mpr (h x hx)).ne'
    · exact (sub_neg.mpr (h x hx)).ne
  set ψ : ℝ → ℂ := fun x => ((2 * π * (f x - ν * x) : ℝ) : ℂ) * I with hψ
  set ψ' : ℝ → ℂ := fun x => ((2 * π * (deriv f x - ν) : ℝ) : ℂ) * I with hψ'
  set r : ℝ → ℝ := fun x => 1 / (2 * π * (deriv f x - ν)) with hr
  set r' : ℝ → ℝ := fun x => -(2 * π * deriv (deriv f) x) / (2 * π * (deriv f x - ν)) ^ 2 with hr'
  have hψd : ∀ x, HasDerivAt ψ (ψ' x) x := by
    intro x
    have h1 : HasDerivAt (fun x => 2 * π * (f x - ν * x)) (2 * π * (deriv f x - ν)) x := by
      have := ((hd0 x).hasDerivAt.sub ((hasDerivAt_id' x).const_mul ν)).const_mul (2 * π)
      exact this.congr_deriv (by ring)
    exact h1.ofReal_comp.mul_const I
  have hd1c : Continuous (deriv f) := hd1.continuous
  have hψ'c : Continuous ψ' := by
    simp only [hψ']
    exact (Complex.continuous_ofReal.comp (continuous_const.mul (hd1c.sub continuous_const))).mul
      continuous_const
  have hrd : ∀ x ∈ Set.Icc a b, HasDerivAt r (r' x) x := by
    intro x hx
    have h1 : HasDerivAt (fun x => 2 * π * (deriv f x - ν)) (2 * π * deriv (deriv f) x) x :=
      ((hd1 x).hasDerivAt.sub_const ν).const_mul (2 * π)
    have h0 : 2 * π * (deriv f x - ν) ≠ 0 := mul_ne_zero h2π.ne' (hne x hx)
    have := h1.fun_inv h0
    simp only [hr, hr', one_div]
    exact this
  have hr'c : ContinuousOn r' (Set.Icc a b) := by
    simp only [hr']
    refine ContinuousOn.div (continuous_const.mul hc2).neg.continuousOn
      ((continuous_const.mul (hd1c.sub continuous_const)).pow 2).continuousOn fun x hx =>
      pow_ne_zero 2 (mul_ne_zero h2π.ne' (hne x hx))
  -- the complex weight `h = r · (-i)`, with `h ψ' = 1` on `[a, b]`
  set h : ℝ → ℂ := fun x => (r x : ℂ) * (-I) with hh
  set h' : ℝ → ℂ := fun x => (r' x : ℂ) * (-I) with hh'
  have hhd : ∀ x ∈ Set.Icc a b, HasDerivAt h (h' x) x := fun x hx =>
    ((hrd x hx).ofReal_comp).mul_const (-I)
  have hh'c : ContinuousOn h' (Set.Icc a b) :=
    (Complex.continuous_ofReal.comp_continuousOn hr'c).mul continuousOn_const
  have hparts := MathlibExt.Analysis.OscillatoryIntegral.Internal.integral_add_mul_cexp hab hψd hψ'c
    hhd hh'c
  have hone : ∫ x in a..b, h x * ψ' x * cexp (ψ x) = ∫ x in a..b, cexp (2 * π * (f x - ν * x) *
      I) := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [Set.uIcc_of_le hab] at hx
    have h0 : (2 * π * (deriv f x - ν) : ℝ) ≠ 0 := mul_ne_zero h2π.ne' (hne x hx)
    have h0' : ((2 * π * (deriv f x - ν) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h0
    simp only [hh, hr, hψ', hψ]
    have e : ((1 / (2 * π * (deriv f x - ν)) : ℝ) : ℂ) * -I * (((2 * π * (deriv f x - ν)) : ℝ) *
        I) = 1 := by
      have hd : ((deriv f x : ℝ) : ℂ) - (ν : ℂ) ≠ 0 := by
        have : ((deriv f x - ν : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hne x hx
        push_cast at this; exact this
      push_cast
      field_simp
      rw [Complex.I_sq]; field_simp
    rw [e, one_mul]
    congr 1; push_cast; ring
  rw [hone] at hparts
  have heq : (∫ x in a..b, cexp (2 * π * (f x - ν * x) * I)) -
      (cexp (2 * π * (f b - ν * b) * I) * ((1 / (2 * π * (deriv f b - ν)) : ℝ) : ℂ) * (-I) -
        cexp (2 * π * (f a - ν * a) * I) * ((1 / (2 * π * (deriv f a - ν)) : ℝ) : ℂ) * (-I)) =
      -∫ x in a..b, h' x * cexp (ψ x) := by
    have e1 : ∀ y, cexp (2 * π * (f y - ν * y) * I) = cexp (ψ y) := fun y => by
      simp only [hψ]; push_cast; ring_nf
    rw [e1 a, e1 b]
    have e2 : h b * cexp (ψ b) - h a * cexp (ψ a) = cexp (ψ b) * ((1 / (2 * π * (deriv f b - ν)) :
        ℝ) : ℂ) * (-I) -
        cexp (ψ a) * ((1 / (2 * π * (deriv f a - ν)) : ℝ) : ℂ) * (-I) := by
      simp only [hh, hr]; ring
    rw [← e2, ← hparts]; ring
  rw [heq, norm_neg]
  -- bound the remaining integral by the variation of `r`
  have hbound : ∀ x ∈ Set.Ioc a b, ‖h' x * cexp (ψ x)‖ ≤ -r' x := by
    intro x hx
    have hxI : x ∈ Set.Icc a b := ⟨hx.1.le, hx.2⟩
    have hr'n : r' x ≤ 0 := by
      simp only [hr']
      exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [h2 x hxI]) (sq_nonneg _)
    rw [norm_mul, hψ, Complex.norm_exp_ofReal_mul_I, mul_one, hh', norm_mul, Complex.norm_real,
      norm_neg, Complex.norm_I, mul_one, Real.norm_eq_abs, abs_of_nonpos hr'n]
  have hI := intervalIntegral.norm_integral_le_of_norm_le (μ := MeasureTheory.volume) hab
    (MeasureTheory.ae_of_all _ hbound) (hr'c.intervalIntegrable_of_Icc hab).neg
  refine hI.trans (le_of_eq ?_)
  rw [intervalIntegral.integral_neg, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x hx => hrd x (by rwa [Set.uIcc_of_le hab] at hx)) (hr'c.intervalIntegrable_of_Icc hab)]
  simp only [hr]
  field_simp
  ring

/- `∑_{p ≤ j < L} 1/j² ≤ 2` for `1 ≤ p`. -/
private lemma sum_inv_sq_le {p : ℕ} (hp : 1 ≤ p) (L : ℕ) :
    ∑ j ∈ Finset.Ico p L, 1 / (j : ℝ) ^ 2 ≤ 2 := by
  have h : ∀ j ∈ Finset.Ico p L, 1 / (j : ℝ) ^ 2 ≤ 2 * (1 / j - 1 / (j + 1)) := by
    intro j hj
    have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast le_trans hp (Finset.mem_Ico.mp hj).1
    rw [show 2 * (1 / (j : ℝ) - 1 / (j + 1)) = 2 / (j * (j + 1)) by field_simp; ring]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  refine (Finset.sum_le_sum h).trans ?_
  rw [← Finset.mul_sum]
  rcases le_or_gt L p with hLp | hLp
  · rw [Finset.Ico_eq_empty_of_le hLp]; simp
  have htel : ∀ m : ℕ, ∑ j ∈ Finset.Ico p (p + m), (1 / (j : ℝ) - 1 / (j + 1)) =
      1 / p - 1 / ((p + m : ℕ) : ℝ) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [← add_assoc, Finset.sum_Ico_succ_top (by omega), ih]
      push_cast; ring
  have ht : ∑ j ∈ Finset.Ico p L, (1 / (j : ℝ) - 1 / (j + 1)) = 1 / p - 1 / L := by
    have := htel (L - p)
    rwa [Nat.add_sub_cancel' hLp.le] at this
  rw [ht]
  have : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have : 0 < (1 : ℝ) / L := by positivity
  have : 1 / (p : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  linarith

/- `∑_{1 ≤ j < p} 1/j ≤ 1 + log p` for `1 ≤ p`. -/
private lemma sum_inv_Ico_le {p : ℕ} (hp : 1 ≤ p) :
    ∑ j ∈ Finset.Ico 1 p, 1 / (j : ℝ) ≤ 1 + Real.log p := by
  have h1 : ∑ j ∈ Finset.Ico 1 p, 1 / (j : ℝ) = (harmonic (p - 1) : ℝ) := by
    rw [harmonic_eq_sum_Icc, Rat.cast_sum, ← Finset.Ico_add_one_right_eq_Icc,
      Nat.sub_add_cancel hp]
    simp
  rw [h1]
  refine (harmonic_le_one_add_log _).trans ?_
  rcases Nat.eq_zero_or_pos (p - 1) with h | h
  · rw [h]; simp only [Nat.cast_zero, Real.log_zero, add_zero]
    have := Real.log_nonneg (show (1 : ℝ) ≤ p by exact_mod_cast hp); linarith
  · have := Real.log_le_log (show (0 : ℝ) < ((p - 1 : ℕ) : ℝ) by exact_mod_cast h)
      (show ((p - 1 : ℕ) : ℝ) ≤ p by exact_mod_cast Nat.sub_le p 1)
    linarith

/- For `1 ≤ c`, `0 ≤ D` and `n : ℕ`:
`∑_{0 ≤ j < n} (1/(c + j) - 1/(c + D + j)) ≤ 1 + log (D + 2)`. -/
private lemma sum_variation_le {c D : ℝ} (hc : 1 ≤ c) (hD : 0 ≤ D) (n : ℕ) :
    ∑ j ∈ Finset.range n, (1 / (c + j) - 1 / (c + D + j)) ≤ 1 + Real.log (D + 2) := by
  set K : ℕ := ⌈D⌉₊ with hK
  have hKD : D ≤ K := Nat.le_ceil D
  have hKD1 : (K : ℝ) ≤ D + 1 := (Nat.ceil_lt_add_one hD).le
  set g : ℕ → ℝ := fun j => 1 / (c + j) with hg
  have hg0 : ∀ j, 0 ≤ g j := fun j => by simp only [hg]; positivity
  have h1 : ∀ j ∈ Finset.range n, 1 / (c + j) - 1 / (c + D + j) ≤ g j - g (j + K) := by
    intro j _
    simp only [hg]; push_cast
    have : 1 / (c + (j + K)) ≤ 1 / (c + D + j) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    linarith
  refine (Finset.sum_le_sum h1).trans ?_
  rw [Finset.sum_sub_distrib]
  have h2 : ∑ j ∈ Finset.range n, g j ≤ ∑ j ∈ Finset.range (K + n), g j :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega : n ≤ K + n))
      fun j _ _ => hg0 j
  rw [Finset.sum_range_add] at h2
  have h3 : ∑ j ∈ Finset.range n, g (j + K) = ∑ j ∈ Finset.range n, g (K + j) := by
    simp only [add_comm]
  have h4 : ∑ j ∈ Finset.range K, g j ≤ 1 + Real.log (D + 2) := by
    have h5 : ∑ j ∈ Finset.range K, g j ≤ ∑ j ∈ Finset.Ico 1 (K + 1), 1 / (j : ℝ) := by
      rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
      refine Finset.sum_le_sum fun j _ => ?_
      simp only [hg]; push_cast
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    refine h5.trans ((sum_inv_Ico_le (by omega)).trans ?_)
    have : Real.log ((K + 1 : ℕ) : ℝ) ≤ Real.log (D + 2) :=
      Real.log_le_log (by positivity) (by push_cast; linarith)
    linarith
  have hg0' : 0 ≤ ∑ j ∈ Finset.range n, g (j + K) := Finset.sum_nonneg fun j _ => hg0 _
  linarith

/- The sine sums `∑_{1 ≤ j < L} (e(jx) - e(-jx)) / j` are bounded by `3π`. -/
private lemma norm_sine_sum_le (x : ℝ) (L : ℕ) :
    ‖∑ j ∈ Finset.Ico 1 L, (ec (j * x) - ec (-(j * x))) * ((1 / (j : ℝ) : ℝ) : ℂ)‖ ≤ 3 * π := by
  rcases Nat.eq_zero_or_pos L with hL | hL
  · subst hL; simp; positivity
  have he : ∑ j ∈ Finset.Ico 1 L, (ec (j * x) - ec (-(j * x))) * ((1 / (j : ℝ) : ℝ) : ℂ) =
      2 * π * I * (dirG (L - 1) x - x) := by
    simp only [dirG, add_sub_cancel_left, Finset.mul_sum]
    rw [← Finset.Ico_add_one_right_eq_Icc, Nat.sub_add_cancel (show 1 ≤ L by omega)]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj0 : (j : ℂ) ≠ 0 := by
      have : 1 ≤ j := (Finset.mem_Ico.mp hj).1
      exact_mod_cast (by omega : j ≠ 0)
    have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    push_cast
    field_simp
  rw [he, norm_mul]
  have h1 : ‖(2 * π * I : ℂ)‖ = 2 * π := by
    rw [norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Complex.norm_ofNat,
      Real.norm_of_nonneg Real.pi_pos.le, mul_one]
  have h2 : ‖dirG (L - 1) x - x‖ ≤ 3 / 2 := by
    have e : dirG (L - 1) x - x = dirR (L - 1) x + (((⌊x⌋ : ℝ) + 1 / 2 - x : ℝ) : ℂ) := by
      simp only [dirR]; push_cast; ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    have h3 := norm_dirR_le (L - 1) x
    have h4 : ‖((((⌊x⌋ : ℝ) + 1 / 2 - x : ℝ) : ℂ))‖ ≤ 1 / 2 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
      have := Int.floor_le x
      have := Int.lt_floor_add_one x
      constructor <;> linarith
    linarith
  rw [h1]
  nlinarith [Real.pi_pos]

/- Pairing the dual frequencies on both sides of a boundary point. -/
private lemma pair_main {x θ : ℝ} {p q L : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hpL : p ≤ L) (hqL : q ≤ L)
    (hθ : |θ| ≤ 1) (hθp : ∀ j ∈ Finset.Ico p L, 1 ≤ (j : ℝ) - θ)
    (hθq : ∀ j ∈ Finset.Ico q L, 1 ≤ θ + j) :
    ‖∑ j ∈ Finset.Ico p L, ec (-(j * x)) * ((1 / (θ - j) : ℝ) : ℂ) +
      ∑ j ∈ Finset.Ico q L, ec (j * x) * ((1 / (θ + j) : ℝ) : ℂ)‖ ≤
      10 + 3 * π + Real.log p + Real.log q := by
  -- replace `1/(θ ∓ j)` by `∓1/j`
  have hE1 : ‖∑ j ∈ Finset.Ico p L, ec (-(j * x)) * ((1 / (θ - j) : ℝ) : ℂ) -
      ∑ j ∈ Finset.Ico p L, ec (-(j * x)) * ((-(1 / (j : ℝ)) : ℝ) : ℂ)‖ ≤ 4 := by
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    have h : ∀ j ∈ Finset.Ico p L, ‖ec (-(j * x)) * ((1 / (θ - j) : ℝ) : ℂ) -
        ec (-(j * x)) * ((-(1 / (j : ℝ)) : ℝ) : ℂ)‖ ≤ 2 * (1 / (j : ℝ) ^ 2) := by
      intro j hj
      have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast le_trans hp (Finset.mem_Ico.mp hj).1
      have hjt := hθp j hj
      have hθ1 := (abs_le.mp hθ)
      rw [← mul_sub, norm_mul, norm_ec, one_mul, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs]
      have e : 1 / (θ - j) - -(1 / (j : ℝ)) = θ / (j * (θ - j)) := by
        have : θ - j ≠ 0 := by linarith
        field_simp; ring
      rw [e, abs_div, abs_mul, abs_of_pos (by linarith : (0 : ℝ) < j),
        abs_of_neg (by linarith : θ - j < 0)]
      have hj2 : (j : ℝ) / 2 ≤ j - θ := by
        rcases le_or_gt (j : ℝ) 2 with h2 | h2
        · linarith
        · linarith
      rw [div_le_iff₀ (by nlinarith)]
      have : 2 * (1 / (j : ℝ) ^ 2) * (j * -(θ - j)) = 2 * (j - θ) / j := by
        field_simp; try ring
      rw [this, le_div_iff₀ (by linarith)]
      nlinarith [abs_nonneg θ]
    refine (Finset.sum_le_sum h).trans ?_
    rw [← Finset.mul_sum]
    linarith [sum_inv_sq_le hp L]
  have hE2 : ‖∑ j ∈ Finset.Ico q L, ec (j * x) * ((1 / (θ + j) : ℝ) : ℂ) -
      ∑ j ∈ Finset.Ico q L, ec (j * x) * ((1 / (j : ℝ) : ℝ) : ℂ)‖ ≤ 4 := by
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    have h : ∀ j ∈ Finset.Ico q L, ‖ec (j * x) * ((1 / (θ + j) : ℝ) : ℂ) -
        ec (j * x) * ((1 / (j : ℝ) : ℝ) : ℂ)‖ ≤ 2 * (1 / (j : ℝ) ^ 2) := by
      intro j hj
      have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast le_trans hq (Finset.mem_Ico.mp hj).1
      have hjt := hθq j hj
      have hθ1 := (abs_le.mp hθ)
      rw [← mul_sub, norm_mul, norm_ec, one_mul, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs]
      have e : 1 / (θ + j) - 1 / (j : ℝ) = -θ / (j * (θ + j)) := by
        have : θ + j ≠ 0 := by linarith
        field_simp; ring
      rw [e, abs_div, abs_mul, abs_of_pos (by linarith : (0 : ℝ) < j),
        abs_of_pos (by linarith : 0 < θ + j), abs_neg]
      have hj2 : (j : ℝ) / 2 ≤ θ + j := by
        rcases le_or_gt (j : ℝ) 2 with h2 | h2
        · linarith
        · linarith
      rw [div_le_iff₀ (by nlinarith)]
      have : 2 * (1 / (j : ℝ) ^ 2) * (j * (θ + j)) = 2 * (θ + j) / j := by
        field_simp; try ring
      rw [this, le_div_iff₀ (by linarith)]
      nlinarith [abs_nonneg θ]
    refine (Finset.sum_le_sum h).trans ?_
    rw [← Finset.mul_sum]
    linarith [sum_inv_sq_le hq L]
  -- the main terms
  have hsplit1 := Finset.sum_Ico_consecutive (fun j : ℕ => ec (-(j * x)) * ((1 / (j : ℝ) : ℝ) : ℂ))
    hp hpL
  have hsplit2 := Finset.sum_Ico_consecutive (fun j : ℕ => ec (j * x) * ((1 / (j : ℝ) : ℝ) :
      ℂ)) hq hqL
  have hmain : ∑ j ∈ Finset.Ico p L, ec (-(j * x)) * ((-(1 / (j : ℝ)) : ℝ) : ℂ) +
      ∑ j ∈ Finset.Ico q L, ec (j * x) * ((1 / (j : ℝ) : ℝ) : ℂ) =
      ∑ j ∈ Finset.Ico 1 L, (ec (j * x) - ec (-(j * x))) * ((1 / (j : ℝ) : ℝ) : ℂ) +
        ∑ j ∈ Finset.Ico 1 p, ec (-(j * x)) * ((1 / (j : ℝ) : ℝ) : ℂ) -
        ∑ j ∈ Finset.Ico 1 q, ec (j * x) * ((1 / (j : ℝ) : ℝ) : ℂ) := by
    have e1 : ∑ j ∈ Finset.Ico 1 L, (ec (j * x) - ec (-(j * x))) * ((1 / (j : ℝ) : ℝ) : ℂ) =
        ∑ j ∈ Finset.Ico 1 L, ec (j * x) * ((1 / (j : ℝ) : ℝ) : ℂ) -
          ∑ j ∈ Finset.Ico 1 L, ec (-(j * x)) * ((1 / (j : ℝ) : ℝ) : ℂ) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      push_cast; ring
    rw [e1, ← hsplit1, ← hsplit2]
    have e2 : ∑ j ∈ Finset.Ico p L, ec (-(j * x)) * ((-(1 / (j : ℝ)) : ℝ) : ℂ) =
        -∑ j ∈ Finset.Ico p L, ec (-(j * x)) * ((1 / (j : ℝ) : ℝ) : ℂ) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      push_cast; ring
    rw [e2]; ring
  have hH1 : ‖∑ j ∈ Finset.Ico 1 p, ec (-(j * x)) * ((1 / (j : ℝ) : ℝ) : ℂ)‖ ≤ 1 + Real.log p := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j hj => ?_).trans (sum_inv_Ico_le hp))
    rw [norm_mul, norm_ec, one_mul]
    have : (0 : ℝ) ≤ 1 / (j : ℝ) := by positivity
    rw [Complex.norm_real, Real.norm_of_nonneg this]
  have hH2 : ‖∑ j ∈ Finset.Ico 1 q, ec (j * x) * ((1 / (j : ℝ) : ℝ) : ℂ)‖ ≤ 1 + Real.log q := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j hj => ?_).trans (sum_inv_Ico_le hq))
    rw [norm_mul, norm_ec, one_mul]
    have : (0 : ℝ) ≤ 1 / (j : ℝ) := by positivity
    rw [Complex.norm_real, Real.norm_of_nonneg this]
  have hS := norm_sine_sum_le x L
  set A1 := ∑ j ∈ Finset.Ico p L, ec (-(j * x)) * ((1 / (θ - j) : ℝ) : ℂ)
  set A2 := ∑ j ∈ Finset.Ico q L, ec (j * x) * ((1 / (θ + j) : ℝ) : ℂ)
  set B1 := ∑ j ∈ Finset.Ico p L, ec (-(j * x)) * ((-(1 / (j : ℝ)) : ℝ) : ℂ)
  set B2 := ∑ j ∈ Finset.Ico q L, ec (j * x) * ((1 / (j : ℝ) : ℝ) : ℂ)
  have hdec : A1 + A2 = (A1 - B1) + (A2 - B2) + (B1 + B2) := by ring
  rw [hdec, hmain]
  have n1 := norm_add_le ((A1 - B1) + (A2 - B2)) (∑ j ∈ Finset.Ico 1 L, (ec (j * x) - ec (-(j *
      x))) *
    ((1 / (j : ℝ) : ℝ) : ℂ) + ∑ j ∈ Finset.Ico 1 p, ec (-(j * x)) * ((1 / (j : ℝ) : ℝ) : ℂ) -
    ∑ j ∈ Finset.Ico 1 q, ec (j * x) * ((1 / (j : ℝ) : ℝ) : ℂ))
  have n2 := norm_add_le (A1 - B1) (A2 - B2)
  have n3 := norm_sub_le (∑ j ∈ Finset.Ico 1 L, (ec (j * x) - ec (-(j * x))) *
    ((1 / (j : ℝ) : ℝ) : ℂ) + ∑ j ∈ Finset.Ico 1 p, ec (-(j * x)) * ((1 / (j : ℝ) : ℝ) : ℂ))
    (∑ j ∈ Finset.Ico 1 q, ec (j * x) * ((1 / (j : ℝ) : ℝ) : ℂ))
  have n4 := norm_add_le (∑ j ∈ Finset.Ico 1 L, (ec (j * x) - ec (-(j * x))) *
    ((1 / (j : ℝ) : ℝ) : ℂ)) (∑ j ∈ Finset.Ico 1 p, ec (-(j * x)) * ((1 / (j : ℝ) : ℝ) : ℂ))
  linarith

/- Reindexing sums over the integers of `[u, w]` by natural `j`: `ν = c + j` when `c ≤ u`, and
`ν = c - j` when `w ≤ c`. -/
private lemma sum_Icc_shift_pos {M : Type*} [AddCommMonoid M] (u w c : ℤ) (huc : c ≤ u)
    (g : ℤ → M) :
    ∑ ν ∈ Finset.Icc u w, g ν = ∑ j ∈ Finset.Ico (u - c).toNat (w - c + 1).toNat, g (c + j) := by
  refine Finset.sum_bij' (fun ν _ => (ν - c).toNat) (fun j _ => c + j) ?_ ?_ ?_ ?_ ?_
  · intro ν hν; simp only [Finset.mem_Icc] at hν; simp only [Finset.mem_Ico]; omega
  · intro j hj; simp only [Finset.mem_Ico] at hj; simp only [Finset.mem_Icc]; omega
  · intro ν hν; simp only [Finset.mem_Icc] at hν; omega
  · intro j _; omega
  · intro ν hν; simp only [Finset.mem_Icc] at hν; congr 1; omega

private lemma sum_Icc_shift_neg {M : Type*} [AddCommMonoid M] (u w c : ℤ) (hwc : w ≤ c)
    (g : ℤ → M) :
    ∑ ν ∈ Finset.Icc u w, g ν = ∑ j ∈ Finset.Ico (c - w).toNat (c - u + 1).toNat, g (c - j) := by
  refine Finset.sum_bij' (fun ν _ => (c - ν).toNat) (fun j _ => c - j) ?_ ?_ ?_ ?_ ?_
  · intro ν hν; simp only [Finset.mem_Icc] at hν; simp only [Finset.mem_Ico]; omega
  · intro j hj; simp only [Finset.mem_Ico] at hj; simp only [Finset.mem_Icc]; omega
  · intro ν hν; simp only [Finset.mem_Icc] at hν; omega
  · intro j _; omega
  · intro ν hν; simp only [Finset.mem_Icc] at hν; congr 1; omega

/- A tail of terms of size at most `2 / L`. -/
private lemma norm_tail_le {g : ℕ → ℂ} {r : ℕ → ℝ} {L M : ℕ} (hL : 1 ≤ L)
    (hg : ∀ j, ‖g j‖ ≤ 1) (hr : ∀ j ∈ Finset.Ico L M, |r j| ≤ 2 / L) :
    ‖∑ j ∈ Finset.Ico L M, g j * (r j : ℂ)‖ ≤ (M - L : ℕ) * (2 / L) := by
  refine (norm_sum_le _ _).trans ?_
  have h : ∀ j ∈ Finset.Ico L M, ‖g j * (r j : ℂ)‖ ≤ 2 / L := by
    intro j hj
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc ‖g j‖ * |r j| ≤ 1 * (2 / L) := mul_le_mul (hg j) (hr j hj) (abs_nonneg _) zero_le_one
      _ = 2 / L := one_mul _
  refine (Finset.sum_le_sum h).trans (le_of_eq ?_)
  rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]

/- The boundary sums at the right end, where `⌊f'(b)⌋ = 0`. -/
private lemma bsum_le {β x : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) {N : ℕ} {ka : ℤ} (hka : ka ≤ 1)
    (hN : 2 - ka ≤ N) :
    ‖∑ ν ∈ Finset.Icc (-(N : ℤ)) (ka - 2), ec (-(ν * x)) * ((1 / (β - ν) : ℝ) : ℂ) +
      ∑ ν ∈ Finset.Icc (2 : ℤ) N, ec (-(ν * x)) * ((1 / (β - ν) : ℝ) : ℂ)‖ ≤
      10 + 3 * π + Real.log 2 + Real.log ((2 - ka : ℤ) : ℝ) := by
  set A : ℕ := (2 - ka).toNat with hA
  have hA1 : 1 ≤ A := by omega
  have hAc : ((A : ℤ) : ℝ) = ((2 - ka : ℤ) : ℝ) := by rw [hA, Int.toNat_of_nonneg (by omega)]
  rw [sum_Icc_shift_neg _ _ 0 (by omega), sum_Icc_shift_pos _ _ 0 (by omega)]
  have e1 : (0 - (ka - 2)).toNat = A := by omega
  have e2 : (0 - -(N : ℤ) + 1).toNat = N + 1 := by omega
  have e3 : ((2 : ℤ) - 0).toNat = 2 := by omega
  have e4 : ((N : ℤ) - 0 + 1).toNat = N + 1 := by omega
  rw [e1, e2, e3, e4]
  have h1 : ∀ j ∈ Finset.Ico A (N + 1), ec (-(((0 - j : ℤ) : ℝ) * x)) * ((1 / (β - ((0 - j : ℤ) :
      ℝ)) : ℝ) : ℂ) =
      ec (j * x) * ((1 / (β + j) : ℝ) : ℂ) := by
    intro j _; push_cast; ring_nf
  have h2 : ∀ j ∈ Finset.Ico 2 (N + 1), ec (-(((0 + j : ℤ) : ℝ) * x)) * ((1 / (β - ((0 + j : ℤ) :
      ℝ)) : ℝ) : ℂ) =
      ec (-(j * x)) * ((1 / (β - j) : ℝ) : ℂ) := by
    intro j _; push_cast; ring_nf
  rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, add_comm]
  have := pair_main (x := x) (θ := β) (p := 2) (q := A) (L := N + 1) (by norm_num) hA1 (by omega)
    (by omega) (by rw [abs_le]; constructor <;> linarith)
    (fun j hj => by
      have : (2 : ℝ) ≤ j := by exact_mod_cast (Finset.mem_Ico.mp hj).1
      linarith)
    (fun j hj => by
      have : (1 : ℝ) ≤ j := by exact_mod_cast le_trans hA1 (Finset.mem_Ico.mp hj).1
      linarith)
  rw [← hAc]
  push_cast at this ⊢
  exact this

/- The boundary sums at the left end. -/
private lemma asum_le {α x : ℝ} {ka : ℤ} (hka : ka = ⌈α⌉) (hka1 : ka ≤ 1) {N : ℕ}
    (hN : 6 * (2 - ka) ≤ N) :
    ‖∑ ν ∈ Finset.Icc (-(N : ℤ)) (ka - 2), ec (-(ν * x)) * ((1 / (α - ν) : ℝ) : ℂ) +
      ∑ ν ∈ Finset.Icc (2 : ℤ) N, ec (-(ν * x)) * ((1 / (α - ν) : ℝ) : ℂ)‖ ≤
      12 + 3 * π + Real.log 2 + Real.log ((2 - ka : ℤ) : ℝ) := by
  set θ : ℝ := α - ka with hθ
  have hθ0 : θ ≤ 0 := by have := Int.le_ceil α; rw [hθ, hka]; linarith
  have hθ1 : -1 < θ := by have := Int.ceil_lt_add_one α; rw [hθ, hka]; linarith
  set A : ℕ := (2 - ka).toNat with hA
  set P : ℕ := ((N : ℤ) - ka + 1).toNat with hP
  set Q : ℕ := ((N : ℤ) + ka + 1).toNat with hQ
  set L : ℕ := min P Q with hL
  have hA1 : 1 ≤ A := by omega
  have hAc : ((A : ℤ) : ℝ) = ((2 - ka : ℤ) : ℝ) := by rw [hA, Int.toNat_of_nonneg (by omega)]
  have hAL : A ≤ L := by omega
  have h2L : 2 ≤ L := by omega
  have hLP : L ≤ P := min_le_left _ _
  have hLQ : L ≤ Q := min_le_right _ _
  rw [sum_Icc_shift_neg _ _ ka (by omega), sum_Icc_shift_pos _ _ ka (by omega)]
  have e1 : (ka - (ka - 2)).toNat = 2 := by omega
  have e2 : (ka - -(N : ℤ) + 1).toNat = Q := by omega
  have e3 : ((2 : ℤ) - ka).toNat = A := rfl
  have e4 : ((N : ℤ) - ka + 1).toNat = P := rfl
  rw [e1, e2, e3, e4]
  have hfac : ∀ j : ℕ, ec (-(((ka - j : ℤ) : ℝ) * x)) = ec (-(ka * x)) * ec (j * x) := fun j => by
    rw [← ec_add]; congr 1; push_cast; ring
  have hfac' : ∀ j : ℕ, ec (-(((ka + j : ℤ) : ℝ) * x)) = ec (-(ka * x)) * ec (-(j *
      x)) := fun j => by
    rw [← ec_add]; congr 1; push_cast; ring
  have h1 : ∀ j ∈ Finset.Ico 2 Q, ec (-(((ka - j : ℤ) : ℝ) * x)) * ((1 / (α - ((ka - j : ℤ) : ℝ)) :
      ℝ) : ℂ) =
      ec (-(ka * x)) * (ec (j * x) * ((1 / (θ + j) : ℝ) : ℂ)) := by
    intro j _; rw [hfac, hθ]; push_cast; ring_nf
  have h2 : ∀ j ∈ Finset.Ico A P, ec (-(((ka + j : ℤ) : ℝ) * x)) * ((1 / (α - ((ka + j : ℤ) : ℝ)) :
      ℝ) : ℂ) =
      ec (-(ka * x)) * (ec (-(j * x)) * ((1 / (θ - j) : ℝ) : ℂ)) := by
    intro j _; rw [hfac', hθ]; push_cast; ring_nf
  rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, ← Finset.mul_sum, ← Finset.mul_sum,
    ← mul_add, norm_mul, norm_ec, one_mul]
  rw [← Finset.sum_Ico_consecutive _ hAL hLP, ← Finset.sum_Ico_consecutive _ h2L hLQ]
  have hpair := pair_main (x := x) (θ := θ) (p := A) (q := 2) (L := L) hA1 (by norm_num) hAL h2L
    (by rw [abs_le]; constructor <;> linarith)
    (fun j hj => by
      have : (1 : ℝ) ≤ j := by exact_mod_cast le_trans hA1 (Finset.mem_Ico.mp hj).1
      linarith)
    (fun j hj => by
      have : (2 : ℝ) ≤ j := by exact_mod_cast (Finset.mem_Ico.mp hj).1
      linarith)
  have hL0 : (2 : ℝ) ≤ L := by exact_mod_cast h2L
  have ht1 := norm_tail_le (g := fun j : ℕ => ec (-(j * x))) (r := fun j : ℕ => 1 / (θ - j))
    (L := L) (M := P) (by omega) (fun j => (norm_ec _).le) (fun j hj => by
      have hj : (L : ℝ) ≤ j := by exact_mod_cast (Finset.mem_Ico.mp hj).1
      rw [abs_div, abs_one, abs_of_neg (by linarith : θ - j < 0), div_le_div_iff₀ (by linarith)
        (by linarith)]
      linarith)
  have ht2 := norm_tail_le (g := fun j : ℕ => ec (j * x)) (r := fun j : ℕ => 1 / (θ + j))
    (L := L) (M := Q) (by omega) (fun j => (norm_ec _).le) (fun j hj => by
      have hj : (L : ℝ) ≤ j := by exact_mod_cast (Finset.mem_Ico.mp hj).1
      rw [abs_div, abs_one, abs_of_pos (by linarith : 0 < θ + j), div_le_div_iff₀ (by linarith)
        (by linarith)]
      linarith)
  have hcount : ((P - L : ℕ) : ℝ) * (2 / L) + ((Q - L : ℕ) : ℝ) * (2 / L) ≤ 2 := by
    have hc : (P - L : ℕ) + (Q - L : ℕ) ≤ 2 * A := by omega
    have hc' : ((P - L : ℕ) : ℝ) + ((Q - L : ℕ) : ℝ) ≤ 2 * A := by exact_mod_cast hc
    have hLA : (2 * A : ℝ) ≤ L := by
      have : 2 * A ≤ L := by omega
      exact_mod_cast this
    rw [← add_mul]
    calc (((P - L : ℕ) : ℝ) + ((Q - L : ℕ) : ℝ)) * (2 / L) ≤ L * (2 / L) :=
          mul_le_mul_of_nonneg_right (hc'.trans hLA) (by positivity)
      _ = 2 := by field_simp
  set S1 := ∑ j ∈ Finset.Ico A L, ec (-(j * x)) * ((1 / (θ - j) : ℝ) : ℂ)
  set S2 := ∑ j ∈ Finset.Ico 2 L, ec (j * x) * ((1 / (θ + j) : ℝ) : ℂ)
  set T1 := ∑ j ∈ Finset.Ico L P, ec (-(j * x)) * ((1 / (θ - j) : ℝ) : ℂ)
  set T2 := ∑ j ∈ Finset.Ico L Q, ec (j * x) * ((1 / (θ + j) : ℝ) : ℂ)
  have hdec : S2 + T2 + (S1 + T1) = (S1 + S2) + (T1 + T2) := by ring
  rw [hdec]
  have n1 := norm_add_le (S1 + S2) (T1 + T2)
  have n2 := norm_add_le T1 T2
  have hlogA : Real.log (A : ℝ) = Real.log ((2 - ka : ℤ) : ℝ) := by rw [← hAc]; norm_cast
  have hlog2 : Real.log ((2 : ℕ) : ℝ) = Real.log 2 := by norm_num
  linarith

/- The window of dual frequencies is symmetric. -/
private lemma sum_Icc_neg_symm (N : ℕ) (g : ℤ → ℂ) :
    ∑ ν ∈ Finset.Icc (-(N : ℤ)) N, g ν = ∑ ν ∈ Finset.Icc (-(N : ℤ)) N, g (-ν) := by
  refine Finset.sum_bij' (fun ν _ => -ν) (fun ν _ => -ν) ?_ ?_ ?_ ?_ ?_
  · intro ν hν; simp only [Finset.mem_Icc] at hν ⊢; omega
  · intro ν hν; simp only [Finset.mem_Icc] at hν ⊢; omega
  · intro ν _; simp
  · intro ν _; simp
  · intro ν _; simp

/- For continuous `F'`, `F'(x) R_N(x)` is interval integrable. -/
private lemma intervalIntegrable_mul_dirR {F' : ℝ → ℂ} (hF' : Continuous F') (N : ℕ) (u v : ℝ) :
    IntervalIntegrable (fun x => F' x * dirR N x) MeasureTheory.volume u v := by
  have hGc : Continuous (dirG N) :=
    continuous_iff_continuousAt.2 fun x => (hasDerivAt_dirG N x).continuousAt
  have h := (((hF'.mul hGc).intervalIntegrable u v).sub (intervalIntegrable_mul_floor hF' u v)).sub
    ((hF'.mul (continuous_const (y := (1 / 2 : ℂ)))).intervalIntegrable u v)
  refine h.congr fun x _ => ?_
  simp only [dirR, Pi.mul_apply]; ring

/- For continuous `F'` and `a ≤ b`, `∫_a^b F'(x) R_N(x) dx` tends to zero as `N → ∞`. -/
private lemma tendsto_integral_mul_dirR {F' : ℝ → ℂ} (hF' : Continuous F') {a b : ℝ} (hab : a ≤ b) :
    Filter.Tendsto (fun N : ℕ => ∫ x in a..b, F' x * dirR N x) Filter.atTop (nhds 0) := by
  have hlim := intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (μ := MeasureTheory.volume) (l := Filter.atTop) (a := a) (b := b)
    (F := fun (N : ℕ) x => F' x * dirR N x) (f := fun _ => (0 : ℂ)) (fun x => ‖F' x‖)
    (Filter.Eventually.of_forall fun N => by
      have h := intervalIntegrable_mul_dirR hF' N a b
      rw [Set.uIoc_of_le hab]
      exact h.1.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun N => MeasureTheory.ae_of_all _ fun x _ => by
      rw [norm_mul]
      calc ‖F' x‖ * ‖dirR N x‖ ≤ ‖F' x‖ * 1 :=
            mul_le_mul_of_nonneg_left (norm_dirR_le N x) (norm_nonneg _)
        _ = ‖F' x‖ := mul_one _)
    (hF'.norm.intervalIntegrable a b)
    (by
      have hnull : MeasureTheory.volume (Set.range (Int.cast : ℤ → ℝ)) = 0 :=
        (Set.countable_range _).measure_zero _
      have hae : ∀ᵐ x ∂MeasureTheory.volume, x ∉ Set.range (Int.cast : ℤ → ℝ) := by
        rw [MeasureTheory.ae_iff]
        have e : {a : ℝ | ¬a ∉ Set.range (Int.cast : ℤ → ℝ)} = Set.range (Int.cast : ℤ → ℝ) := by
          ext y; simp
        rw [e]; exact hnull
      filter_upwards [hae] with x hx _
      have hfr : Int.fract x ≠ 0 := by
        intro h
        apply hx
        exact ⟨⌊x⌋, by rw [Int.fract, sub_eq_zero] at h; exact h.symm⟩
      simpa using (tendsto_dirR hfr).const_mul (F' x))
  simpa using hlim

/- The boundary term of a dual frequency, factored. -/
private lemma bd_eq (f : ℝ → ℝ) (ν : ℤ) (y γ : ℝ) :
    cexp (2 * π * (f y - ν * y) * I) * ((1 / (2 * π * (γ - ν)) : ℝ) : ℂ) * (-I) =
      (-I) * ((1 / (2 * π) : ℝ) : ℂ) *
        (cexp (2 * π * f y * I) * (ec (-(ν * y)) * ((1 / (γ - ν) : ℝ) : ℂ))) := by
  have e : cexp (2 * π * (f y - ν * y) * I) = cexp (2 * π * f y * I) * ec (-(ν * y)) := by
    rw [ec, ← Complex.exp_add]; congr 1; push_cast; ring
  have e2 : ((1 / (2 * π * (γ - ν)) : ℝ) : ℂ) = ((1 / (2 * π) : ℝ) : ℂ) * ((1 / (γ - ν) : ℝ) :
      ℂ) := by
    rw [← Complex.ofReal_mul, one_div_mul_one_div]
  rw [e, e2]; ring

/- The dual frequencies far from `[f'(a), f'(b)]`, when `⌊f'(b)⌋ = 0`. -/
private lemma far_sum_le {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) {a b : ℝ} (hab : a ≤ b)
    (h2 : ∀ x ∈ Set.Icc a b, 0 ≤ deriv (deriv f) x)
    (hrange : ∀ x ∈ Set.Icc a b, deriv f a ≤ deriv f x ∧ deriv f x ≤ deriv f b)
    (hβ0 : 0 ≤ deriv f b) (hβ1 : deriv f b < 1) {N : ℕ} (hN : 6 * (2 - ⌈deriv f a⌉) ≤ N) :
    ‖(∑ ν ∈ Finset.Icc (-(N : ℤ)) (⌈deriv f a⌉ - 2), ∫ x in a..b, cexp (2 * π * (f x - ν * x) *
        I)) +
      ∑ ν ∈ Finset.Icc (2 : ℤ) N, ∫ x in a..b, cexp (2 * π * (f x - ν * x) * I)‖ ≤
      20 * (1 + Real.log (deriv f b - deriv f a + 2)) := by
  set α := deriv f a with hα
  set β := deriv f b with hβ
  set ka := ⌈α⌉ with hka
  have hαβ : α ≤ β := (hrange a ⟨le_rfl, hab⟩).2
  have hka1 : ka ≤ 1 := by rw [hka, Int.ceil_le]; push_cast; linarith
  have hkaα : (ka : ℝ) < α + 1 := Int.ceil_lt_add_one α
  have hαka : α ≤ ka := Int.le_ceil α
  have hka1' : (ka : ℝ) ≤ 1 := by exact_mod_cast hka1
  set Bd : ℤ → ℂ := fun ν =>
    cexp (2 * π * (f b - ν * b) * I) * ((1 / (2 * π * (β - ν)) : ℝ) : ℂ) * (-I) -
      cexp (2 * π * (f a - ν * a) * I) * ((1 / (2 * π * (α - ν)) : ℝ) : ℂ) * (-I) with hBd
  set V : ℤ → ℝ := fun ν => (1 / (2 * π)) * (1 / (α - ν) - 1 / (β - ν)) with hV
  have hfarL : ∀ ν ∈ Finset.Icc (-(N : ℤ)) (ka - 2),
      ‖(∫ x in a..b, cexp (2 * π * (f x - ν * x) * I)) - Bd ν‖ ≤ V ν := by
    intro ν hν
    have hν : (ν : ℝ) ≤ ka - 2 := by exact_mod_cast (Finset.mem_Icc.mp hν).2
    exact integral_far hf hab h2 (Or.inl fun x hx => by linarith [(hrange x hx).1])
  have hfarR : ∀ ν ∈ Finset.Icc (2 : ℤ) N,
      ‖(∫ x in a..b, cexp (2 * π * (f x - ν * x) * I)) - Bd ν‖ ≤ V ν := by
    intro ν hν
    have hν : (2 : ℝ) ≤ ν := by exact_mod_cast (Finset.mem_Icc.mp hν).1
    exact integral_far hf hab h2 (Or.inr fun x hx => by linarith [(hrange x hx).2])
  -- the variation sums
  have hVL : ∑ ν ∈ Finset.Icc (-(N : ℤ)) (ka - 2), V ν ≤ (1 / (2 * π)) * (1 + Real.log (β - α +
      2)) := by
    rw [sum_Icc_shift_neg _ _ (ka - 2) le_rfl, show (ka - 2 - (ka - 2)).toNat = 0 by omega,
      Finset.sum_Ico_eq_sum_range, Nat.sub_zero, ← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h := sum_variation_le (c := α - ka + 2) (D := β - α) (by linarith) (by linarith)
      (ka - 2 - -(N : ℤ) + 1).toNat
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_)) h
    push_cast; ring_nf
  have hVR : ∑ ν ∈ Finset.Icc (2 : ℤ) N, V ν ≤ (1 / (2 * π)) * (1 + Real.log (β - α + 2)) := by
    rw [sum_Icc_shift_pos _ _ 2 le_rfl, show ((2 : ℤ) - 2).toNat = 0 by omega,
      Finset.sum_Ico_eq_sum_range, Nat.sub_zero, ← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h := sum_variation_le (c := 2 - β) (D := β - α) (by linarith) (by linarith)
      ((N : ℤ) - 2 + 1).toNat
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_)) h
    push_cast
    simp only [zero_add]
    have e1 : α - (2 + (j : ℝ)) = -(2 - α + j) := by ring
    have e2 : β - (2 + (j : ℝ)) = -(2 - β + j) := by ring
    have e3 : 2 - β + (β - α) + (j : ℝ) = 2 - α + j := by ring
    rw [e1, e2, e3, one_div_neg_eq_neg_one_div, one_div_neg_eq_neg_one_div]
    ring
  -- the boundary sums
  have hBdsum : ∀ s : Finset ℤ, ∑ ν ∈ s, Bd ν = (-I) * ((1 / (2 * π) : ℝ) : ℂ) *
      (cexp (2 * π * f b * I) * ∑ ν ∈ s, ec (-(ν * b)) * ((1 / (β - ν) : ℝ) : ℂ) -
        cexp (2 * π * f a * I) * ∑ ν ∈ s, ec (-(ν * a)) * ((1 / (α - ν) : ℝ) : ℂ)) := by
    intro s
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ν _ => ?_
    simp only [hBd]
    rw [bd_eq, bd_eq]
    ring
  have hb := bsum_le (x := b) hβ0 hβ1 hka1 (by omega : 2 - ka ≤ N)
  have ha := asum_le (x := a) hka hka1 hN
  have hnF : ∀ y, ‖cexp (2 * π * f y * I)‖ = 1 := fun y => by
    rw [show (2 * π * f y * I : ℂ) = ((2 * π * f y : ℝ) : ℂ) * I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have hlogka : Real.log ((2 - ka : ℤ) : ℝ) ≤ Real.log (β - α + 2) := by
    apply Real.log_le_log (by push_cast; linarith) (by push_cast; linarith)
  have hlog2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
  have hlogD : 0 ≤ Real.log (β - α + 2) := Real.log_nonneg (by linarith)
  -- assemble
  set WL := Finset.Icc (-(N : ℤ)) (ka - 2)
  set WR := Finset.Icc (2 : ℤ) N
  have hgen : ∀ (u v : ℤ → ℂ), ∑ ν ∈ WL, u ν + ∑ ν ∈ WR, u ν = (∑ ν ∈ WL, v ν + ∑ ν ∈ WR, v ν) +
      (∑ ν ∈ WL, (u ν - v ν) + ∑ ν ∈ WR, (u ν - v ν)) := by
    intro u v
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]; ring
  rw [hgen _ Bd]
  have hB : ‖∑ ν ∈ WL, Bd ν + ∑ ν ∈ WR, Bd ν‖ ≤ (1 / (2 * π)) *
      ((10 + 3 * π + Real.log 2 + Real.log ((2 - ka : ℤ) : ℝ)) +
        (12 + 3 * π + Real.log 2 + Real.log ((2 - ka : ℤ) : ℝ))) := by
    rw [hBdsum, hBdsum]
    have e : (-I) * ((1 / (2 * π) : ℝ) : ℂ) *
        (cexp (2 * π * f b * I) * ∑ ν ∈ WL, ec (-(ν * b)) * ((1 / (β - ν) : ℝ) : ℂ) -
          cexp (2 * π * f a * I) * ∑ ν ∈ WL, ec (-(ν * a)) * ((1 / (α - ν) : ℝ) : ℂ)) +
        (-I) * ((1 / (2 * π) : ℝ) : ℂ) *
        (cexp (2 * π * f b * I) * ∑ ν ∈ WR, ec (-(ν * b)) * ((1 / (β - ν) : ℝ) : ℂ) -
          cexp (2 * π * f a * I) * ∑ ν ∈ WR, ec (-(ν * a)) * ((1 / (α - ν) : ℝ) : ℂ)) =
        (-I) * ((1 / (2 * π) : ℝ) : ℂ) *
        (cexp (2 * π * f b * I) * (∑ ν ∈ WL, ec (-(ν * b)) * ((1 / (β - ν) : ℝ) : ℂ) +
            ∑ ν ∈ WR, ec (-(ν * b)) * ((1 / (β - ν) : ℝ) : ℂ)) -
          cexp (2 * π * f a * I) * (∑ ν ∈ WL, ec (-(ν * a)) * ((1 / (α - ν) : ℝ) : ℂ) +
            ∑ ν ∈ WR, ec (-(ν * a)) * ((1 / (α - ν) : ℝ) : ℂ))) := by ring
    rw [e, norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul, hnF, hnF, one_mul, one_mul]
    exact add_le_add hb ha
  have hE : ‖∑ ν ∈ WL, ((∫ x in a..b, cexp (2 * π * (f x - ν * x) * I)) - Bd ν) +
      ∑ ν ∈ WR, ((∫ x in a..b, cexp (2 * π * (f x - ν * x) * I)) - Bd ν)‖ ≤
      (1 / (2 * π)) * (1 + Real.log (β - α + 2)) + (1 / (2 * π)) * (1 + Real.log (β - α + 2)) := by
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · exact (norm_sum_le _ _).trans ((Finset.sum_le_sum hfarL).trans hVL)
    · exact (norm_sum_le _ _).trans ((Finset.sum_le_sum hfarR).trans hVR)
  refine (norm_add_le _ _).trans ?_
  have hπ : 3 < π := Real.pi_gt_three
  have hinv : 1 / (2 * π) ≤ 1 / 6 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hinv0 : 0 ≤ 1 / (2 * π) := by positivity
  have k1 : (1 / (2 * π)) * (3 * π) = 3 / 2 := by field_simp
  have hB' : ‖∑ ν ∈ WL, Bd ν + ∑ ν ∈ WR, Bd ν‖ ≤ 3 + (1 / (2 * π)) *
      (22 + 2 * Real.log 2 + 2 * Real.log ((2 - ka : ℤ) : ℝ)) := by
    refine hB.trans (le_of_eq ?_)
    have : (1 / (2 * π)) * ((10 + 3 * π + Real.log 2 + Real.log ((2 - ka : ℤ) : ℝ)) +
        (12 + 3 * π + Real.log 2 + Real.log ((2 - ka : ℤ) : ℝ))) =
        2 * ((1 / (2 * π)) * (3 * π)) + (1 / (2 * π)) *
          (22 + 2 * Real.log 2 + 2 * Real.log ((2 - ka : ℤ) : ℝ)) := by ring
    rw [this, k1]; ring
  have hlast : (1 / (2 * π)) * (22 + 2 * Real.log 2 + 2 * Real.log ((2 - ka : ℤ) : ℝ)) ≤
      (1 / 6) * (24 + 2 * Real.log (β - α + 2)) := by
    have h0 : 0 ≤ 22 + 2 * Real.log 2 + 2 * Real.log ((2 - ka : ℤ) : ℝ) := by
      have : 0 ≤ Real.log ((2 - ka : ℤ) : ℝ) := Real.log_nonneg (by push_cast; linarith)
      have : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      linarith
    calc (1 / (2 * π)) * (22 + 2 * Real.log 2 + 2 * Real.log ((2 - ka : ℤ) : ℝ))
        ≤ (1 / 6) * (22 + 2 * Real.log 2 + 2 * Real.log ((2 - ka : ℤ) : ℝ)) :=
          mul_le_mul_of_nonneg_right hinv h0
      _ ≤ (1 / 6) * (24 + 2 * Real.log (β - α + 2)) := by gcongr; linarith
  have hE' : (1 / (2 * π)) * (1 + Real.log (β - α + 2)) ≤ (1 / 6) * (1 + Real.log (β - α + 2)) :=
    mul_le_mul_of_nonneg_right hinv (by linarith)
  linarith

/- Truncated Poisson summation when `⌊f'(b)⌋ = 0`. -/
private theorem tp_norm {f : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hf : ContDiff ℝ 2 f)
    (h2 : ∀ x ∈ Set.Icc a b, 0 ≤ deriv (deriv f) x) (hβ0 : 0 ≤ deriv f b) (hβ1 : deriv f b < 1) :
    ‖∑ n ∈ Finset.Ioc ⌊a⌋ ⌊b⌋, cexp (2 * π * f n * I) -
      ∑ ν ∈ Finset.Icc (⌈deriv f a⌉ - 1) 1, ∫ x in a..b, cexp (2 * π * (f x - ν * x) * I)‖ ≤
      23 * (1 + Real.log (deriv f b - deriv f a + 2)) := by
  have hd0 : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hd1 : Differentiable ℝ (deriv f) := (hf.iterate_deriv' 1 1).differentiable (by norm_num)
  have hmono : MonotoneOn (deriv f) (Set.Icc a b) :=
    monotoneOn_of_deriv_nonneg (convex_Icc a b) hd1.continuous.continuousOn hd1.differentiableOn
      fun x hx => h2 x (interior_subset hx)
  have hrange : ∀ x ∈ Set.Icc a b, deriv f a ≤ deriv f x ∧ deriv f x ≤ deriv f b := fun x hx =>
    ⟨hmono ⟨le_rfl, hab.le⟩ hx hx.1, hmono hx ⟨hab.le, le_rfl⟩ hx.2⟩
  have hαβ : deriv f a ≤ deriv f b := (hrange a ⟨le_rfl, hab.le⟩).2
  set ka := ⌈deriv f a⌉ with hka
  have hka1 : ka ≤ 1 := by rw [hka, Int.ceil_le]; push_cast; linarith
  set F : ℝ → ℂ := fun x => cexp (2 * π * f x * I) with hF
  set F' : ℝ → ℂ := fun x => cexp (2 * π * f x * I) * (2 * π * ((deriv f x : ℝ) : ℂ) * I) with hF'
  have hFd : ∀ x, HasDerivAt F (F' x) x := by
    intro x
    have h : HasDerivAt (fun x => 2 * (π : ℂ) * (f x : ℂ) * I) (2 * π * ((deriv f x : ℝ) : ℂ) *
        I) x :=
      (((hd0 x).hasDerivAt.ofReal_comp).const_mul (2 * (π : ℂ))).mul_const I
    exact h.cexp
  have hF'c : Continuous F' := by
    simp only [hF']
    have := hd0.continuous
    have := hd1.continuous
    fun_prop
  have hnF : ∀ y, ‖F y‖ = 1 := fun y => by
    simp only [hF]
    rw [show (2 * π * f y * I : ℂ) = ((2 * π * f y : ℝ) : ℂ) * I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  -- choose the truncation of the Fourier series
  have htend := tendsto_integral_mul_dirR hF'c hab.le
  have hev : ∀ᶠ N : ℕ in Filter.atTop, ‖∫ x in a..b, F' x * dirR N x‖ < 1 :=
    (tendsto_zero_iff_norm_tendsto_zero.mp htend).eventually (Iio_mem_nhds one_pos)
  obtain ⟨N, hN1, hN2⟩ := (hev.and (Filter.eventually_ge_atTop (6 * (2 - ka) + 2).toNat)).exists
  have hN2' : 6 * (2 - ka) + 2 ≤ (N : ℤ) := by omega
  -- the exact formula
  have hexact := sum_eq_integral_dirK hFd hF'c hab.le N
  have hdirK : ∀ x, F x * dirK N x =
      ∑ ν ∈ Finset.Icc (-(N : ℤ)) N, cexp (2 * π * (f x - ν * x) * I) := by
    intro x
    rw [← sum_Icc_int_eq_dirK, sum_Icc_neg_symm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ν _ => ?_
    simp only [hF, ec]
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hint : ∫ x in a..b, F x * dirK N x =
      ∑ ν ∈ Finset.Icc (-(N : ℤ)) N, ∫ x in a..b, cexp (2 * π * (f x - ν * x) * I) := by
    simp only [hdirK]
    refine intervalIntegral.integral_finsetSum fun ν _ => ?_
    exact (by have := hd0.continuous; fun_prop :
      Continuous fun x => cexp (2 * π * (f x - ν * x) * I)).intervalIntegrable _ _
  have hwin : ‖∑ n ∈ Finset.Ioc ⌊a⌋ ⌊b⌋, F n -
      ∑ ν ∈ Finset.Icc (-(N : ℤ)) N, ∫ x in a..b, cexp (2 * π * (f x - ν * x) * I)‖ ≤ 3 := by
    rw [hexact, hint]
    have e : (∑ ν ∈ Finset.Icc (-(N : ℤ)) N, ∫ x in a..b, cexp (2 * π * (f x - ν * x) * I)) -
        F b * dirR N b + F a * dirR N a + (∫ x in a..b, F' x * dirR N x) -
        ∑ ν ∈ Finset.Icc (-(N : ℤ)) N, ∫ x in a..b, cexp (2 * π * (f x - ν * x) * I) =
        -(F b * dirR N b) + F a * dirR N a + ∫ x in a..b, F' x * dirR N x := by ring
    rw [e]
    have n1 := norm_add_le (-(F b * dirR N b) + F a * dirR N a) (∫ x in a..b, F' x * dirR N x)
    have n2 := norm_add_le (-(F b * dirR N b)) (F a * dirR N a)
    rw [norm_neg, norm_mul, hnF] at n2
    rw [norm_mul, hnF] at n2
    have := norm_dirR_le N b
    have := norm_dirR_le N a
    linarith
  -- split the window
  have hsplitW : ∑ ν ∈ Finset.Icc (-(N : ℤ)) N, ∫ x in a..b, cexp (2 * π * (f x - ν * x) * I) =
      (∑ ν ∈ Finset.Icc (ka - 1) 1, ∫ x in a..b, cexp (2 * π * (f x - ν * x) * I)) +
      ((∑ ν ∈ Finset.Icc (-(N : ℤ)) (ka - 2), ∫ x in a..b, cexp (2 * π * (f x - ν * x) * I)) +
        ∑ ν ∈ Finset.Icc (2 : ℤ) N, ∫ x in a..b, cexp (2 * π * (f x - ν * x) * I)) := by
    have e : Finset.Icc (-(N : ℤ)) N = Finset.Icc (ka - 1) 1 ∪
        (Finset.Icc (-(N : ℤ)) (ka - 2) ∪ Finset.Icc (2 : ℤ) N) := by
      ext ν; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    rw [e, Finset.sum_union, Finset.sum_union]
    · rw [Finset.disjoint_left]; intro ν h1 h3; simp only [Finset.mem_Icc] at h1 h3; omega
    · rw [Finset.disjoint_left]; intro ν h1 h3
      simp only [Finset.mem_Icc, Finset.mem_union] at h1 h3; omega
  have hfar := far_sum_le hf hab.le h2 hrange hβ0 hβ1 (N := N) (by omega)
  have hlog : 0 ≤ Real.log (deriv f b - deriv f a + 2) := Real.log_nonneg (by linarith)
  rw [hsplitW] at hwin
  have e : ∑ n ∈ Finset.Ioc ⌊a⌋ ⌊b⌋, cexp (2 * π * f n * I) -
      ∑ ν ∈ Finset.Icc (ka - 1) 1, ∫ x in a..b, cexp (2 * π * (f x - ν * x) * I) =
      (∑ n ∈ Finset.Ioc ⌊a⌋ ⌊b⌋, F n -
        ((∑ ν ∈ Finset.Icc (ka - 1) 1, ∫ x in a..b, cexp (2 * π * (f x - ν * x) * I)) +
        ((∑ ν ∈ Finset.Icc (-(N : ℤ)) (ka - 2), ∫ x in a..b, cexp (2 * π * (f x - ν * x) * I)) +
          ∑ ν ∈ Finset.Icc (2 : ℤ) N, ∫ x in a..b, cexp (2 * π * (f x - ν * x) * I)))) +
      ((∑ ν ∈ Finset.Icc (-(N : ℤ)) (ka - 2), ∫ x in a..b, cexp (2 * π * (f x - ν * x) * I)) +
        ∑ ν ∈ Finset.Icc (2 : ℤ) N, ∫ x in a..b, cexp (2 * π * (f x - ν * x) * I)) := by
    simp only [hF]; ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  linarith

/- Truncated Poisson summation for a phase with increasing derivative. -/
public theorem sum_exp_eq_sum_integral : ∃ C : ℝ, ∀ {f : ℝ → ℝ} {a b : ℝ}, a < b →
    ContDiff ℝ 2 f → (∀ x ∈ Set.Icc a b, 0 ≤ deriv (deriv f) x) →
    ‖∑ n ∈ Finset.Ioc ⌊a⌋ ⌊b⌋, cexp (2 * π * f n * I) -
      ∑ ν ∈ Finset.Icc (⌈deriv f a⌉ - 1) (⌊deriv f b⌋ + 1),
        ∫ x in a..b, cexp (2 * π * (f x - ν * x) * I)‖ ≤
      C * (1 + Real.log (deriv f b - deriv f a + 2)) := by
  refine ⟨23, fun {f a b} hab hf h2 => ?_⟩
  set k : ℤ := ⌊deriv f b⌋ with hk
  set g : ℝ → ℝ := fun x => f x - k * x with hg
  have hd0 : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hgc : ContDiff ℝ 2 g := hf.sub (contDiff_const.mul contDiff_id)
  have hdg : deriv g = fun x => deriv f x - k := by
    funext x
    exact (((hd0 x).hasDerivAt.sub ((hasDerivAt_id' x).const_mul (k : ℝ))).congr_deriv
      (by ring)).deriv
  have hddg : deriv (deriv g) = deriv (deriv f) := by
    rw [hdg]; funext x; exact deriv_sub_const _
  have hβ0 : 0 ≤ deriv g b := by rw [hdg]; simp only; linarith [Int.floor_le (deriv f b)]
  have hβ1 : deriv g b < 1 := by rw [hdg]; simp only; linarith [Int.lt_floor_add_one (deriv f b)]
  have h := tp_norm hab hgc (by rw [hddg]; exact h2) hβ0 hβ1
  have hsum : ∑ n ∈ Finset.Ioc ⌊a⌋ ⌊b⌋, cexp (2 * π * g n * I) =
      ∑ n ∈ Finset.Ioc ⌊a⌋ ⌊b⌋, cexp (2 * π * f n * I) := by
    refine Finset.sum_congr rfl fun n _ => ?_
    have e : (2 * π * (g n : ℂ) * I) = 2 * π * f n * I + ((-(k * n) : ℤ) : ℂ) * (2 * π * I) := by
      simp only [hg]; push_cast; ring
    rw [e, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hceil : ⌈deriv g a⌉ = ⌈deriv f a⌉ - k := by
    rw [hdg]; exact Int.ceil_sub_intCast _ _
  have hdual : ∑ ν ∈ Finset.Icc (⌈deriv g a⌉ - 1) 1, ∫ x in a..b, cexp (2 * π * (g x - ν * x) * I) =
      ∑ ν ∈ Finset.Icc (⌈deriv f a⌉ - 1) (k + 1), ∫ x in a..b, cexp (2 * π * (f x - ν * x) *
          I) := by
    rw [hceil]
    refine Finset.sum_bij' (fun ν _ => ν + k) (fun ν _ => ν - k) ?_ ?_ ?_ ?_ ?_
    · intro ν hν; simp only [Finset.mem_Icc] at hν ⊢; omega
    · intro ν hν; simp only [Finset.mem_Icc] at hν ⊢; omega
    · intro ν _; ring
    · intro ν _; ring
    · intro ν _
      refine intervalIntegral.integral_congr fun x _ => ?_
      simp only [hg]; push_cast; ring_nf
  have hlog : deriv g b - deriv g a = deriv f b - deriv f a := by rw [hdg]; ring
  rw [hsum, hdual, hlog] at h
  exact h

end MetaMathlibExt.ZetaTwelfthMomentFiveSevenths.Internal
