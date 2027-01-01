/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.Mechanics.OscillatorResponse
public import MathlibExt.Analysis.Fourier.Fejer
public import MathlibExt.Analysis.Series.RiemannRearrangement
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import MathlibExt.Analysis.Calculus.UniformLimitDerivative
import MathlibExt.Analysis.Complex.NormalConvergence
import MathlibExt.Analysis.Fourier.DirichletJordan
import MathlibExt.Combinatorics.Enumerative.HypersequenceAbelSummation

/-!
# Periodic response of an undamped oscillator to an on-off force

## i. Overview

Let `F` have period `2`, with `F = 0` on `(-1, 0)` and `F = 1` on `(0, 1)`; its values at the
integers are arbitrary. The undamped oscillator `x'' + 2 x = F (t)` is the mass-spring-damper
with mass `1`, damping coefficient `0` and stiffness `2`. Its periodic displacement is

  `x (t) = 1 / 4 + ∑_{n odd} 2 sin (n π t) / (π n (2 - n ^ 2 π ^ 2))`.

The input `θ ↦ F (θ / π)` has the Fourier coefficients `1 / 2` at `0`, `0` at the nonzero even
indices and `-i / (π n)` at the odd ones, and its symmetric Fourier partial sums at `π t`
converge to `F (t)` off the integers (Dirichlet–Jordan). None of the odd harmonics `n π` is the
natural angular frequency `√ 2`. The displacement has period `2`, is differentiable everywhere,
and off the integers its velocity is differentiable with `x'' + 2 x = F (t)`.

The finite mode sums satisfy the oscillator equation with the force partial sums on the right;
the coefficient of each mode is read off from the particular response of `OscillatorResponse`.
The displacement and velocity series converge uniformly (Weierstrass M-test). On a compact
interval between two consecutive integers, Abel summation by parts bounds the tails of the force
series uniformly, so the force partial sums converge uniformly there; differentiating the
uniform limits twice gives the equation off the integers.

## ii. Key results

- `onOffResponseTerm`: the odd-mode term
  `2 sin ((2 k + 1) π t) / (π (2 k + 1) (2 - (2 k + 1) ^ 2 π ^ 2))`.
- `onOffPeriodicResponse`: the periodic displacement `1 / 4 + ∑' k, onOffResponseTerm k t`.
- `onOffPeriodicResponse_spec`: the input's Fourier coefficients and the convergence of its
  partial sums off the integers, the absence of resonance, and the periodic displacement as a
  particular solution off the integers.

## iii. Table of contents

- A. The displacement
- B. Modes and their coefficients
- C. Uniform convergence of the displacement and velocity series
- D. The on-off input and its Fourier coefficients
- E. Fourier partial sums of the input
- F. Uniform convergence of the force series between switches
- G. The periodic response

## iv. References

- [J. Lebl, *Notes on Diffy Qs: Differential Equations for Engineers* (ed. 6, version 6.12,
  §4.5.1, Example 4.5.1, pp. 227–228)][lebl2026diffyqs612] (not read; unverified).
-/

@[expose] public section

namespace PhyslibExt.Mechanics.OnOffForcedOscillator

open Filter Topology Set Real MeasureTheory
open PhyslibExt.Mechanics.OscillatorResponse
open MathlibExt.Analysis.FourierConvergenceWanted.Analysis (fourierPartialSum)
open MathlibExt.Analysis.Series.RiemannRearrangementWanted (OrderedHasSum)
open MathlibExt.Analysis.Fourier.DirichletTheoremWanted (dirichlet_pointwise_convergence)
open MetaMathlibExt (hypersequence sum_mul_eq_hypersequence_one_mul_add_sum)

/-! ## A. The displacement -/

/-- The term of the odd harmonic `n = 2 k + 1` in the periodic displacement of the undamped
oscillator `x'' + 2 x = F (t)` driven by the on-off force:
`2 sin (n π t) / (π n (2 - n ^ 2 π ^ 2))`. -/
noncomputable def onOffResponseTerm (k : ℕ) (t : ℝ) : ℝ :=
  2 * Real.sin ((2 * k + 1) * π * t) / (π * (2 * k + 1) * (2 - (2 * k + 1) ^ 2 * π ^ 2))

/-- The periodic displacement `1 / 4 + ∑_{n odd} 2 sin (n π t) / (π n (2 - n ^ 2 π ^ 2))` of the
undamped oscillator `x'' + 2 x = F (t)` driven by the on-off force, the sum running over the odd
harmonics `n = 2 k + 1`, `k ∈ ℕ` (it converges absolutely). -/
noncomputable def onOffPeriodicResponse (t : ℝ) : ℝ :=
  1 / 4 + ∑' k : ℕ, onOffResponseTerm k t

/-! ## B. Modes and their coefficients -/

/-- The angular frequency `(2 k + 1) π` of the odd harmonic `2 k + 1`. -/
private noncomputable def freq (k : ℕ) : ℝ := (2 * k + 1) * π

/-- The displacement coefficient `2 / (ω (2 - ω ^ 2))` of the odd harmonic of frequency `ω`. -/
private noncomputable def coef (k : ℕ) : ℝ := 2 / (freq k * (2 - freq k ^ 2))

private lemma freq_pos (k : ℕ) : 0 < freq k := by
  unfold freq; positivity

private lemma pi_le_freq (k : ℕ) : π ≤ freq k := by
  unfold freq
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  nlinarith [Real.pi_pos]

private lemma two_lt_freq_sq (k : ℕ) : 2 < freq k ^ 2 := by
  have h1 := pi_le_freq k
  have h2 := Real.pi_gt_three
  nlinarith

private lemma term_eq (k : ℕ) (t : ℝ) :
    onOffResponseTerm k t = coef k * Real.sin (freq k * t) := by
  unfold onOffResponseTerm coef freq
  ring

private lemma abs_coef_mul_freq (k : ℕ) : |coef k * freq k| = 2 / (freq k ^ 2 - 2) := by
  have h1 := freq_pos k
  have h2 := two_lt_freq_sq k
  have h3 : (2 : ℝ) - freq k ^ 2 ≠ 0 := (by linarith : (2 : ℝ) - freq k ^ 2 < 0).ne
  have h4 : freq k ^ 2 - 2 ≠ 0 := (by linarith : (0 : ℝ) < freq k ^ 2 - 2).ne'
  have h : coef k * freq k = -(2 / (freq k ^ 2 - 2)) := by
    unfold coef
    field_simp
    ring
  rw [h, abs_neg, abs_of_pos (div_pos (by norm_num) (by linarith))]

private lemma coef_freq_bound (k : ℕ) : |coef k * freq k| ≤ 1 / ((k : ℝ) + 1) ^ 2 := by
  rw [abs_coef_mul_freq]
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h2 := two_lt_freq_sq k
  have hπ : (9 : ℝ) ≤ π ^ 2 := by nlinarith [Real.pi_gt_three]
  have hk2 : ((k : ℝ) + 1) ^ 2 ≤ (2 * (k : ℝ) + 1) ^ 2 := by nlinarith
  have hf : ((k : ℝ) + 1) ^ 2 * 9 ≤ freq k ^ 2 := by
    have : freq k ^ 2 = (2 * (k : ℝ) + 1) ^ 2 * π ^ 2 := by unfold freq; ring
    rw [this]
    exact mul_le_mul hk2 hπ (by norm_num) (by positivity)
  have hk1 : (1 : ℝ) ≤ ((k : ℝ) + 1) ^ 2 := by nlinarith
  rw [div_le_div_iff₀ (by linarith) (by positivity)]
  linarith

private lemma abs_coef_le (k : ℕ) : |coef k| ≤ 1 / ((k : ℝ) + 1) ^ 2 := by
  refine le_trans ?_ (coef_freq_bound k)
  rw [abs_mul, abs_of_pos (freq_pos k)]
  exact le_mul_of_one_le_right (abs_nonneg _) (by linarith [pi_le_freq k, Real.pi_gt_three])

/-- The coefficient identity `c (2 - ω ^ 2) = 2 / ω`, read off from the particular response of
`x'' + 2 x = (2 / ω) cos (ω t)` at `t = 0`. -/
private lemma coef_identity (k : ℕ) : coef k * (2 - freq k ^ 2) = 2 / freq k := by
  have hω := freq_pos k
  have h2 := two_lt_freq_sq k
  have hne : (2 : ℝ) - freq k ^ 2 ≠ 0 := (by linarith : (2 : ℝ) - freq k ^ 2 < 0).ne
  have hD : steadyStateDenominator 1 0 2 (freq k) ≠ 0 := by
    unfold steadyStateDenominator
    have : (2 - 1 * freq k ^ 2) ^ 2 + (0 * freq k) ^ 2 = (2 - freq k ^ 2) ^ 2 := by ring
    rw [this]
    exact pow_ne_zero 2 hne
  have hs := particularResponse_solves (m := 1) (c := 0) (k := 2) (F := 2 / freq k)
    (Ω := freq k) hD 0
  have hd : deriv (particularResponse 1 0 2 (2 / freq k) (freq k)) =
      particularVelocity 1 0 2 (2 / freq k) (freq k) :=
    funext fun s => (hasDerivAt_particularResponse 1 0 2 (2 / freq k) (freq k) s).deriv
  rw [hd, (hasDerivAt_particularVelocity 1 0 2 (2 / freq k) (freq k) 0).deriv] at hs
  have hp0 : particularResponse 1 0 2 (2 / freq k) (freq k) 0 = coef k := by
    unfold particularResponse steadyStateCos steadyStateSin steadyStateDenominator coef
    simp only [mul_zero, Real.cos_zero, Real.sin_zero, mul_one, zero_mul, one_mul]
    field_simp
    ring
  rw [hp0, mul_zero, Real.cos_zero] at hs
  linear_combination hs

/-- The displacement partial sums. -/
private noncomputable def xs (K : ℕ) (t : ℝ) : ℝ :=
  1 / 4 + ∑ k ∈ Finset.range K, coef k * Real.sin (freq k * t)

/-- The velocity partial sums. -/
private noncomputable def vs (K : ℕ) (t : ℝ) : ℝ :=
  ∑ k ∈ Finset.range K, coef k * freq k * Real.cos (freq k * t)

/-- The force partial sums over the first `K` odd harmonics. -/
private noncomputable def gs (K : ℕ) (t : ℝ) : ℝ :=
  1 / 2 + ∑ k ∈ Finset.range K, 2 / freq k * Real.sin (freq k * t)

/-- The velocity of the periodic displacement. -/
private noncomputable def velocity (t : ℝ) : ℝ :=
  ∑' k : ℕ, coef k * freq k * Real.cos (freq k * t)

private lemma hasDerivAt_mode (k : ℕ) (t : ℝ) :
    HasDerivAt (fun s => coef k * Real.sin (freq k * s))
      (coef k * freq k * Real.cos (freq k * t)) t := by
  have h := (((hasDerivAt_id' t).const_mul (freq k)).sin).const_mul (coef k)
  exact h.congr_deriv (by ring)

private lemma hasDerivAt_vmode (k : ℕ) (t : ℝ) :
    HasDerivAt (fun s => coef k * freq k * Real.cos (freq k * s))
      (-(coef k * freq k ^ 2) * Real.sin (freq k * t)) t := by
  have h := (((hasDerivAt_id' t).const_mul (freq k)).cos).const_mul (coef k * freq k)
  exact h.congr_deriv (by ring)

private lemma hasDerivAt_xs (K : ℕ) (t : ℝ) : HasDerivAt (xs K) (vs K t) t := by
  have h := HasDerivAt.fun_sum (u := Finset.range K) (fun k _ => hasDerivAt_mode k t)
  exact h.const_add (1 / 4)

private lemma hasDerivAt_vs (K : ℕ) (t : ℝ) :
    HasDerivAt (vs K) (gs K t - 2 * xs K t) t := by
  have h := HasDerivAt.fun_sum (u := Finset.range K) (fun k _ => hasDerivAt_vmode k t)
  refine h.congr_deriv ?_
  have key : ∀ k ∈ Finset.range K, -(coef k * freq k ^ 2) * Real.sin (freq k * t) =
      2 / freq k * Real.sin (freq k * t) - 2 * (coef k * Real.sin (freq k * t)) := by
    intro k _
    linear_combination (Real.sin (freq k * t)) * coef_identity k
  rw [Finset.sum_congr rfl key, Finset.sum_sub_distrib, ← Finset.mul_sum]
  unfold gs xs
  ring

private lemma continuous_xs (K : ℕ) : Continuous (xs K) := by
  unfold xs; fun_prop

private lemma continuous_vs (K : ℕ) : Continuous (vs K) := by
  unfold vs; fun_prop

private lemma continuous_gs (K : ℕ) : Continuous (gs K) := by
  unfold gs; fun_prop

/-! ## C. Uniform convergence of the displacement and velocity series -/

private lemma summable_bound : Summable (fun k : ℕ => 1 / ((k : ℝ) + 1) ^ 2) := by
  have h : Summable (fun n : ℕ => 1 / ((n + 1 : ℕ) : ℝ) ^ 2) :=
    (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)
  simpa [Nat.cast_add, Nat.cast_one] using h

private lemma convergesNormally_of_bound {f : ℕ → ℝ → ℝ}
    (h : ∀ k t, |f k t| ≤ 1 / ((k : ℝ) + 1) ^ 2) : ConvergesNormallyOn f univ := by
  have hle : ∀ k, supNormOn (f k) univ ≤ ENNReal.ofReal (1 / ((k : ℝ) + 1) ^ 2) := by
    intro k
    unfold supNormOn
    exact iSup_le fun x => ENNReal.ofReal_le_ofReal (by rw [Real.norm_eq_abs]; exact h k x)
  unfold ConvergesNormallyOn
  refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hle)
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) summable_bound]
  exact ENNReal.ofReal_ne_top

private lemma bound_x (k : ℕ) (t : ℝ) :
    |coef k * Real.sin (freq k * t)| ≤ 1 / ((k : ℝ) + 1) ^ 2 := by
  rw [abs_mul]
  calc |coef k| * |Real.sin (freq k * t)| ≤ |coef k| * 1 :=
        mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (abs_nonneg _)
    _ ≤ _ := by rw [mul_one]; exact abs_coef_le k

private lemma bound_v (k : ℕ) (t : ℝ) :
    |coef k * freq k * Real.cos (freq k * t)| ≤ 1 / ((k : ℝ) + 1) ^ 2 := by
  rw [abs_mul]
  calc |coef k * freq k| * |Real.cos (freq k * t)| ≤ |coef k * freq k| * 1 :=
        mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _)
    _ ≤ _ := by rw [mul_one]; exact coef_freq_bound k

private lemma response_eq (t : ℝ) :
    onOffPeriodicResponse t = 1 / 4 + ∑' k : ℕ, coef k * Real.sin (freq k * t) := by
  unfold onOffPeriodicResponse
  congr 1
  exact tsum_congr fun k => term_eq k t

private lemma tendstoUniformlyOn_const_add {F : ℕ → ℝ → ℝ} {f : ℝ → ℝ} {s : Set ℝ} (c : ℝ)
    (h : TendstoUniformlyOn F f atTop s) :
    TendstoUniformlyOn (fun n x => c + F n x) (fun x => c + f x) atTop s := by
  rw [Metric.tendstoUniformlyOn_iff] at h ⊢
  intro ε hε
  filter_upwards [h ε hε] with n hn x hx
  rw [dist_add_left]
  exact hn x hx

private lemma tendstoUniformly_xs :
    TendstoUniformlyOn xs onOffPeriodicResponse atTop univ := by
  have h := ConvergesNormallyOn.tendstoUniformlyOn_tsum_nat
    (convergesNormally_of_bound (f := fun k t => coef k * Real.sin (freq k * t)) bound_x)
  have h2 := tendstoUniformlyOn_const_add (1 / 4) h
  have he : onOffPeriodicResponse = fun t => 1 / 4 + ∑' k : ℕ, coef k * Real.sin (freq k * t) :=
    funext response_eq
  rw [he]
  exact h2

private lemma tendstoUniformly_vs : TendstoUniformlyOn vs velocity atTop univ :=
  ConvergesNormallyOn.tendstoUniformlyOn_tsum_nat
    (convergesNormally_of_bound (f := fun k t => coef k * freq k * Real.cos (freq k * t)) bound_v)

private lemma hasDerivAt_response (t : ℝ) : HasDerivAt onOffPeriodicResponse (velocity t) t := by
  have h := hasDerivAt_of_tendstoUniformlyOn_Icc (a := t - 1) (b := t + 1) (by linarith)
    (f := xs) (f' := vs) (g := onOffPeriodicResponse) (g' := velocity)
    (fun n x _ => hasDerivAt_xs n x) (fun n => (continuous_vs n).continuousOn)
    (tendstoUniformly_vs.mono (subset_univ _))
    (fun x _ => tendstoUniformly_xs.tendsto_at (mem_univ x))
  exact h t ⟨by linarith, by linarith⟩

/-! ## D. The on-off input and its Fourier coefficients -/

section Input

variable {F : ℝ → ℝ}

/-- Between two consecutive integers `m < s < m + 1` the on-off force takes the value `1` when
`m` is even and `0` when `m` is odd. -/
private lemma eq_of_mem_Ioo (hF : Function.Periodic F 2) (hon : ∀ t ∈ Ioo (0 : ℝ) 1, F t = 1)
    (hoff : ∀ t ∈ Ioo (-1 : ℝ) 0, F t = 0) (m : ℤ) {s : ℝ} (hs : s ∈ Ioo (m : ℝ) (m + 1)) :
    F s = if Even m then 1 else 0 := by
  obtain ⟨j, hj | hj⟩ := Int.even_or_odd' m
  · have he : Even m := ⟨j, by omega⟩
    rw [ite_eq_left he, ← hF.sub_int_mul_eq j]
    apply hon
    have : (m : ℝ) = 2 * j := by exact_mod_cast hj
    constructor <;> linarith [hs.1, hs.2]
  · have he : ¬ Even m := by
      rw [Int.not_even_iff_odd]; exact ⟨j, hj⟩
    rw [ite_eq_right he, ← hF.sub_int_mul_eq (j + 1)]
    apply hoff
    have : (m : ℝ) = 2 * j + 1 := by exact_mod_cast hj
    push_cast
    constructor <;> linarith [hs.1, hs.2]

/-- A non-integer lies strictly between its floor and the next integer. -/
private lemma mem_Ioo_floor {t : ℝ} (ht : ∀ m : ℤ, t ≠ m) :
    t ∈ Ioo (⌊t⌋ : ℝ) (⌊t⌋ + 1) :=
  ⟨lt_of_le_of_ne (Int.floor_le t) (fun h => ht _ h.symm), Int.lt_floor_add_one t⟩

/-- A point strictly between two consecutive integers is not an integer. -/
private lemma ne_int_of_mem_Ioo {m : ℤ} {s : ℝ} (hs : s ∈ Ioo (m : ℝ) (m + 1)) :
    ∀ j : ℤ, s ≠ j := by
  intro j hj
  rw [hj] at hs
  have h1 : m < j := by exact_mod_cast hs.1
  have h2 : j < m + 1 := by exact_mod_cast hs.2
  omega

/-- The Fourier coefficients of the rescaled on-off input `θ ↦ F (θ / π)` on `[0, 2π]`: `1 / 2`
at `0`, `0` at the nonzero even indices and `-i / (π n)` at the odd indices. -/
private lemma fourierCoeff_onOff (hF : Function.Periodic F 2)
    (hon : ∀ t ∈ Ioo (0 : ℝ) 1, F t = 1) (hoff : ∀ t ∈ Ioo (-1 : ℝ) 0, F t = 0) (n : ℤ) :
    AddCircle.fourierCoeffOn Real.two_pi_pos (fun θ => ((F (θ / π) : ℝ) : ℂ)) n =
      if n = 0 then 1 / 2 else if Even n then 0 else -Complex.I / (π * n) := by
  have hπ := Real.pi_pos
  set e : ℝ → ℂ := fun x => Complex.exp (-(n : ℂ) * Complex.I * x) with he_def
  set q : ℝ → ℂ := fun x => if x ≤ π then e x else 0 with hq_def
  have hcont : Continuous e := by rw [he_def]; fun_prop
  -- the integrand is `q` almost everywhere on `(0, 2π]`
  have hfin : ∀ᵐ x ∂(volume : Measure ℝ), x ∉ ({π, 2 * π} : Set ℝ) :=
    measure_eq_zero_iff_ae_notMem.1 ((Set.toFinite _).measure_zero _)
  have h1 : ∫ x in (0 : ℝ)..2 * π,
      AddCircle.fourier (-n) (x : AddCircle (2 * π - 0)) • ((F (x / π) : ℝ) : ℂ) =
      ∫ x in (0 : ℝ)..2 * π, q x := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hfin] with x hx hxI
    rw [Set.uIoc_of_le (by linarith)] at hxI
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hx
    rw [AddCircle.fourier_coe_apply, smul_eq_mul]
    rcases lt_or_gt_of_ne hx.1 with hlt | hgt
    · rw [hon (x / π) ⟨div_pos hxI.1 hπ, (div_lt_one hπ).2 hlt⟩, hq_def, he_def]
      simp only [ite_eq_left hlt.le]
      push_cast
      rw [mul_one]
      congr 1
      field_simp
      ring
    · have hlt2 : x < 2 * π := lt_of_le_of_ne hxI.2 hx.2
      have hF0 : F (x / π) = 0 := by
        rw [← hF.sub_eq]
        apply hoff
        constructor
        · rw [lt_sub_iff_add_lt, lt_div_iff₀ hπ]; linarith
        · rw [sub_neg, div_lt_iff₀ hπ]; linarith
      rw [hF0, hq_def]
      simp only [ite_eq_right (not_le.2 hgt)]
      push_cast
      rw [mul_zero]
  -- split the integral of `q` at `π`
  have hq1 : IntervalIntegrable q volume 0 π := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hπ.le]
    refine ((hcont.integrableOn_Icc (a := 0) (b := π)).mono_set Ioc_subset_Icc_self).congr_fun
      ?_ measurableSet_Ioc
    intro x hx
    simp only [hq_def, ite_eq_left hx.2]
  have hq2 : IntervalIntegrable q volume π (2 * π) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
    refine (integrableOn_zero (s := Ioc π (2 * π))).congr_fun ?_ measurableSet_Ioc
    intro x hx
    simp only [hq_def, ite_eq_right (not_le.2 hx.1)]
  have h2 : ∫ x in (0 : ℝ)..2 * π, q x = ∫ x in (0 : ℝ)..π, e x := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hq1 hq2]
    have ha : ∫ x in (0 : ℝ)..π, q x = ∫ x in (0 : ℝ)..π, e x := by
      refine intervalIntegral.integral_congr ?_
      intro x hx
      rw [Set.uIcc_of_le hπ.le] at hx
      simp only [hq_def, ite_eq_left hx.2]
    have hb : ∫ x in π..2 * π, q x = 0 := by
      rw [intervalIntegral.integral_of_le (by linarith),
        setIntegral_congr_fun measurableSet_Ioc (g := fun _ => (0 : ℂ))
          (fun x hx => by simp only [hq_def, ite_eq_right (not_le.2 hx.1)])]
      simp
    rw [ha, hb, add_zero]
  rw [AddCircle.fourierCoeffOn_eq_integral, h1, h2]
  by_cases hn : n = 0
  · subst hn
    simp only [he_def, Int.cast_zero, neg_zero, zero_mul, Complex.exp_zero,
      intervalIntegral.integral_const, sub_zero, Complex.real_smul, mul_one]
    push_cast
    field_simp
  · rw [ite_eq_right hn]
    have hc : -(n : ℂ) * Complex.I ≠ 0 := by
      have : (n : ℂ) ≠ 0 := by exact_mod_cast hn
      simp [this, Complex.I_ne_zero]
    have hint : ∫ x in (0 : ℝ)..π, e x =
        (Complex.exp (-(n : ℂ) * Complex.I * π) - Complex.exp (-(n : ℂ) * Complex.I * 0)) /
          (-(n : ℂ) * Complex.I) :=
      integral_exp_mul_complex hc
    have hexp : Complex.exp (-(n : ℂ) * Complex.I * π) = (-1) ^ (-n) := by
      rw [show -(n : ℂ) * Complex.I * π = ((-n : ℤ) : ℂ) * (π * Complex.I) by push_cast; ring,
        Complex.exp_int_mul, Complex.exp_pi_mul_I]
    rw [hint, hexp, mul_zero, Complex.exp_zero, Complex.real_smul, sub_zero]
    have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn
    have hπC : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    by_cases hev : Even n
    · rw [ite_eq_left hev, Even.neg_one_zpow (by rwa [even_neg])]
      simp
    · rw [ite_eq_right hev, Odd.neg_one_zpow (by rw [odd_neg]; exact Int.not_even_iff_odd.1 hev)]
      push_cast
      field_simp
      ring_nf
      rw [Complex.I_sq]
      ring

/-! ## E. Fourier partial sums of the input -/

private lemma partialSum_succ (f : ℝ → ℂ) (N : ℕ) (x : ℝ) :
    fourierPartialSum f (N + 1) x = fourierPartialSum f N x +
      (AddCircle.fourierCoeffOn Real.two_pi_pos f ((N : ℤ) + 1) *
          Complex.exp (Complex.I * (((N : ℤ) + 1 : ℤ) : ℂ) * (x : ℂ)) +
        AddCircle.fourierCoeffOn Real.two_pi_pos f (-((N : ℤ) + 1)) *
          Complex.exp (Complex.I * ((-((N : ℤ) + 1) : ℤ) : ℂ) * (x : ℂ))) := by
  unfold fourierPartialSum
  have hset : Finset.Icc (-((N + 1 : ℕ) : ℤ)) ((N + 1 : ℕ) : ℤ) =
      insert (-((N : ℤ) + 1)) (insert ((N : ℤ) + 1) (Finset.Icc (-(N : ℤ)) N)) := by
    ext j
    simp only [Finset.mem_Icc, Finset.mem_insert]
    push_cast
    omega
  rw [hset, Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
    Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
  ring

private lemma exp_pair (z : ℤ) (x : ℝ) :
    Complex.exp (Complex.I * (z : ℂ) * (x : ℂ)) -
        Complex.exp (Complex.I * ((-z : ℤ) : ℂ) * (x : ℂ)) =
      2 * Complex.I * (Real.sin (z * x) : ℂ) := by
  have h1 : Complex.I * (z : ℂ) * (x : ℂ) = ((z * x : ℝ) : ℂ) * Complex.I := by push_cast; ring
  have h2 : Complex.I * ((-z : ℤ) : ℂ) * (x : ℂ) = ((-(z * x) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h1, h2, Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
  push_cast
  ring

private lemma pair_val (hF : Function.Periodic F 2)
    (hon : ∀ t ∈ Ioo (0 : ℝ) 1, F t = 1) (hoff : ∀ t ∈ Ioo (-1 : ℝ) 0, F t = 0) (z : ℤ)
    (hz : 0 < z) (x : ℝ) :
    AddCircle.fourierCoeffOn Real.two_pi_pos (fun θ => ((F (θ / π) : ℝ) : ℂ)) z *
          Complex.exp (Complex.I * (z : ℂ) * (x : ℂ)) +
        AddCircle.fourierCoeffOn Real.two_pi_pos (fun θ => ((F (θ / π) : ℝ) : ℂ)) (-z) *
          Complex.exp (Complex.I * ((-z : ℤ) : ℂ) * (x : ℂ)) =
      if Even z then 0 else ((2 * Real.sin (z * x) / (π * z) : ℝ) : ℂ) := by
  rw [fourierCoeff_onOff hF hon hoff, fourierCoeff_onOff hF hon hoff, ite_eq_right hz.ne',
    ite_eq_right (by omega : -z ≠ 0)]
  by_cases he : Even z
  · rw [ite_eq_left he, ite_eq_left (even_neg.2 he), ite_eq_left he]
    ring
  · rw [ite_eq_right he, ite_eq_right (by rwa [even_neg]), ite_eq_right he]
    have hp := exp_pair z x
    have hzC : (z : ℂ) ≠ 0 := by exact_mod_cast hz.ne'
    have hπC : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    push_cast at hp ⊢
    linear_combination (-Complex.I / (π * z)) * hp -
      (2 * Complex.sin ((z : ℂ) * x) / (π * z)) * Complex.I_sq

private lemma partialSum_even (hF : Function.Periodic F 2)
    (hon : ∀ t ∈ Ioo (0 : ℝ) 1, F t = 1) (hoff : ∀ t ∈ Ioo (-1 : ℝ) 0, F t = 0) (K : ℕ)
    (t : ℝ) :
    fourierPartialSum (fun θ => ((F (θ / π) : ℝ) : ℂ)) (2 * K) (π * t) = ((gs K t : ℝ) : ℂ) := by
  induction K with
  | zero =>
    unfold fourierPartialSum gs
    simp [fourierCoeff_onOff hF hon hoff]
  | succ K ih =>
    rw [show 2 * (K + 1) = (2 * K + 1) + 1 by ring, partialSum_succ, partialSum_succ, ih]
    have hA := pair_val hF hon hoff ((((2 * K : ℕ) : ℤ)) + 1) (by positivity) (π * t)
    have hB := pair_val hF hon hoff ((((2 * K + 1 : ℕ) : ℤ)) + 1) (by positivity) (π * t)
    have hodd : ¬ Even ((((2 * K : ℕ) : ℤ)) + 1) := by
      rw [Int.not_even_iff_odd]; exact ⟨K, by push_cast; ring⟩
    have hev : Even ((((2 * K + 1 : ℕ) : ℤ)) + 1) := ⟨K + 1, by push_cast; ring⟩
    rw [ite_eq_right hodd] at hA
    rw [ite_eq_left hev] at hB
    have hK : 2 * Real.sin (((((2 * K : ℕ) : ℤ) + 1 : ℤ) : ℝ) * (π * t)) /
        (π * ((((2 * K : ℕ) : ℤ) + 1 : ℤ) : ℝ)) = 2 / freq K * Real.sin (freq K * t) := by
      unfold freq
      push_cast
      rw [show (2 * (K : ℝ) + 1) * (π * t) = (2 * K + 1) * π * t by ring]
      have hk1 : (2 * (K : ℝ) + 1) ≠ 0 := by positivity
      have hπ : π ≠ 0 := Real.pi_ne_zero
      field_simp
    have hgs : gs (K + 1) t = gs K t + 2 / freq K * Real.sin (freq K * t) := by
      unfold gs
      rw [Finset.sum_range_succ]
      ring
    rw [add_assoc, hA, hB, hK, add_zero, hgs, Complex.ofReal_add]

/-- The rescaled on-off input with the values `1` on `[0, 1)` and `0` on `[1, 2)`, modulo `2`. -/
private noncomputable def F0 (t : ℝ) : ℝ := if Int.fract (t / 2) < 1 / 2 then 1 else 0

private lemma F0_periodic : Function.Periodic F0 2 := by
  intro t
  unfold F0
  rw [show (t + 2) / 2 = t / 2 + 1 by ring, Int.fract_add_one]

private lemma F0_eq_one {t : ℝ} (h0 : 0 ≤ t) (h1 : t < 1) : F0 t = 1 := by
  unfold F0
  rw [Int.fract_eq_self.2 ⟨by linarith, by linarith⟩, ite_eq_left (by linarith)]

private lemma F0_eq_zero {t : ℝ} (h0 : -1 ≤ t) (h1 : t < 0) : F0 t = 0 := by
  unfold F0
  have : Int.fract (t / 2) = t / 2 + 1 := by
    rw [Int.fract_eq_iff]
    exact ⟨by linarith, by linarith, -1, by push_cast; ring⟩
  rw [this, ite_eq_right (by linarith)]

private lemma F0_one : F0 1 = 0 := by
  unfold F0
  rw [Int.fract_eq_self.2 ⟨by norm_num, by norm_num⟩, ite_eq_right (lt_irrefl _)]

private lemma F0_le_one (t : ℝ) : |F0 t| ≤ 1 := by
  unfold F0; split <;> norm_num

private lemma F0_nonneg (t : ℝ) : 0 ≤ F0 t := by
  unfold F0; split <;> norm_num

private lemma F0_bv : BoundedVariationOn (fun θ => F0 (θ / π)) (Icc (-π) π) := by
  have hπ := Real.pi_pos
  set h : ℝ → ℝ := fun θ => F0 (θ / π) with hh
  have hl : MonotoneOn h (Icc (-π) 0) := by
    intro x hx y hy hxy
    rcases eq_or_lt_of_le hy.2 with hy0 | hy0
    · rw [hh]
      simp only
      rw [hy0, zero_div, F0_eq_one le_rfl one_pos]
      exact (abs_le.1 (F0_le_one _)).2
    · have hx0 : x < 0 := lt_of_le_of_lt hxy hy0
      rw [hh]
      simp only
      rw [F0_eq_zero (by rw [le_div_iff₀ hπ]; linarith [hx.1]) (div_neg_of_neg_of_pos hx0 hπ),
        F0_eq_zero (by rw [le_div_iff₀ hπ]; linarith [hy.1]) (div_neg_of_neg_of_pos hy0 hπ)]
  have hbl := hl.boundedVariationOn (C := 1) (by intro x _; exact F0_le_one _)
  set k : ℝ → ℝ := fun θ => h (π - θ) with hk
  have hkm : MonotoneOn k (Icc 0 π) := by
    intro x hx y hy hxy
    rcases eq_or_lt_of_le hx.1 with hx0 | hx0
    · rw [hk, hh]
      simp only
      rw [← hx0, sub_zero, div_self hπ.ne', F0_one]
      exact F0_nonneg _
    · have hy0 : 0 < y := lt_of_lt_of_le hx0 hxy
      rw [hk, hh]
      simp only
      rw [F0_eq_one (div_nonneg (by linarith [hx.2]) hπ.le)
          ((div_lt_one hπ).2 (by linarith)),
        F0_eq_one (div_nonneg (by linarith [hy.2]) hπ.le) ((div_lt_one hπ).2 (by linarith))]
  have hbk := hkm.boundedVariationOn (C := 1) (by intro x _; exact F0_le_one _)
  have hr : BoundedVariationOn h (Icc 0 π) := by
    have hc := eVariationOn.comp_le_of_antitoneOn k (fun θ => π - θ) (s := Icc 0 π)
      (t := Icc 0 π) (fun _ _ _ _ hxy => by linarith)
      (fun x hx => ⟨by linarith [hx.2], by linarith [hx.1]⟩)
    have hkk : k ∘ (fun θ => π - θ) = h := by
      funext θ; simp only [Function.comp, hk, sub_sub_cancel]
    rw [hkk] at hc
    exact ne_top_of_le_ne_top hbk hc
  have hsplit := eVariationOn.Icc_add_Icc h (s := univ) (neg_nonpos.mpr hπ.le) hπ.le (mem_univ 0)
  rw [BoundedVariationOn, ← univ_inter (Icc (-π) π), ← hsplit]
  simpa using ENNReal.add_ne_top.mpr ⟨hbl, hr⟩

/-- Off the integers the symmetric Fourier partial sums of the rescaled on-off input at `π t`
converge to `F (t)`. -/
private lemma tendsto_fourierPartialSum_onOff (hF : Function.Periodic F 2)
    (hon : ∀ t ∈ Ioo (0 : ℝ) 1, F t = 1) (hoff : ∀ t ∈ Ioo (-1 : ℝ) 0, F t = 0) {t : ℝ}
    (ht : ∀ m : ℤ, t ≠ m) :
    Tendsto (fun N => fourierPartialSum (fun θ => ((F (θ / π) : ℝ) : ℂ)) N (π * t)) atTop
      (𝓝 ((F t : ℝ) : ℂ)) := by
  have hπ := Real.pi_pos
  have hon0 : ∀ s ∈ Ioo (0 : ℝ) 1, F0 s = 1 := fun s hs => F0_eq_one hs.1.le hs.2
  have hoff0 : ∀ s ∈ Ioo (-1 : ℝ) 0, F0 s = 0 := fun s hs => F0_eq_zero hs.1.le hs.2
  set g0 : ℝ → ℂ := fun θ => ((F0 (θ / π) : ℝ) : ℂ) with hg0
  have hsame : ∀ N x, fourierPartialSum (fun θ => ((F (θ / π) : ℝ) : ℂ)) N x =
      fourierPartialSum g0 N x := by
    intro N x
    unfold fourierPartialSum
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [fourierCoeff_onOff hF hon hoff, hg0, fourierCoeff_onOff F0_periodic hon0 hoff0]
  have hper : Function.Periodic g0 (2 * π) := by
    intro θ
    simp only [hg0]
    rw [show (θ + 2 * π) / π = θ / π + 2 by field_simp, F0_periodic]
  have hbv : BoundedVariationOn g0 (Icc (-π) π) :=
    Complex.ofRealCLM.lipschitzWith.comp_boundedVariationOn F0_bv
  obtain ⟨lp, lm, hlp, hlm, hs⟩ := dirichlet_pointwise_convergence g0 hper hbv (π * t)
  set m := ⌊t⌋ with hm
  have htm := mem_Ioo_floor ht
  have hloc : (fun _ => ((F t : ℝ) : ℂ)) =ᶠ[𝓝 (π * t)] g0 := by
    have hmem : Ioo (π * m) (π * (m + 1)) ∈ 𝓝 (π * t) :=
      Ioo_mem_nhds (by nlinarith [htm.1]) (by nlinarith [htm.2])
    filter_upwards [hmem] with θ hθ
    simp only [hg0]
    have hθm : θ / π ∈ Ioo (m : ℝ) (m + 1) :=
      ⟨by rw [lt_div_iff₀ hπ]; linarith [hθ.1], by rw [div_lt_iff₀ hπ]; linarith [hθ.2]⟩
    rw [eq_of_mem_Ioo hF hon hoff m htm, eq_of_mem_Ioo F0_periodic hon0 hoff0 m hθm]
  have hconst : Tendsto g0 (𝓝 (π * t)) (𝓝 ((F t : ℝ) : ℂ)) :=
    tendsto_const_nhds.congr' hloc
  have hp : lp = ((F t : ℝ) : ℂ) := tendsto_nhds_unique hlp (hconst.mono_left nhdsWithin_le_nhds)
  have hq : lm = ((F t : ℝ) : ℂ) := tendsto_nhds_unique hlm (hconst.mono_left nhdsWithin_le_nhds)
  rw [hp, hq, add_self_div_two] at hs
  have hfun : (fun N => fourierPartialSum (fun θ => ((F (θ / π) : ℝ) : ℂ)) N (π * t)) =
      fun N : ℕ => ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        AddCircle.fourierCoeffOn Real.two_pi_pos g0 n *
          Complex.exp (Complex.I * (n : ℂ) * (((π * t : ℝ)) : ℂ)) := by
    funext N
    rw [hsame]
    rfl
  rw [hfun]
  exact hs

/-- Off the integers the force partial sums `gs K t` converge to `F (t)`. -/
private lemma tendsto_gs (hF : Function.Periodic F 2)
    (hon : ∀ t ∈ Ioo (0 : ℝ) 1, F t = 1) (hoff : ∀ t ∈ Ioo (-1 : ℝ) 0, F t = 0) {t : ℝ}
    (ht : ∀ m : ℤ, t ≠ m) : Tendsto (fun K => gs K t) atTop (𝓝 (F t)) := by
  have hT := tendsto_fourierPartialSum_onOff hF hon hoff ht
  have h2 : Tendsto (fun K : ℕ => 2 * K) atTop atTop :=
    Filter.tendsto_atTop_atTop.2 fun b => ⟨b, fun a ha => by omega⟩
  have h3 := hT.comp h2
  have h5 : Tendsto (fun K : ℕ => ((gs K t : ℝ) : ℂ)) atTop (𝓝 ((F t : ℝ) : ℂ)) :=
    h3.congr fun K => partialSum_even hF hon hoff K t
  have h6 := (Complex.continuous_re.tendsto _).comp h5
  rw [Complex.ofReal_re] at h6
  exact h6.congr fun K => Complex.ofReal_re _

/-! ## F. Uniform convergence of the force series between switches -/

/-- The exponential `exp (i (2 k + 1) π t)` of the odd harmonic `2 k + 1`. -/
private noncomputable def ex (k : ℕ) (t : ℝ) : ℂ :=
  Complex.exp ((((2 * k + 1) * π * t : ℝ)) * Complex.I)

/-- The decreasing weights `1 / (2 k + 1)`. -/
private noncomputable def rr (k : ℕ) : ℝ := 1 / (2 * k + 1)

/-- The complex partial sums `∑_{k < K} exp (i (2 k + 1) π t) / (2 k + 1)`. -/
private noncomputable def Ts (K : ℕ) (t : ℝ) : ℂ :=
  ∑ k ∈ Finset.range K, ex k t * (rr k : ℂ)

private lemma rr_pos (k : ℕ) : 0 < rr k := by
  unfold rr; positivity

private lemma rr_succ_le (k : ℕ) : rr (k + 1) ≤ rr k := by
  unfold rr
  exact one_div_le_one_div_of_le (by positivity) (by push_cast; linarith)

private lemma gs_eq_im (K : ℕ) (t : ℝ) : gs K t = 1 / 2 + 2 / π * (Ts K t).im := by
  unfold gs Ts
  rw [Complex.im_sum, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  have h1 : (ex k t * (rr k : ℂ)).im = Real.sin ((2 * k + 1) * π * t) * rr k := by
    unfold ex
    rw [Complex.mul_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
      Complex.ofReal_re, Complex.ofReal_im]
    ring
  rw [h1]
  have hk1 : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
  have hπ : π ≠ 0 := Real.pi_ne_zero
  unfold freq rr
  field_simp

private lemma partial_geom (n : ℕ) (t : ℝ) :
    (∑ k ∈ Finset.range n, ex k t) * (1 - Complex.exp (((2 * π * t : ℝ)) * Complex.I)) =
      ex 0 t - ex n t := by
  rw [Finset.sum_mul,
    show ex 0 t - ex n t = ∑ k ∈ Finset.range n, (ex k t - ex (k + 1) t) from
      (Finset.sum_range_sub' (fun k => ex k t) n).symm]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold ex
  rw [mul_sub, mul_one, ← Complex.exp_add]
  congr 2
  push_cast
  ring

private lemma norm_partial_mul_le (n : ℕ) (t : ℝ) :
    ‖∑ k ∈ Finset.range n, ex k t‖ * ‖1 - Complex.exp (((2 * π * t : ℝ)) * Complex.I)‖ ≤ 2 := by
  rw [← norm_mul, partial_geom]
  calc ‖ex 0 t - ex n t‖ ≤ ‖ex 0 t‖ + ‖ex n t‖ := norm_sub_le _ _
    _ = 2 := by
      unfold ex
      rw [Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I]
      norm_num

/-- Between two consecutive integers, `|1 - exp (2 π i t)|` has a positive lower bound on every
compact interval. -/
private lemma exists_lower_bound {m : ℤ} {a b : ℝ} (hab : a ≤ b) (ha : (m : ℝ) < a)
    (hb : b < m + 1) :
    ∃ d0 > 0, ∀ t ∈ Icc a b, d0 ≤ ‖1 - Complex.exp (((2 * π * t : ℝ)) * Complex.I)‖ := by
  have hcont : Continuous fun t : ℝ => ‖1 - Complex.exp (((2 * π * t : ℝ)) * Complex.I)‖ := by
    fun_prop
  obtain ⟨t0, ht0, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hab) hcont.continuousOn
  refine ⟨_, ?_, fun t ht => hmin ht⟩
  change 0 < ‖1 - Complex.exp (((2 * π * t0 : ℝ)) * Complex.I)‖
  rw [norm_pos_iff, sub_ne_zero]
  intro h
  obtain ⟨j, hj⟩ := Complex.exp_eq_one_iff.1 h.symm
  have him : 2 * π * t0 = j * (2 * π) := by
    have := congrArg Complex.im hj
    simpa using this
  have ht0j : t0 = j :=
    mul_left_cancel₀ (by positivity : (2 * π) ≠ 0) (by linarith : 2 * π * t0 = 2 * π * j)
  exact ne_int_of_mem_Ioo (m := m) ⟨by linarith [ht0.1], by linarith [ht0.2]⟩ j ht0j

/-- Abel summation by parts: with partial sums of the exponentials bounded by `B`, the tails of
`Ts` are bounded by `2 B / (2 m + 3)`. -/
private lemma tail_bound {t B : ℝ} (hB : ∀ n, ‖∑ k ∈ Finset.range (n + 1), ex k t‖ ≤ B)
    (m n : ℕ) (hmn : m ≤ n) :
    ‖Ts (n + 1) t - Ts (m + 1) t‖ ≤ 2 * B * rr (m + 1) := by
  set A : ℕ → ℂ := fun k => ∑ j ∈ Finset.range (k + 1), ex j t with hA
  have habel : ∀ p, Ts (p + 1) t = A p * (rr (p + 1) : ℂ) +
      ∑ k ∈ Finset.range (p + 1), A k * ((rr k : ℂ) - rr (k + 1)) := by
    intro p
    have h := sum_mul_eq_hypersequence_one_mul_add_sum (fun k => ex k t) (fun k => (rr k : ℂ)) p
    have hh : ∀ k, hypersequence (fun k => ex k t) 1 k = A k := by
      intro k
      simp [hypersequence, hA]
    simp only [hh] at h
    exact h
  have hd : ∀ k, ((rr k : ℂ) - rr (k + 1)) = ((rr k - rr (k + 1) : ℝ) : ℂ) := fun k => by
    push_cast; ring
  have hsub : ∑ k ∈ Finset.range (n + 1), A k * ((rr k : ℂ) - rr (k + 1)) -
      ∑ k ∈ Finset.range (m + 1), A k * ((rr k : ℂ) - rr (k + 1)) =
      ∑ k ∈ Finset.Ico (m + 1) (n + 1), A k * ((rr k : ℂ) - rr (k + 1)) :=
    (Finset.sum_Ico_eq_sub _ (by omega)).symm
  have hIco : ‖∑ k ∈ Finset.Ico (m + 1) (n + 1), A k * ((rr k : ℂ) - rr (k + 1))‖ ≤
      B * rr (m + 1) - B * rr (n + 1) := by
    calc _ ≤ ∑ k ∈ Finset.Ico (m + 1) (n + 1), ‖A k * ((rr k : ℂ) - rr (k + 1))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.Ico (m + 1) (n + 1), B * (rr k - rr (k + 1)) := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [norm_mul, hd, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (sub_nonneg.2 (rr_succ_le k))]
          exact mul_le_mul_of_nonneg_right (hB k) (sub_nonneg.2 (rr_succ_le k))
      _ = B * rr (m + 1) - B * rr (n + 1) := by
          rw [← Finset.mul_sum, Finset.sum_Ico_eq_sub _ (by omega), Finset.sum_range_sub',
            Finset.sum_range_sub']
          ring
  have e1 : ‖A n * (rr (n + 1) : ℂ)‖ ≤ B * rr (n + 1) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (rr_pos _)]
    exact mul_le_mul_of_nonneg_right (hB n) (rr_pos _).le
  have e2 : ‖A m * (rr (m + 1) : ℂ)‖ ≤ B * rr (m + 1) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (rr_pos _)]
    exact mul_le_mul_of_nonneg_right (hB m) (rr_pos _).le
  rw [habel n, habel m]
  rw [show ∀ X Y Z W : ℂ, X + Y - (Z + W) = X - Z + (Y - W) from fun X Y Z W => by ring, hsub]
  calc _ ≤ ‖A n * (rr (n + 1) : ℂ) - A m * (rr (m + 1) : ℂ)‖ +
        ‖∑ k ∈ Finset.Ico (m + 1) (n + 1), A k * ((rr k : ℂ) - rr (k + 1))‖ := norm_add_le _ _
    _ ≤ (‖A n * (rr (n + 1) : ℂ)‖ + ‖A m * (rr (m + 1) : ℂ)‖) +
        ‖∑ k ∈ Finset.Ico (m + 1) (n + 1), A k * ((rr k : ℂ) - rr (k + 1))‖ := by
        gcongr
        exact norm_sub_le _ _
    _ ≤ _ := by linarith

private lemma uniformCauchySeqOn_gs {m : ℤ} {a b : ℝ} (hab : a ≤ b) (ha : (m : ℝ) < a)
    (hb : b < m + 1) : UniformCauchySeqOn gs atTop (Icc a b) := by
  have hπ := Real.pi_pos
  obtain ⟨d0, hd0, hd0le⟩ := exists_lower_bound hab ha hb
  have hB : ∀ t ∈ Icc a b, ∀ n, ‖∑ k ∈ Finset.range (n + 1), ex k t‖ ≤ 2 / d0 := by
    intro t ht n
    rw [le_div_iff₀ hd0]
    exact (mul_le_mul_of_nonneg_left (hd0le t ht) (norm_nonneg _)).trans
      (norm_partial_mul_le _ t)
  rw [Metric.uniformCauchySeqOn_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (16 / (π * d0 * ε))
  have hN' : 16 < (N : ℝ) * (π * d0 * ε) := by rwa [div_lt_iff₀ (by positivity)] at hN
  have key : ∀ t ∈ Icc a b, ∀ i j : ℕ, N ≤ i → i ≤ j → |gs (j + 1) t - gs (i + 1) t| < ε := by
    intro t ht i j hi hij
    rw [gs_eq_im, gs_eq_im]
    have h1 := tail_bound (hB t ht) i j hij
    have h2 : |(Ts (j + 1) t).im - (Ts (i + 1) t).im| ≤ ‖Ts (j + 1) t - Ts (i + 1) t‖ := by
      rw [← Complex.sub_im]
      exact Complex.abs_im_le_norm _
    have h3 : rr (i + 1) ≤ 1 / (2 * N + 1) := by
      unfold rr
      have : (N : ℝ) ≤ i := by exact_mod_cast hi
      exact one_div_le_one_div_of_le (by positivity) (by push_cast; linarith)
    calc |1 / 2 + 2 / π * (Ts (j + 1) t).im - (1 / 2 + 2 / π * (Ts (i + 1) t).im)|
        = 2 / π * |(Ts (j + 1) t).im - (Ts (i + 1) t).im| := by
          rw [show 1 / 2 + 2 / π * (Ts (j + 1) t).im - (1 / 2 + 2 / π * (Ts (i + 1) t).im) =
            2 / π * ((Ts (j + 1) t).im - (Ts (i + 1) t).im) by ring, abs_mul,
            abs_of_pos (by positivity : (0 : ℝ) < 2 / π)]
      _ ≤ 2 / π * (2 * (2 / d0) * rr (i + 1)) := by
          gcongr
          exact h2.trans h1
      _ ≤ 2 / π * (2 * (2 / d0) * (1 / (2 * N + 1))) := by gcongr
      _ = 8 / (π * d0 * (2 * N + 1)) := by field_simp; ring
      _ < ε := by
          rw [div_lt_iff₀ (by positivity)]
          nlinarith [mul_pos (mul_pos hπ hd0) hε]
  refine ⟨N + 1, fun p hp q hq t ht => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n, p = n + 1 := ⟨p - 1, by omega⟩
  obtain ⟨n', rfl⟩ : ∃ n', q = n' + 1 := ⟨q - 1, by omega⟩
  rcases le_total n n' with h | h
  · rw [dist_comm, Real.dist_eq]
    exact key t ht n n' (by omega) h
  · rw [Real.dist_eq]
    exact key t ht n' n (by omega) h

private lemma tendstoUniformlyOn_gs (hF : Function.Periodic F 2)
    (hon : ∀ t ∈ Ioo (0 : ℝ) 1, F t = 1) (hoff : ∀ t ∈ Ioo (-1 : ℝ) 0, F t = 0) {m : ℤ}
    {a b : ℝ} (hab : a ≤ b) (ha : (m : ℝ) < a) (hb : b < m + 1) :
    TendstoUniformlyOn gs F atTop (Icc a b) :=
  (uniformCauchySeqOn_gs hab ha hb).tendstoUniformlyOn_of_tendsto fun x hx =>
    tendsto_gs hF hon hoff (ne_int_of_mem_Ioo (m := m) ⟨by linarith [hx.1], by linarith [hx.2]⟩)

private lemma tendstoUniformlyOn_sub_two_mul {G X : ℕ → ℝ → ℝ} {g x : ℝ → ℝ} {s : Set ℝ}
    (hG : TendstoUniformlyOn G g atTop s) (hX : TendstoUniformlyOn X x atTop s) :
    TendstoUniformlyOn (fun n t => G n t - 2 * X n t) (fun t => g t - 2 * x t) atTop s := by
  rw [Metric.tendstoUniformlyOn_iff] at hG hX ⊢
  intro ε hε
  filter_upwards [hG (ε / 2) (by positivity), hX (ε / 4) (by positivity)] with n h1 h2 t ht
  have a := h1 t ht
  have b := h2 t ht
  rw [Real.dist_eq] at a b ⊢
  have a' := abs_lt.1 a
  have b' := abs_lt.1 b
  exact abs_lt.2 ⟨by linarith [a'.1, b'.1], by linarith [a'.2, b'.2]⟩

end Input

/-! ## G. The periodic response -/

/-- **Periodic response of an undamped oscillator to an on-off force.** Let `F : ℝ → ℝ` have
period `2`, with `F (t) = 1` for `0 < t < 1` and `F (t) = 0` for `-1 < t < 0` (its values at the
integers are arbitrary), and consider the undamped oscillator `x'' + 2 x = F (t)`, the
mass-spring-damper `massSpringDamper 1 0 2` of mass `1`, damping coefficient `0` and stiffness
`2`. Then:

1. the rescaled input `θ ↦ F (θ / π)`, of period `2π`, has the Fourier coefficients
   `c_0 = 1 / 2`, `c_n = 0` for even `n ≠ 0` and `c_n = -i / (π n)` for odd `n`, so besides its
   mean `1 / 2` it has only the odd sine harmonics `2 sin (n π t) / (n π)`;
2. at every `t` that is not an integer, the symmetric Fourier partial sums of the rescaled input
   at `θ = π t` (`fourierPartialSum`) converge to `F (t)`;
3. no odd harmonic `n π` equals the natural angular frequency `atlasNaturalFrequency 1 2 = √ 2`;
4. the displacement
   `x (t) = 1 / 4 + ∑_{n ≥ 1, n odd} 2 sin (n π t) / (π n (2 - n ^ 2 π ^ 2))`
   (`onOffPeriodicResponse`) has period `2`;
5. for every `t` the series over the odd harmonics `n = 2 k + 1` converges in order
   (`OrderedHasSum`) to `x (t) - 1 / 4`;
6. `x` is differentiable at every `t`, with derivative `v (t)`, and at every `t` that is not an
   integer `v` is differentiable, with derivative `a`, and `1 · a + 0 · v (t) + 2 x (t) = F (t)`:
   `x` is a particular solution of `x'' + 2 x = F (t)` between the switching times.

This is a particular solution with the period of the input; nothing is claimed about the decay
of free oscillations, which do not decay without damping.

Source: [J. Lebl, *Notes on Diffy Qs: Differential Equations for Engineers* (ed. 6,
version 6.12, §4.5.1, Example 4.5.1, pp. 227–228)][lebl2026diffyqs612] (not read; unverified).
The justification of the termwise differentiation off the integers is derived here. -/
lemma onOffPeriodicResponse_spec (F : ℝ → ℝ) (hF : Function.Periodic F 2)
    (hon : ∀ t ∈ Ioo (0 : ℝ) 1, F t = 1) (hoff : ∀ t ∈ Ioo (-1 : ℝ) 0, F t = 0) :
    (∀ n : ℤ, AddCircle.fourierCoeffOn Real.two_pi_pos (fun θ => ((F (θ / π) : ℝ) : ℂ)) n =
        if n = 0 then 1 / 2 else if Even n then 0 else -Complex.I / (π * n)) ∧
    (∀ t : ℝ, (∀ m : ℤ, t ≠ m) →
        Tendsto (fun N => fourierPartialSum (fun θ => ((F (θ / π) : ℝ) : ℂ)) N (π * t)) atTop
          (𝓝 ((F t : ℝ) : ℂ))) ∧
    (∀ k : ℕ, (2 * k + 1 : ℝ) * π ≠
        atlasNaturalFrequency (massSpringDamper 1 0 2 one_pos le_rfl two_pos).m
          (massSpringDamper 1 0 2 one_pos le_rfl two_pos).k) ∧
    Function.Periodic onOffPeriodicResponse 2 ∧
    (∀ t : ℝ, OrderedHasSum (fun k => onOffResponseTerm k t) (onOffPeriodicResponse t - 1 / 4)) ∧
    ∃ v : ℝ → ℝ, (∀ t, HasDerivAt onOffPeriodicResponse (v t) t) ∧
      ∀ t : ℝ, (∀ m : ℤ, t ≠ m) → ∃ a : ℝ, HasDerivAt v a t ∧
        (massSpringDamper 1 0 2 one_pos le_rfl two_pos).m * a +
            (massSpringDamper 1 0 2 one_pos le_rfl two_pos).γ * v t +
            (massSpringDamper 1 0 2 one_pos le_rfl two_pos).k * onOffPeriodicResponse t =
          F t := by
  refine ⟨fourierCoeff_onOff hF hon hoff,
    fun t ht => tendsto_fourierPartialSum_onOff hF hon hoff ht, ?_, ?_, ?_, ?_⟩
  · intro k h
    have h1 : atlasNaturalFrequency (massSpringDamper 1 0 2 one_pos le_rfl two_pos).m
        (massSpringDamper 1 0 2 one_pos le_rfl two_pos).k = Real.sqrt 2 := by
      simp [atlasNaturalFrequency, massSpringDamper]
    rw [h1] at h
    have h2 : Real.sqrt 2 < 2 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    have h3 := pi_le_freq k
    unfold freq at h3
    linarith [Real.pi_gt_three]
  · intro t
    unfold onOffPeriodicResponse
    congr 1
    refine tsum_congr fun k => ?_
    unfold onOffResponseTerm
    rw [show (2 * (k : ℝ) + 1) * π * (t + 2) =
        (2 * k + 1) * π * t + ((2 * k + 1 : ℕ) : ℝ) * (2 * π) by push_cast; ring,
      Real.sin_add_nat_mul_two_pi]
  · intro t
    have hs : Summable (fun k => onOffResponseTerm k t) := by
      refine Summable.of_norm ?_
      refine Summable.of_nonneg_of_le (fun k => norm_nonneg _) (fun k => ?_) summable_bound
      rw [term_eq, Real.norm_eq_abs]
      exact bound_x k t
    have h := hs.hasSum.tendsto_sum_nat
    unfold OrderedHasSum
    convert h using 2
    unfold onOffPeriodicResponse
    ring
  · refine ⟨velocity, hasDerivAt_response, fun t ht => ⟨F t - 2 * onOffPeriodicResponse t, ?_, ?_⟩⟩
    · have htm := mem_Ioo_floor ht
      have hab : ((⌊t⌋ : ℝ) + t) / 2 < (t + (⌊t⌋ + 1)) / 2 := by linarith [htm.1, htm.2]
      have ha : (⌊t⌋ : ℝ) < ((⌊t⌋ : ℝ) + t) / 2 := by linarith [htm.1]
      have hb : (t + (⌊t⌋ + 1)) / 2 < (⌊t⌋ : ℝ) + 1 := by linarith [htm.2]
      have hunif := tendstoUniformlyOn_sub_two_mul (tendstoUniformlyOn_gs hF hon hoff hab.le ha hb)
        (tendstoUniformly_xs.mono (subset_univ _))
      have h := hasDerivAt_of_tendstoUniformlyOn_Icc hab (f := vs)
        (f' := fun K s => gs K s - 2 * xs K s) (g := velocity)
        (g' := fun s => F s - 2 * onOffPeriodicResponse s)
        (fun K s _ => hasDerivAt_vs K s)
        (fun K => ((continuous_gs K).sub (continuous_const.mul (continuous_xs K))).continuousOn)
        hunif (fun x _ => tendstoUniformly_vs.tendsto_at (mem_univ x))
      exact h t ⟨by linarith [htm.1], by linarith [htm.2]⟩
    · simp only [massSpringDamper]
      ring

end PhyslibExt.Mechanics.OnOffForcedOscillator
