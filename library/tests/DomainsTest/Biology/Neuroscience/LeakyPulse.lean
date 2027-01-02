/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Neuroscience.LeakyPulse
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# **Exact peaks for exponentially decaying input**

With $\tau=1$ and $I(t)=q e^{-t}$ the maximum is
$q\exp(-k\log k/(k-1))$ for $k=\varepsilon\ne1$, and $q/e$ at $k=1$.
We check both pulse charges $2$ and $1/2$.
-/

namespace DomainsTest.Biology.Neuroscience.LeakyPulse

open Domains.Biology.Neuroscience.LeakyPulse
open Real Filter Set MeasureTheory
open scoped Topology

private theorem factor_response (q k : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    response (fun s => q * exp (-(max s 0))) k x =
      q * exp (-k * x) * ∫ s in 0..x, exp ((k - 1) * s) := by
  delta response
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le hx] at hs
  dsimp
  rw [max_eq_left hs.1, show -k * (x - s) = -k * x + k * s by ring, exp_add,
    show (k - 1) * s = k * s + -s by ring, exp_add]
  ring

private theorem exp_peak {q k : ℝ} (hq : 0 < q) (hk : 0 < k) :
    IsGreatest (voltage (fun s => q * exp (-s)) k 1 '' Ici 0)
      (if k = 1 then q * exp (-1) else q * exp (-k * log k / (k - 1))) := by
  have hc : Continuous (fun s : ℝ => q * exp (-s)) := by fun_prop
  have hd : Tendsto (fun s : ℝ => q * exp (-s)) atTop (𝓝 0) := by
    simpa using (tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul q
  have hi := (integrableOn_exp_neg_Ioi 0).const_mul q
  have hq' : 0 < ∫ t in Ioi 0, q * exp (-t) := by
    simpa only [integral_const_mul, integral_exp_neg_Ioi_zero, mul_one] using hq
  obtain ⟨M, hg, hm, _⟩ := leaky_threshold hc.continuousOn
    (fun s _ => mul_nonneg hq.le (exp_pos _).le) hd hi hq' zero_lt_one
  obtain ⟨t, ht, heq⟩ := (hg k hk).1
  have hzero (j : ℝ) : voltage (fun s => q * exp (-s)) j 1 0 = 0 := by
    delta voltage response
    simp
  have hg2 := (hg (k + 1) (by linarith)).2 (mem_image_of_mem _ (mem_Ici.mpr (le_refl 0)))
  rw [hzero] at hg2
  have hM : 0 < M k := hg2.trans_lt (hm hk (by linarith : 0 < k + 1) (by linarith))
  have htp : 0 < t := lt_of_le_of_ne ht fun e => hM.ne' (heq.symm.trans (e ▸ hzero k))
  have hext : IsMaxOn (voltage (fun s => q * exp (-s)) k 1) (Ici 0) t := fun z hz =>
    heq ▸ (hg k hk).2 (mem_image_of_mem _ hz)
  have hstation := (hext.isLocalMax (Ici_mem_nhds htp)).hasDerivAt_eq_zero
    (((voltage_solution hc.continuousOn hk zero_lt_one).2 t ht).1.hasDerivAt (Ici_mem_nhds htp))
  rw [heq, div_one] at hstation
  set x := t / k with hx
  have hxpos : 0 ≤ x := div_nonneg ht hk.le
  have hresp : response (fun s => q * exp (-max s 0)) k x = M k := by
    delta voltage at heq
    simpa [hx] using heq
  rw [factor_response q k hxpos] at hresp
  suffices hv : M k = (if k = 1 then q * exp (-1) else q * exp (-k * log k / (k - 1))) by
    rw [← hv]
    exact hg k hk
  by_cases h : k = 1
  · subst k
    have hres : q * exp (-x) * x = M 1 := by simpa using hresp
    have hstat : -M 1 + q * exp (-x) = 0 := by simpa using hstation
    rw [ite_eq_left rfl]
    have he : x = 1 := by
      have hprod : q * exp (-x) * x = q * exp (-x) * 1 := by linarith only [hres, hstat]
      exact mul_left_cancel₀ (mul_pos hq (exp_pos _)).ne' hprod
    rw [he] at hstat
    linarith only [hstat]
  · rw [ite_eq_right h]
    have hne : k - 1 ≠ 0 := sub_ne_zero.mpr h
    rw [intervalIntegral.integral_comp_mul_left exp hne] at hresp
    simp only [mul_zero, integral_exp, exp_zero, smul_eq_mul] at hresp
    have he : exp (-x) = exp (-k * x) * exp ((k - 1) * x) := by rw [← exp_add]; congr 1; ring
    have hM' : k * M k = q * exp (-x) := by
      field_simp at hstation
      linarith
    rw [he] at hM'
    have hv1 : (k - 1) * M k = q * exp (-k * x) * (exp ((k - 1) * x) - 1) := by
      rw [← hresp]
      field_simp
    have hM2 : M k = q * exp (-k * x) := by linarith only [hv1, hM']
    have hpow : exp ((k - 1) * x) = k := by
      apply mul_left_cancel₀ (mul_pos hq (exp_pos (-k * x))).ne'
      rw [← hM2]
      linear_combination -hM' + exp ((k - 1) * x) * hM2
    have hlog := congrArg log hpow
    rw [log_exp] at hlog
    rw [hM2]
    congr 2
    field_simp
    nlinarith only [hlog]

/-- **Superunit exponential pulse.** For $I(t)=2e^{-t}$, $\tau=1$ and $k=\varepsilon>0$,
the peak is $2e^{-k\log(k)/(k-1)}$ if $k\ne1$ and $2/e$ otherwise.

Source: [Börgers, Li and Kopell, *Approximate, not perfect synchrony*
(§§2.1–2.2, 3.1–3.3)][borgers2014synchrony]; computed here. -/
public theorem chargeTwo_exponential_peak {ε : ℝ} (hε : 0 < ε) :
    IsGreatest (voltage (fun t => 2 * exp (-t)) ε 1 '' Ici 0)
    (if ε = 1 then 2 * exp (-1) else 2 * exp (-ε * log ε / (ε - 1))) := exp_peak (by norm_num) hε

/-- **Subunit exponential pulse.** For $I(t)=e^{-t}/2$, $\tau=1$ and $k=\varepsilon>0$,
the peak is $e^{-k\log(k)/(k-1)}/2$ if $k\ne1$ and $1/(2e)$ otherwise.

Source: [Börgers, Li and Kopell, *Approximate, not perfect synchrony*
(§§2.1–2.2, 3.1–3.3)][borgers2014synchrony]; computed here. -/
public theorem chargeHalf_exponential_peak {ε : ℝ} (hε : 0 < ε) :
    IsGreatest (voltage (fun t => 1 / 2 * exp (-t)) ε 1 '' Ici 0)
    (if ε = 1 then 1 / 2 * exp (-1) else 1 / 2 * exp (-ε * log ε / (ε - 1))) :=
  exp_peak (by norm_num) hε

end DomainsTest.Biology.Neuroscience.LeakyPulse
