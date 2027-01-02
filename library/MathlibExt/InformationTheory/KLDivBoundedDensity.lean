/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.InformationTheory.KullbackLeibler.Basic

/-!
# Finite divergence under a domination

If a probability measure $\mu$ satisfies $c\,\mu \le \nu$ for a probability measure $\nu$ and a
constant $c > 0$, then $\mu$ has a density at most $1/c$ with respect to $\nu$, and the
Kullback–Leibler divergence $D(\mu \,\|\, \nu)$ is finite.

* `klDiv_ne_top_of_smul_le`: the statement.

## References

* Derived here.
-/

@[expose] public section

open MeasureTheory Real Filter InformationTheory
open scoped ENNReal NNReal

namespace MathlibExt.InformationTheory.KLDivBoundedDensity

/-- **For probability measures $\mu$ and $\nu$ and a constant $c > 0$ with $c\,\mu \le \nu$, the
Kullback–Leibler divergence $D(\mu \,\|\, \nu)$ is finite.**

The density of $\mu$ with respect to $\nu$ is at most $1/c$, so the integrand of the divergence is
bounded.

Source: derived here. -/
theorem klDiv_ne_top_of_smul_le {β : Type*} [MeasurableSpace β] {μ ν : Measure β}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {c : ℝ≥0} (hc : 0 < c) (h : c • μ ≤ ν) :
    klDiv μ ν ≠ ∞ := by
  have hac : μ ≪ ν := by
    refine Measure.AbsolutelyContinuous.mk fun s _ hs => ?_
    have h1 := h s
    rw [hs, smul_apply, nonpos_iff_eq_zero, smul_eq_zero] at h1
    rcases h1 with h1 | h1
    · exact absurd h1 (by exact_mod_cast hc.ne')
    · exact h1
  have hrn : ∀ᵐ x ∂ν, μ.rnDeriv ν x ≤ (c : ℝ≥0∞)⁻¹ := by
    filter_upwards [Measure.rnDeriv_le_one_of_le h, Measure.rnDeriv_smul_left μ ν c] with x h1 h2
    rw [h2, Pi.smul_apply, ENNReal.smul_def, smul_eq_mul] at h1
    rw [ENNReal.le_inv_iff_mul_le, mul_comm]
    exact h1
  rw [klDiv_eq_lintegral_klFun_of_ac hac]
  set C : ℝ := (c : ℝ)⁻¹
  refine ne_top_of_le_ne_top (b := ∫⁻ _, ENNReal.ofReal (C * C + 1) ∂ν) (by simp)
    (lintegral_mono_ae (hrn.mono fun x hx => ENNReal.ofReal_le_ofReal ?_))
  have hC0 : 0 ≤ C := inv_nonneg.2 c.coe_nonneg
  have hx0 : 0 ≤ (μ.rnDeriv ν x).toReal := ENNReal.toReal_nonneg
  have hx1 : (μ.rnDeriv ν x).toReal ≤ C := by
    have := ENNReal.toReal_mono (by simp [hc.ne']) hx
    rwa [ENNReal.toReal_inv, ENNReal.coe_toReal] at this
  rw [klFun_apply]
  rcases eq_or_lt_of_le hx0 with h0 | h0
  · rw [← h0]; simp; nlinarith
  · nlinarith [Real.log_le_sub_one_of_pos h0]

end MathlibExt.InformationTheory.KLDivBoundedDensity
