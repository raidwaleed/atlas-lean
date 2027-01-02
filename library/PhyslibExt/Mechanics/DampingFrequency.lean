/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.Mechanics.OscillatorResponse
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Ring

/-!
# Angular pseudo-frequency of a free damped oscillator

## i. Overview

The mass and stiffness stay fixed as the viscous damping coefficient `c` varies. The
frequency here belongs to the oscillatory factor of the free motion, not an external drive.

## ii. Key results

* `DampingFrequency.frequency_strictAnti_limits` gives strict decrease, the frequency bounds
  and the one-sided limits at zero and critical damping.

## iii. Table of contents

* A. The underdamped interval

## iv. References

* The ATLAS page on angular pseudo-frequency credits
  [J. Lebl, *Notes on Diffy Qs: Differential Equations for Engineers*
  (v6.11, §2.4.3, pp. 101–102)][leblDiffyQsV611] (not read; unverified).
* Mathlib, `Mathlib/Analysis/Real/Sqrt.lean` at `fc4f59e5`, `Real.strictMonoOn_sqrt` and
  `Real.continuous_sqrt`.
-/

public section

open Filter Set PhyslibExt.Mechanics.OscillatorResponse
open scoped Topology

namespace DampingFrequency

/-! ## A. The underdamped interval -/

private lemma critical_rate {m k : ℝ} (hm : 0 < m) (hk : 0 < k) :
    atlasDamping m (2 * Real.sqrt (m * k)) = atlasNaturalFrequency m k := by
  obtain ⟨_, _, hdisc, hrate, _⟩ := regime_iff hm
    (mul_nonneg zero_le_two (Real.sqrt_nonneg (m * k))) hk
  apply hrate.mp ∘ hdisc.mpr
  rw [mul_pow, Real.sq_sqrt (mul_nonneg hm.le hk.le)]
  ring

/-- **Damping up to a prescribed rate.** Let $m>0$ and $C\ge 0$ be real, with $C/(2m)=\omega$.
The function $f(c)=\sqrt{\omega^2-(c/(2m))^2}$ decreases strictly on $(0,C)$ and takes values
strictly between $0$ and $\omega$ there. Its right limit at $0$ is $\omega$ and its left limit
at $C$ is $0$. This also covers $C=0$, with the real square root zero on negative inputs. -/
lemma frequency_strictAnti_limits_of_rate_eq {m C ω : ℝ} (hm : 0 < m) (hC : 0 ≤ C)
    (hrate : atlasDamping m C = ω) :
    let f := fun c : ℝ => Real.sqrt (ω ^ 2 - atlasDamping m c ^ 2)
    StrictAntiOn f (Ioo 0 C) ∧ (∀ c ∈ Ioo 0 C, 0 < f c ∧ f c < ω) ∧
      Tendsto f (𝓝[>] 0) (𝓝 ω) ∧ Tendsto f (𝓝[<] C) (𝓝 0) := by
  intro f
  have hm' := mul_pos zero_lt_two hm
  have hnonneg {c : ℝ} (hc : 0 ≤ c) : 0 ≤ atlasDamping m c := div_nonneg hc hm'.le
  have hω := (hnonneg hC).trans hrate.le
  have hrad {c : ℝ} (hc : c ∈ Icc 0 C) : 0 ≤ ω ^ 2 - atlasDamping m c ^ 2 := by
    apply sub_nonneg.mpr
    apply (sq_le_sq₀ (hnonneg hc.1) hω).mpr
    exact (div_le_div_of_nonneg_right hc.2 hm'.le).trans hrate.le
  have hanti : StrictAntiOn f (Icc 0 C) := by
    intro x hx y hy hxy
    apply Real.strictMonoOn_sqrt (hrad hy) (hrad hx)
    exact sub_lt_sub_left ((sq_lt_sq₀ (hnonneg hx.1) (hnonneg hy.1)).mpr
      (div_lt_div_of_pos_right hxy hm')) _
  have hzero : f 0 = ω := by simp [f, atlasDamping, Real.sqrt_sq hω]
  have hcrit : f C = 0 := by simp [f, hrate]
  have hf : Continuous f :=
    (continuous_const.fun_sub ((continuous_id.div_const (2 * m)).fun_pow 2)).sqrt
  refine ⟨hanti.mono Ioo_subset_Icc_self, ?_, ?_, ?_⟩
  · intro c hc
    have hc' := Ioo_subset_Icc_self hc
    exact ⟨lt_of_eq_of_lt hcrit.symm (hanti hc' (right_mem_Icc.mpr hC) hc.2),
      lt_of_lt_of_eq (hanti (left_mem_Icc.mpr hC) hc' hc.1) hzero⟩
  · exact hzero ▸ (hf.tendsto 0).mono_left nhdsWithin_le_nhds
  · exact hcrit ▸ (hf.tendsto C).mono_left nhdsWithin_le_nhds

/-- **Dependence of angular pseudo-frequency on damping.** Fix a free oscillator with real mass
$m>0$ and stiffness $k>0$. Write $\omega_0=\sqrt{k/m}$ and $C=2\sqrt{mk}$. As the viscous
damping coefficient $c$ increases in $(0,C)$, $\omega_1(c)=\sqrt{\omega_0^2-(c/(2m))^2}$
decreases strictly and satisfies $0<\omega_1(c)<\omega_0$. It tends to $\omega_0$ as $c$
approaches zero from above and to zero as $c$ approaches $C$ from below.

Source: The ATLAS page credits [J. Lebl, *Notes on Diffy Qs: Differential Equations for Engineers*
(v6.11, §2.4.3, pp. 101–102)][leblDiffyQsV611] (not read; unverified). -/
theorem frequency_strictAnti_limits (m k : ℝ) (hm : 0 < m) (hk : 0 < k) :
    let ω := atlasNaturalFrequency m k
    let C := 2 * Real.sqrt (m * k)
    let f := fun c : ℝ => Real.sqrt (ω ^ 2 - atlasDamping m c ^ 2)
    StrictAntiOn f (Ioo 0 C) ∧ (∀ c ∈ Ioo 0 C, 0 < f c ∧ f c < ω) ∧
      Tendsto f (𝓝[>] 0) (𝓝 ω) ∧ Tendsto f (𝓝[<] C) (𝓝 0) :=
  frequency_strictAnti_limits_of_rate_eq hm (mul_nonneg zero_le_two (Real.sqrt_nonneg _))
    (critical_rate hm hk)

end DampingFrequency
