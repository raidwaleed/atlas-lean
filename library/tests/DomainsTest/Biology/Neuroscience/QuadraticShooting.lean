/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Neuroscience.QuadraticShooting
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.NormNum

/-!
# **Exponentially decaying pulses for the quadratic neuron**

With $I(t)=q e^{-t}$ the charge is exactly $q$. At $q=2$ there is a genuine three-way firing
threshold; at $q=1$ every positive compression yields a global trajectory with peak below one.
-/

namespace DomainsTest.Biology.Neuroscience.QuadraticShooting

open Set Filter MeasureTheory Real
open scoped Topology
open Domains.Biology.Neuroscience.QuadraticShooting

private theorem exponential_threshold {q : ℝ} (hq : 0 ≤ q) :
    ∃ v : ℝ → ℝ → ℝ, ∃ T : ℝ → WithTop ℝ,
      (∀ ε > 0, IsPulseSolution (fun t => q * exp (-t)) ε 1 (v ε) (T ε) ∧
        (peakVoltage (v ε) (T ε) = ⊤ ↔ T ε ≠ ⊤)) ∧
      (1 < q → ∃ s > 0, peakVoltage (v s) (T s) = 1 ∧
        (∀ ε ∈ Ioo 0 s, peakVoltage (v ε) (T ε) = ⊤) ∧ ∀ ε > s, peakVoltage (v ε) (T ε) < 1) ∧
      (q ≤ 1 → ∀ ε > 0, peakVoltage (v ε) (T ε) < 1) := by
  have hc : Continuous (fun t : ℝ => q * exp (-t)) := by fun_prop
  have hd : Tendsto (fun t : ℝ => q * exp (-t)) atTop (𝓝 0) := by
    simpa using (tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul q
  simpa only [integral_const_mul, integral_exp_neg_Ioi_zero, mul_one] using quadratic_threshold
    hc.continuousOn (fun t _ => mul_nonneg hq (exp_pos _).le) hd
    ((integrableOn_exp_neg_Ioi 0).const_mul q) (τ := 1) zero_lt_one

/-- **Finite-time firing and criticality.** With $I(t)=2e^{-t}$ and $\tau=1$ there is a
critical compression $s>0$: $M=+\infty$ for $0<\varepsilon<s$, $M=1$ for $\varepsilon=s$, and
$M<1$ for $\varepsilon>s$. Exactly the first regime has finite lifetime.

Source: [Börgers, Li and Kopell, *Approximate, not perfect synchrony*
(§§2.1–2.2, 3.1–3.3)][borgers2014synchrony]; computed here. -/
public theorem chargeTwo_quadratic_threshold : ∃ v : ℝ → ℝ → ℝ, ∃ T : ℝ → WithTop ℝ, ∃ s > 0,
    (∀ ε > 0, IsPulseSolution (fun t => 2 * exp (-t)) ε 1 (v ε) (T ε)) ∧
    T s = ⊤ ∧ peakVoltage (v s) (T s) = 1 ∧
    (∀ ε ∈ Ioo 0 s, T ε ≠ ⊤ ∧ peakVoltage (v ε) (T ε) = ⊤) ∧
    ∀ ε > s, T ε = ⊤ ∧ peakVoltage (v ε) (T ε) < 1 := by
  obtain ⟨v, T, hsol, hhi, _⟩ := exponential_threshold (q := 2) (by norm_num)
  obtain ⟨s, hs, he, hlo, hgt⟩ := hhi (by norm_num)
  have hend {ε : ℝ} (hε : 0 < ε) (hp : peakVoltage (v ε) (T ε) ≠ ⊤) : T ε = ⊤ :=
    not_ne_iff.mp fun h => hp ((hsol ε hε).2.mpr h)
  refine ⟨v, T, s, hs, fun ε hε => (hsol ε hε).1, hend hs (he ▸ EReal.coe_ne_top 1), he, ?_, ?_⟩
  · exact fun ε hε => ⟨(hsol ε hε.1).2.mp (hlo ε hε), hlo ε hε⟩
  · exact fun ε hε => ⟨hend (hs.trans hε) ((hgt ε hε).trans (EReal.coe_lt_top 1)).ne, hgt ε hε⟩

/-- **Unit-charge boundary.** For $I(t)=e^{-t}$ and $\tau=1$, every positive compression
has a global quadratic trajectory with $M<1$.

Source: [Börgers, Li and Kopell, *Approximate, not perfect synchrony*
(§§2.1–2.2, 3.1–3.3)][borgers2014synchrony]; computed here. -/
public theorem unitCharge_quadratic_threshold : ∃ v : ℝ → ℝ → ℝ, ∀ ε > 0,
    IsPulseSolution (fun t => exp (-t)) ε 1 (v ε) ⊤ ∧ peakVoltage (v ε) ⊤ < 1 := by
  obtain ⟨v, T, hsol, _, hlo⟩ := exponential_threshold (q := 1) zero_le_one
  refine ⟨v, fun ε hε => ?_⟩
  have hp := hlo le_rfl ε hε
  have he : T ε = ⊤ := not_ne_iff.mp fun h => ((hp.trans (EReal.coe_lt_top 1)).ne)
    ((hsol ε hε).2.mpr h)
  simpa only [he, one_mul] using And.intro (hsol ε hε).1 hp

end DomainsTest.Biology.Neuroscience.QuadraticShooting
