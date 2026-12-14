/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Harmonic.VanDerCorputOscillatoryIntegralComplete
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Tests for `VanDerCorputOscillatoryIntegralComplete`

Positive nonzero evaluations of `van_der_corput_oscillatory_integral` at $k = 1$ (linear phase
$\varphi(x) = x$, $c = 3$) and $k = 2$ (quadratic phase $\varphi(x) = x^2 / 2$, $c = 8$, with
amplitude $\psi = 1$), plus a negative boundary test showing that dropping the derivative lower
bound $|\varphi'| \ge 1$ makes the stated decay bound fail ($\varphi \equiv 0$, $\lambda = 10$).
-/

namespace MathlibExtTest.Analysis.Harmonic.VanDerCorputOscillatoryIntegralComplete

open WantedExt.Analysis.VanDerCorputOscillatoryIntegralWanted
open MeasureTheory

/-- Positive nonzero test at $k = 1$: for $\varphi(x) = x$ on $[0, 1]$ and $\lambda = 10$,
`van_der_corput_oscillatory_integral` gives $c = 3$ and
$\left\|\int_0^1 e^{10 i x}\,dx\right\| \le 3 \cdot 10^{-1}$. -/
example :
    ‖∫ x in (0 : ℝ)..1, Complex.exp (↑((10 : ℝ) * x) * Complex.I)‖ ≤
      3 * (10 : ℝ) ^ (-1 / (1 : ℝ)) := by
  obtain ⟨c, _, hc, hbound⟩ := van_der_corput_oscillatory_integral 1 le_rfl
  have hc3 : c = 3 := by rw [hc]; norm_num
  have hres := hbound 0 1 zero_lt_one id contDiffOn_id
    (fun x hx => by
      rw [iteratedDerivWithin_one, derivWithin_id _ _ (uniqueDiffOn_Icc zero_lt_one x hx)]
      norm_num)
    (fun _ => Or.inl fun x hx y hy _ => by
      rw [derivWithin_id _ _ (uniqueDiffOn_Icc zero_lt_one x hx),
        derivWithin_id _ _ (uniqueDiffOn_Icc zero_lt_one y hy)])
  simpa [hc3] using hres.1 10 (by norm_num)

/-- Positive nonzero test at $k = 2$: for $\varphi(x) = x^2 / 2$ on $[0, 1]$, amplitude $\psi = 1$,
and $\lambda = 4$, `van_der_corput_oscillatory_integral` gives $c = 8$ and the weighted bound
$\left\|\int_0^1 e^{4 i (x^2 / 2)} \cdot 1\,dx\right\| \le 8 \cdot 4^{-1/2} \cdot (1 + 0)$. -/
example :
    ‖∫ x in (0 : ℝ)..1, Complex.exp ((((4 : ℝ) * (x ^ 2 / 2) : ℝ) : ℂ) * Complex.I) * (1 : ℂ)‖ ≤
      8 * (4 : ℝ) ^ (-1 / (2 : ℝ)) *
        (‖(1 : ℂ)‖ +
          ∫ x in (0 : ℝ)..1, ‖derivWithin (fun _ : ℝ => (1 : ℂ)) (Set.Icc 0 1) x‖) := by
  obtain ⟨c, _, hc, hbound⟩ := van_der_corput_oscillatory_integral 2 (by decide)
  have hc8 : c = 8 := by rw [hc]; norm_num
  let φ : ℝ → ℝ := fun x => x ^ 2 / 2
  have hφ_cd : ContDiffOn ℝ 2 φ (Set.Icc 0 1) :=
    (contDiffOn_id.pow 2).div_const 2
  have hφ_d1 : ∀ x ∈ Set.Icc (0 : ℝ) 1, derivWithin φ (Set.Icc 0 1) x = x := by
    intro x hx
    have hda : HasDerivAt φ x x := by
      have hsq : HasDerivAt (fun y : ℝ => y ^ 2) (x + x) x := by
        simpa [sq] using (hasDerivAt_id' x).fun_mul (hasDerivAt_id' x)
      convert hsq.div_const 2 using 1
      ring
    exact hda.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one x hx)
  have hφ_d2 : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      iteratedDerivWithin 2 φ (Set.Icc 0 1) x = 1 := by
    intro x hx
    rw [iteratedDerivWithin_succ, iteratedDerivWithin_one,
      derivWithin_congr hφ_d1 (hφ_d1 x hx)]
    exact (hasDerivAt_id x).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one x hx)
  have hres := hbound 0 1 zero_lt_one φ hφ_cd
    (fun x hx => by rw [hφ_d2 x hx]; norm_num)
    (fun h => by omega)
  have h := hres.2 (fun _ => (1 : ℂ)) contDiffOn_const 4 (by norm_num)
  rw [hc8] at h
  exact_mod_cast h

/-- Negative boundary test: dropping only `hφk : ∀ x ∈ Set.Icc a b, 1 ≤ |φ'(x)|` at $k = 1$
(taking the constant phase $\varphi \equiv 0$ on $[0, 1]$, which is $C^1$ with monotone derivative
$0$, and $\lambda = 10$) makes the conclusion fail, since the integral has norm $1 > 3/10$. -/
example :
    ¬ (‖∫ _ in (0 : ℝ)..1, Complex.exp (↑((10 : ℝ) * (0 : ℝ)) * Complex.I)‖ ≤
        (5 * (2 : ℝ) ^ (1 - 1) - 2) * (10 : ℝ) ^ (-1 / (1 : ℝ))) := by
  have hI : ‖∫ _ in (0 : ℝ)..1, Complex.exp (↑((10 : ℝ) * (0 : ℝ)) * Complex.I)‖ = 1 := by
    simp
  have hR : (5 * (2 : ℝ) ^ (1 - 1) - 2) * (10 : ℝ) ^ (-1 / (1 : ℝ)) = 3 / 10 := by
    norm_num [Real.rpow_neg_one]
  rw [hI, hR]
  norm_num

end MathlibExtTest.Analysis.Harmonic.VanDerCorputOscillatoryIntegralComplete
