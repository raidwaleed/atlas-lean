/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Numerical.ObservedOrder
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Observed order under a power-law error

Take spacings $h_1 > 0$, $h_2 = r h_1$ and $h_3 = r^2 h_1$ with refinement ratio $r > 1$, and
values $f_k = f(h_k)$. If the values follow an exact power law $f(h_k) = f^\ast + C h_k^{\,p}$ at
the three spacings, with $C \ne 0$ and real $p > 0$, then the three-grid observed order
`observedOrder r f₁ f₂ f₃` is defined and equals $p$, and the three values, with $h_1$ and $r$,
give back $f^\ast$ (as the generalized Richardson extrapolation of $f_1$ and $f_2$) and $C$.

If instead $h_0 > 0$, $r > 1$, $C \ne 0$, $0 < p < q$ and $f(h) = f^\ast + C h^p + R(h)$ with
$|R(h)| \le K h^q$ for $0 < h \le h_0$, then the observed order is defined for all
sufficiently small $h_1 > 0$ and tends to $p$ as $h_1 \to 0^+$. This limit statement is derived
here.

## Main results

* `observedOrder_of_powerLaw`: under an exact power law at the three spacings, the fine-pair
  difference is $C h_1^p (r^p - 1) \ne 0$, the ratio of successive differences is $r^p > 0$, the
  observed order is `some p`, $f^\ast = f_1 + (f_1 - f_2)/(r^p - 1)$ and
  $C = (f_2 - f_1)/(h_1^p (r^p - 1))$.
* `tendsto_observedOrder_of_powerLaw_add`: with a remainder bounded by $K h^q$, $q > p$, on
  $(0, h_0]$, the observed order is eventually defined as $h_1 \to 0^+$ and tends to $p$.

## References

* J. W. Slater, *Examining Spatial (Grid) Convergence*, NASA Glenn Research Center, NPARC
  Alliance CFD Verification and Validation tutorial, sections "Order of Grid Convergence" and
  "Richardson Extrapolation" (not read; unverified).
  <https://www.grc.nasa.gov/WWW/wind/valid/tutorial/spatconv.html>
* W. L. Oberkampf and T. G. Trucano, *Verification and Validation in Computational Fluid
  Dynamics*, Sandia Report SAND2002-0529 (March 2002), §3.3.3 (not read; unverified).
  <https://www.osti.gov/servlets/purl/793406>
-/

public section

open Filter Set Topology

namespace MathlibExt.Analysis.Numerical

/-- **Observed order under an exact power-law error.** Let $h_1 > 0$ and $r > 1$, and suppose
the values at the spacings $h_1$, $r h_1$ and $r^2 h_1$ follow
$f(h) = f^\ast + C h^{p}$ with $C \ne 0$ and real $p > 0$. Then
$f(r h_1) - f(h_1) = C h_1^{p} (r^p - 1) \ne 0$, the ratio of successive differences
$(f(r^2 h_1) - f(r h_1))/(f(r h_1) - f(h_1))$ equals $r^p > 0$, the three-grid observed order is
defined and equals $p$, and the three values, with $h_1$ and $r$, determine $f^\ast$ and $C$:
$f^\ast = f(h_1) + (f(h_1) - f(r h_1))/(r^p - 1)$ and
$C = (f(r h_1) - f(h_1))/(h_1^{p} (r^p - 1))$. Here $h^p$ is the real power `Real.rpow`. -/
theorem observedOrder_of_powerLaw {f : ℝ → ℝ} {h₁ r fstar C p : ℝ} (hh₁ : 0 < h₁) (hr : 1 < r)
    (hC : C ≠ 0) (hp : 0 < p) (hf₁ : f h₁ = fstar + C * h₁ ^ p)
    (hf₂ : f (r * h₁) = fstar + C * (r * h₁) ^ p)
    (hf₃ : f (r ^ 2 * h₁) = fstar + C * (r ^ 2 * h₁) ^ p) :
    f (r * h₁) - f h₁ = C * h₁ ^ p * (r ^ p - 1) ∧ f (r * h₁) - f h₁ ≠ 0 ∧
      (f (r ^ 2 * h₁) - f (r * h₁)) / (f (r * h₁) - f h₁) = r ^ p ∧ 0 < r ^ p ∧
      observedOrder r (f h₁) (f (r * h₁)) (f (r ^ 2 * h₁)) = some p ∧
      fstar = f h₁ + (f h₁ - f (r * h₁)) / (r ^ p - 1) ∧
      C = (f (r * h₁) - f h₁) / (h₁ ^ p * (r ^ p - 1)) := by
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hrp : 1 < r ^ p := Real.one_lt_rpow hr hp
  have hrp1 : r ^ p - 1 ≠ 0 := sub_ne_zero.mpr hrp.ne'
  have hpos : 0 < r ^ p := Real.rpow_pos_of_pos hr0 p
  have hhp : 0 < h₁ ^ p := Real.rpow_pos_of_pos hh₁ p
  have e₂ : (r * h₁) ^ p = r ^ p * h₁ ^ p := Real.mul_rpow hr0.le hh₁.le
  have e₃ : (r ^ 2 * h₁) ^ p = (r ^ p) ^ 2 * h₁ ^ p := by
    rw [Real.mul_rpow (by positivity) hh₁.le, Real.rpow_pow_comm hr0.le]
  have d₂₁ : f (r * h₁) - f h₁ = C * h₁ ^ p * (r ^ p - 1) := by
    rw [hf₁, hf₂, e₂]
    ring
  have d₃₂ : f (r ^ 2 * h₁) - f (r * h₁) = r ^ p * (C * h₁ ^ p * (r ^ p - 1)) := by
    rw [hf₂, hf₃, e₂, e₃]
    ring
  have hne : C * h₁ ^ p * (r ^ p - 1) ≠ 0 := mul_ne_zero (mul_ne_zero hC hhp.ne') hrp1
  have hne' : f (r * h₁) - f h₁ ≠ 0 := by
    rw [d₂₁]
    exact hne
  have hratio : (f (r ^ 2 * h₁) - f (r * h₁)) / (f (r * h₁) - f h₁) = r ^ p := by
    rw [d₃₂, d₂₁, mul_div_assoc, div_self hne, mul_one]
  refine ⟨d₂₁, hne', hratio, hpos, ?_, ?_, ?_⟩
  · rw [observedOrder_eq_some_iff, threeGridRatio_eq, hratio, Real.log_rpow hr0,
      mul_div_assoc, div_self (Real.log_pos hr).ne', mul_one]
    exact ⟨⟨hr, sub_ne_zero.mp hne', hpos⟩, rfl⟩
  · rw [hf₁, hf₂, e₂]
    field_simp
    ring
  · rw [d₂₁]
    field_simp

/-- A remainder bounded by $K h^q$ on $(0, h_0]$ with $h_0 > 0$, evaluated at $c h$ and divided
by $h^p$, tends to zero as $h \to 0^+$ when $c > 0$ and $q > p$. -/
private lemma tendsto_remainder_div_rpow {R : ℝ → ℝ} {h₀ K p q c : ℝ} (hh₀ : 0 < h₀)
    (hc : 0 < c) (hpq : p < q) (hR : ∀ h, 0 < h → h ≤ h₀ → |R h| ≤ K * h ^ q) :
    Tendsto (fun h ↦ R (c * h) / h ^ p) (𝓝[>] 0) (𝓝 0) := by
  have hqp : 0 < q - p := sub_pos.mpr hpq
  have hlim : Tendsto (fun h : ℝ ↦ K * c ^ q * h ^ (q - p)) (𝓝[>] 0) (𝓝 0) := by
    have h0 : Tendsto (fun h : ℝ ↦ h ^ (q - p)) (𝓝 0) (𝓝 0) := by
      have := (Real.continuousAt_rpow_const 0 (q - p) (Or.inr hqp.le)).tendsto
      rwa [Real.zero_rpow hqp.ne'] at this
    simpa using (h0.const_mul (K * c ^ q)).mono_left nhdsWithin_le_nhds
  have hsmall : ∀ᶠ h in 𝓝[>] (0 : ℝ), h < h₀ / c :=
    nhdsWithin_le_nhds (Iio_mem_nhds (div_pos hh₀ hc))
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [self_mem_nhdsWithin, hsmall] with h (hh : 0 < h) hh'
  have hch : 0 < c * h := mul_pos hc hh
  have hle : c * h ≤ h₀ := by
    rw [lt_div_iff₀ hc] at hh'
    linarith
  have hhp : 0 < h ^ p := Real.rpow_pos_of_pos hh p
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hhp, div_le_iff₀ hhp, mul_assoc,
    ← Real.rpow_add hh, sub_add_cancel, mul_assoc K, ← Real.mul_rpow hc.le hh.le]
  exact hR _ hch hle

/-- **Observed order in the asymptotic range.** Let $h_0 > 0$, $r > 1$, $C \ne 0$, real
$0 < p < q$, and suppose $f(h) = f^\ast + C h^{p} + R(h)$ with $|R(h)| \le K h^{q}$ for all
$0 < h \le h_0$. Then there is a function $g$ such that, for all sufficiently small $h_1 > 0$,
$r^2 h_1 \le h_0$ and the three-grid observed order of $f(h_1)$, $f(r h_1)$, $f(r^2 h_1)$ is
defined and equals $g(h_1)$, and $g(h_1) \to p$ as $h_1 \to 0^+$. The constant $K$ is not assumed
nonnegative: the bound at any $h \in (0, h_0]$ already forces $K \ge 0$. Here $h^p$ is the real
power `Real.rpow`. This limit statement is derived here. -/
theorem tendsto_observedOrder_of_powerLaw_add {f R : ℝ → ℝ} {h₀ r fstar C p K q : ℝ}
    (hh₀ : 0 < h₀) (hr : 1 < r) (hC : C ≠ 0) (hp : 0 < p) (hpq : p < q)
    (hf : ∀ h, 0 < h → h ≤ h₀ → f h = fstar + C * h ^ p + R h)
    (hR : ∀ h, 0 < h → h ≤ h₀ → |R h| ≤ K * h ^ q) :
    ∃ g : ℝ → ℝ, (∀ᶠ h₁ in 𝓝[>] 0, r ^ 2 * h₁ ≤ h₀ ∧
        observedOrder r (f h₁) (f (r * h₁)) (f (r ^ 2 * h₁)) = some (g h₁)) ∧
      Tendsto g (𝓝[>] 0) (𝓝 p) := by
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hr2 : 0 < r ^ 2 := by positivity
  have hrp : 1 < r ^ p := Real.one_lt_rpow hr hp
  have hrp1 : r ^ p - 1 ≠ 0 := sub_ne_zero.mpr hrp.ne'
  have hpos : 0 < r ^ p := Real.rpow_pos_of_pos hr0 p
  have hlog : Real.log r ≠ 0 := (Real.log_pos hr).ne'
  -- Rescaled remainders at the three spacings.
  have t₁ := tendsto_remainder_div_rpow (c := 1) hh₀ one_pos hpq hR
  have t₂ := tendsto_remainder_div_rpow (c := r) hh₀ hr0 hpq hR
  have t₃ := tendsto_remainder_div_rpow (c := r ^ 2) hh₀ hr2 hpq hR
  simp only [one_mul] at t₁
  -- For `0 < h` with `r ^ 2 * h ≤ h₀`, these are the two successive differences divided by `h ^ p`.
  set A : ℝ → ℝ := fun h ↦ C * (r ^ p - 1) + (R (r * h) / h ^ p - R h / h ^ p) with hA
  set B : ℝ → ℝ := fun h ↦
    C * r ^ p * (r ^ p - 1) + (R (r ^ 2 * h) / h ^ p - R (r * h) / h ^ p) with hB
  have tA : Tendsto A (𝓝[>] 0) (𝓝 (C * (r ^ p - 1))) := by
    simpa using tendsto_const_nhds.add (t₂.sub t₁)
  have tB : Tendsto B (𝓝[>] 0) (𝓝 (C * r ^ p * (r ^ p - 1))) := by
    simpa using tendsto_const_nhds.add (t₃.sub t₂)
  have hA0 : C * (r ^ p - 1) ≠ 0 := mul_ne_zero hC hrp1
  have tBA : Tendsto (fun h ↦ B h / A h) (𝓝[>] 0) (𝓝 (r ^ p)) := by
    have := tB.div tA hA0
    rwa [show C * r ^ p * (r ^ p - 1) / (C * (r ^ p - 1)) = r ^ p by field_simp] at this
  -- On small spacings the ratio of successive differences is `B / A`.
  have hsmall : ∀ᶠ h in 𝓝[>] (0 : ℝ), h < h₀ / r ^ 2 :=
    nhdsWithin_le_nhds (Iio_mem_nhds (div_pos hh₀ hr2))
  have hgood : ∀ᶠ h in 𝓝[>] (0 : ℝ), r ^ 2 * h ≤ h₀ ∧
      f (r * h) - f h = h ^ p * A h ∧ f (r ^ 2 * h) - f (r * h) = h ^ p * B h := by
    filter_upwards [self_mem_nhdsWithin, hsmall] with h (hh : 0 < h) hh'
    have h3 : r ^ 2 * h ≤ h₀ := by
      rw [lt_div_iff₀ hr2] at hh'
      linarith
    have hr1 : 1 ≤ r := hr.le
    have h2 : r * h ≤ h₀ := by nlinarith
    have h1 : h ≤ h₀ := by nlinarith
    have hhp : 0 < h ^ p := Real.rpow_pos_of_pos hh p
    have e₂ : (r * h) ^ p = r ^ p * h ^ p := Real.mul_rpow hr0.le hh.le
    have e₃ : (r ^ 2 * h) ^ p = (r ^ p) ^ 2 * h ^ p := by
      rw [Real.mul_rpow hr2.le hh.le, Real.rpow_pow_comm hr0.le]
    refine ⟨h3, ?_, ?_⟩
    · rw [hf h hh h1, hf (r * h) (mul_pos hr0 hh) h2, e₂, hA]
      field_simp
      ring
    · rw [hf (r * h) (mul_pos hr0 hh) h2, hf (r ^ 2 * h) (mul_pos hr2 hh) h3, e₂, e₃, hB]
      field_simp
      ring
  have hratio : ∀ᶠ h in 𝓝[>] (0 : ℝ),
      threeGridRatio (f h) (f (r * h)) (f (r ^ 2 * h)) = B h / A h := by
    filter_upwards [self_mem_nhdsWithin, hgood] with h (hh : 0 < h) ⟨_, eA, eB⟩
    rw [threeGridRatio_eq, eA, eB, mul_div_mul_left _ _ (Real.rpow_pos_of_pos hh p).ne']
  have tρ : Tendsto (fun h ↦ threeGridRatio (f h) (f (r * h)) (f (r ^ 2 * h))) (𝓝[>] 0)
      (𝓝 (r ^ p)) :=
    tBA.congr' (hratio.mono fun _ e ↦ e.symm)
  refine ⟨fun h ↦ Real.log (threeGridRatio (f h) (f (r * h)) (f (r ^ 2 * h))) / Real.log r,
    ?_, ?_⟩
  · filter_upwards [self_mem_nhdsWithin, hgood, tA.eventually_ne hA0,
      tρ.eventually (lt_mem_nhds hpos)] with h (hh : 0 < h) ⟨h3, eA, _⟩ hAh hρ
    refine ⟨h3, observedOrder_eq_some_iff.mpr ⟨⟨hr, ?_, hρ⟩, rfl⟩⟩
    rw [← sub_ne_zero, eA]
    exact mul_ne_zero (Real.rpow_pos_of_pos hh p).ne' hAh
  · have hl := ((Real.continuousAt_log hpos.ne').tendsto.comp tρ).div_const (Real.log r)
    rwa [Real.log_rpow hr0, mul_div_assoc, div_self hlog, mul_one] at hl

end MathlibExt.Analysis.Numerical
