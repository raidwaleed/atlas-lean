/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.Chemistry.PlugFlow
public import PhyslibExt.Chemistry.Kinetics.RateLaws
public import PhyslibExt.Engineering.Process.CSTR
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

namespace Chemistry.FirstOrderConversionComparisonWanted

/-- **First-order conversion: plug flow versus a stirred tank.** For an irreversible
first-order reaction in a constant-density liquid, let the rate constant be nonnegative,
the feed concentration, reactor volume and constant volumetric flow be positive, and
`τ = V_R / Q_f` be the common residence time. The hypothesis `hc` is the volume-coordinate
plug-flow balance from `Chemistry.PlugFlow.batch_in_residence_time`, with production law
`fun a ↦ -k * a`. The outlet is the endpoint of `Chemistry.Kinetics.firstOrderSol`, the
batch solution characterized by `Chemistry.Kinetics.firstOrderSol_unique`.

With conversion defined as `1 - c_A / c_Af` and the stirred-tank concentration given by
`Engineering.Process.CSTR.steady`, the conversions are `1 - exp (-k * τ)` and
`k * τ / (1 + k * τ)`. For every nonnegative Damköhler number, the former expression is
at least the latter, with equality exactly at zero. Thus plug flow has at least the
stirred tank's conversion at the same residence time, strictly more when `k * τ > 0`.

Source: J. B. Rawlings and J. G. Ekerdt, *Chemical Reactor Analysis and Design Fundamentals*,
2nd edition, seventh printing (November 2026), §4.7, pp. 156–159, especially Example 4.8,
p. 159. https://sites.engineering.ucsb.edu/~jbraw/chemreacfun/. -/
public theorem firstOrder_conversion_comparison
    (k c_Af V_R Q_f : ℝ) (hk : 0 ≤ k) (hfeed : 0 < c_Af)
    (hV : 0 < V_R) (hQ : 0 < Q_f) (c : ℝ → ℝ) (hc0 : c 0 = c_Af)
    (hc : ∀ v ∈ Set.Icc 0 V_R,
      HasDerivWithinAt c (Q_f⁻¹ • (-k * c v)) (Set.Icc 0 V_R) v) :
    let τ := V_R / Q_f
    let Da := k * τ
    let xPFR := 1 - c V_R / c_Af
    let xCSTR := 1 - Engineering.Process.CSTR.steady V_R Q_f k c_Af / c_Af
    c V_R = Chemistry.Kinetics.firstOrderSol c_Af k τ ∧
    xPFR = 1 - Real.exp (-Da) ∧
    xCSTR = Da / (1 + Da) ∧
    (∀ d : ℝ, 0 ≤ d →
      d / (1 + d) ≤ 1 - Real.exp (-d) ∧
      (1 - Real.exp (-d) = d / (1 + d) ↔ d = 0)) ∧
    xCSTR ≤ xPFR ∧
    (xPFR = xCSTR ↔ Da = 0) ∧
    (0 < Da → xCSTR < xPFR) := by
  intro τ Da xPFR xCSTR
  have hQne : Q_f ≠ 0 := hQ.ne'
  have hfeed_ne : c_Af ≠ 0 := hfeed.ne'
  have hcV : c V_R = Chemistry.Kinetics.firstOrderSol c_Af k τ := by
    let g : ℝ → ℝ := fun v => c v * Real.exp (k * v / Q_f)
    have hg_deriv : ∀ v ∈ Set.Icc 0 V_R, HasDerivWithinAt g 0 (Set.Icc 0 V_R) v := by
      intro v hv
      have hexp : HasDerivWithinAt (fun w => Real.exp (k * w / Q_f))
          (Real.exp (k * v / Q_f) * (k / Q_f)) (Set.Icc 0 V_R) v := by
        have hlin : HasDerivWithinAt (fun w => k * w / Q_f) (k / Q_f) (Set.Icc 0 V_R) v := by
          simpa using ((hasDerivWithinAt_id v (Set.Icc 0 V_R)).const_mul k).div_const Q_f
        exact hlin.exp
      have hmul := (hc v hv).mul hexp
      have hzero : (Q_f⁻¹ • (-k * c v)) * Real.exp (k * v / Q_f) +
          c v * (Real.exp (k * v / Q_f) * (k / Q_f)) = 0 := by
        simp only [smul_eq_mul]
        field_simp [hQne]
        ring
      rwa [hzero] at hmul
    have hg_const : g V_R = g 0 := by
      apply (convex_Icc 0 V_R).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
      · exact fun v hv => (hg_deriv v hv).differentiableWithinAt
      · intro v hv
        rw [(hg_deriv v hv).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc hV v hv)]
        ext
        simp
      · exact ⟨hV.le, le_rfl⟩
      · exact ⟨le_rfl, hV.le⟩
    simp only [g, mul_zero, zero_div, Real.exp_zero, mul_one, hc0] at hg_const
    rw [Chemistry.Kinetics.firstOrderSol]
    have hexp_eq : k * V_R / Q_f = k * τ := by simp only [τ]; ring
    rw [hexp_eq] at hg_const
    have hmul := congrArg (· * Real.exp (-k * τ)) hg_const
    have hcancel : Real.exp (k * τ) * Real.exp (-k * τ) = 1 := by
      rw [← Real.exp_add]
      have : k * τ + -k * τ = 0 := by ring
      rw [this, Real.exp_zero]
    calc c V_R = c V_R * (Real.exp (k * τ) * Real.exp (-k * τ)) := by rw [hcancel, mul_one]
      _ = (c V_R * Real.exp (k * τ)) * Real.exp (-k * τ) := by ring
      _ = c_Af * Real.exp (-k * τ) := hmul
  have hxPFR : xPFR = 1 - Real.exp (-Da) := by
    simp only [xPFR, hcV, Chemistry.Kinetics.firstOrderSol, Da]
    have hneg : -k * τ = -(k * τ) := by ring
    rw [hneg, mul_div_cancel_left₀ _ hfeed_ne]
  have hDa_nonneg : 0 ≤ Da := mul_nonneg hk (div_nonneg hV.le hQ.le)
  have hxCSTR : xCSTR = Da / (1 + Da) := by
    simp only [xCSTR, Engineering.Process.CSTR.steady, Da, τ]
    have hden1 : Q_f + k * V_R ≠ 0 := by positivity
    have hden2 : 1 + k * (V_R / Q_f) ≠ 0 := by positivity
    field_simp [hfeed_ne, hQne, hden1, hden2]
    ring
  have hineq : ∀ d : ℝ, 0 ≤ d →
      d / (1 + d) ≤ 1 - Real.exp (-d) ∧
      (1 - Real.exp (-d) = d / (1 + d) ↔ d = 0) := by
    intro d hd
    have h1d : 0 < 1 + d := by linarith
    have hexp_ge : d + 1 ≤ Real.exp d := Real.add_one_le_exp d
    have hinv : Real.exp (-d) ≤ 1 / (1 + d) := by
      rw [Real.exp_neg, inv_eq_one_div]
      exact one_div_le_one_div_of_le h1d (by linarith)
    have hdiff : d / (1 + d) = 1 - 1 / (1 + d) := by
      field_simp [h1d.ne']
      ring
    refine ⟨by linarith, ?_⟩
    rw [hdiff]
    constructor
    · intro heq
      have hre : Real.exp (-d) = 1 / (1 + d) := by linarith
      rw [Real.exp_neg, one_div, inv_inj] at hre
      by_contra hne
      have hlt := Real.add_one_lt_exp hne
      linarith
    · rintro rfl
      norm_num
  have hDa := hineq Da hDa_nonneg
  refine ⟨hcV, hxPFR, hxCSTR, hineq, ?_, ?_, ?_⟩
  · rw [hxPFR, hxCSTR]
    exact hDa.1
  · rw [hxPFR, hxCSTR]
    exact hDa.2
  · intro hpos
    rw [hxPFR, hxCSTR]
    exact lt_of_le_of_ne hDa.1 fun h => hpos.ne' (hDa.2.mp h.symm)

end Chemistry.FirstOrderConversionComparisonWanted
