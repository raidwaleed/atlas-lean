/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.Chemistry.FiniteEnsembles
public import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Algebra.Order.Field

namespace WantedExt.Physics

private lemma boltzmannProb_twoLevel_ratio (Δ β : ℝ) :
    Chemistry.FiniteEnsembles.boltzmannProb
      (Chemistry.FiniteEnsembles.twoLevelEnergy Δ) β 1 /
    Chemistry.FiniteEnsembles.boltzmannProb
      (Chemistry.FiniteEnsembles.twoLevelEnergy Δ) β 0 =
      Real.exp (-β * Δ) := by
  have hZ : Chemistry.FiniteEnsembles.partitionFunction
      (Chemistry.FiniteEnsembles.twoLevelEnergy Δ) β ≠ 0 :=
    (Chemistry.FiniteEnsembles.partitionFunction_pos _ _).ne'
  simp only [Chemistry.FiniteEnsembles.boltzmannProb,
    Chemistry.FiniteEnsembles.twoLevelEnergy_one,
    Chemistry.FiniteEnsembles.twoLevelEnergy_zero,
    mul_zero, Real.exp_zero, div_div_div_cancel_right₀ hZ, div_one]

private lemma tendsto_exp_div_mul_atTop {a : ℝ} :
    Filter.Tendsto (fun T : ℝ => Real.exp (a / T)) Filter.atTop (nhds 1) := by
  have h0 : Filter.Tendsto (fun T : ℝ => a / T) Filter.atTop (nhds 0) := by
    simpa [div_eq_mul_inv] using tendsto_inv_atTop_zero.const_mul a
  simpa [Real.exp_zero, Function.comp_def] using (Real.continuous_exp.tendsto 0).comp h0

/-- Einstein coefficients from detailed balance for two levels of positive finite degeneracies
`g₁`, `g₂` and positive energy gap `ħ * ω`. All physical constants and coefficients are positive;
the coefficients are independent of temperature. The populations `N₁ T`, `N₂ T` are positive.
Their Boltzmann ratio is expressed using `Chemistry.FiniteEnsembles.boltzmannProb` for the
auxiliary two-state energies `0`, `ħ * ω`: its common normalization cancels, and multiplying
the probability ratio by `g₂ / g₁` gives `(g₂ / g₁) * exp (-(ħ * ω) / (kB * T))`.

The isotropic radiation energy density `u T` is per unit angular frequency at `ω`; absorption,
stimulated emission and spontaneous emission are the only transitions, with rates per atom
`B₁₂ * u T`, `B₂₁ * u T` and `A₂₁`. Detailed balance at every positive temperature, and
`u T → ∞` as `T → ∞`, force `g₁ * B₁₂ = g₂ * B₂₁` and the stated equilibrium density.
If that density is Planck's law for a positive speed of light `c`, then
`A₂₁ / B₂₁ = ħ * ω ^ 3 / (π ^ 2 * c ^ 3)`.

Sources: R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Vol. I,
New Millennium Edition (Basic Books, 2010), §42-5,
https://www.feynmanlectures.caltech.edu/I_42.html; R. C. Hilborn, *Einstein coefficients,
cross sections, f values, dipole moments, and all that*, revised (2002), §III, Eqs. (10)–(13),
https://arxiv.org/abs/physics/0202029v1. -/
public theorem einstein_coefficients_from_detailed_balance
    (g₁ g₂ : ℕ) (ħ ω kB A₂₁ B₁₂ B₂₁ : ℝ) (u N₁ N₂ : ℝ → ℝ)
    (hg₁ : 0 < g₁) (hg₂ : 0 < g₂) (hħ : 0 < ħ) (hω : 0 < ω) (hkB : 0 < kB)
    (hA₂₁ : 0 < A₂₁) (hB₁₂ : 0 < B₁₂) (hB₂₁ : 0 < B₂₁)
    (hu : ∀ T : ℝ, 0 < T → 0 < u T)
    (hN₁ : ∀ T : ℝ, 0 < T → 0 < N₁ T)
    (hN₂ : ∀ T : ℝ, 0 < T → 0 < N₂ T)
    (hBoltzmann : ∀ T : ℝ, 0 < T →
      N₂ T / N₁ T = ((g₂ : ℝ) / (g₁ : ℝ)) *
        (Chemistry.FiniteEnsembles.boltzmannProb
          (Chemistry.FiniteEnsembles.twoLevelEnergy (ħ * ω)) (1 / (kB * T)) 1 /
        Chemistry.FiniteEnsembles.boltzmannProb
          (Chemistry.FiniteEnsembles.twoLevelEnergy (ħ * ω)) (1 / (kB * T)) 0))
    (hBalance : ∀ T : ℝ, 0 < T →
      N₁ T * B₁₂ * u T = N₂ T * (A₂₁ + B₂₁ * u T))
    (hUnbounded : Filter.Tendsto u Filter.atTop Filter.atTop) :
    (g₁ : ℝ) * B₁₂ = (g₂ : ℝ) * B₂₁ ∧
      (∀ T : ℝ, 0 < T →
        u T = (A₂₁ / B₂₁) / (Real.exp (ħ * ω / (kB * T)) - 1)) ∧
      (∀ c : ℝ, 0 < c →
        (∀ T : ℝ, 0 < T →
          u T = (ħ * ω ^ 3 / (Real.pi ^ 2 * c ^ 3)) *
            (1 / (Real.exp (ħ * ω / (kB * T)) - 1))) →
        A₂₁ / B₂₁ = ħ * ω ^ 3 / (Real.pi ^ 2 * c ^ 3)) := by
  have _ := hA₂₁
  have _ := hB₁₂
  have _ := hN₂
  have hg₁' : (0 : ℝ) < g₁ := Nat.cast_pos.mpr hg₁
  have hg₂' : (0 : ℝ) < g₂ := Nat.cast_pos.mpr hg₂
  have hLinear : ∀ T : ℝ, 0 < T →
      ((g₁ : ℝ) * B₁₂ * Real.exp (ħ * ω / (kB * T)) - (g₂ : ℝ) * B₂₁) * u T =
        (g₂ : ℝ) * A₂₁ := by
    intro T hT
    have hN₁ne : N₁ T ≠ 0 := (hN₁ T hT).ne'
    have hRatio : N₂ T / N₁ T =
        ((g₂ : ℝ) / (g₁ : ℝ)) * Real.exp (-(ħ * ω / (kB * T))) := by
      rw [hBoltzmann T hT, boltzmannProb_twoLevel_ratio]
      congr 2
      ring
    have hN₂eq : N₂ T =
        ((g₂ : ℝ) / (g₁ : ℝ)) * Real.exp (-(ħ * ω / (kB * T))) * N₁ T := by
      have := congrArg (· * N₁ T) hRatio
      simpa [div_mul_cancel₀ _ hN₁ne] using this
    have hBal := hBalance T hT
    rw [hN₂eq] at hBal
    have hCancelN₁ : B₁₂ * u T =
        ((g₂ : ℝ) / (g₁ : ℝ)) * Real.exp (-(ħ * ω / (kB * T))) * (A₂₁ + B₂₁ * u T) := by
      apply mul_right_cancel₀ hN₁ne
      linarith
    have hMul := congrArg (fun x => (g₁ : ℝ) * Real.exp (ħ * ω / (kB * T)) * x) hCancelN₁
    have hExp : Real.exp (ħ * ω / (kB * T)) * Real.exp (-(ħ * ω / (kB * T))) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hg₁ne : (g₁ : ℝ) ≠ 0 := hg₁'.ne'
    have hEq : (g₁ : ℝ) * B₁₂ * Real.exp (ħ * ω / (kB * T)) * u T =
        (g₂ : ℝ) * (A₂₁ + B₂₁ * u T) := by
      calc (g₁ : ℝ) * B₁₂ * Real.exp (ħ * ω / (kB * T)) * u T
          = (g₁ : ℝ) * Real.exp (ħ * ω / (kB * T)) * (B₁₂ * u T) := by ring
        _ = (g₁ : ℝ) * Real.exp (ħ * ω / (kB * T)) *
              (((g₂ : ℝ) / (g₁ : ℝ)) * Real.exp (-(ħ * ω / (kB * T))) * (A₂₁ + B₂₁ * u T)) :=
            hMul
        _ = ((g₁ : ℝ) * ((g₂ : ℝ) / (g₁ : ℝ))) *
              (Real.exp (ħ * ω / (kB * T)) * Real.exp (-(ħ * ω / (kB * T)))) *
              (A₂₁ + B₂₁ * u T) := by ring
        _ = (g₂ : ℝ) * (A₂₁ + B₂₁ * u T) := by
            rw [mul_div_cancel₀ _ hg₁ne, hExp, mul_one]
    linarith
  have hB : (g₁ : ℝ) * B₁₂ = (g₂ : ℝ) * B₂₁ := by
    have hLhs : Filter.Tendsto
        (fun T : ℝ => (g₁ : ℝ) * B₁₂ * Real.exp (ħ * ω / (kB * T)) - (g₂ : ℝ) * B₂₁)
        Filter.atTop (nhds ((g₁ : ℝ) * B₁₂ - (g₂ : ℝ) * B₂₁)) := by
      have hExp : Filter.Tendsto (fun T : ℝ => Real.exp (ħ * ω / (kB * T)))
          Filter.atTop (nhds 1) := by
        have hEq : (fun T : ℝ => Real.exp (ħ * ω / (kB * T))) =
            (fun T : ℝ => Real.exp ((ħ * ω / kB) / T)) := by
          ext T
          rw [div_div]
        rw [hEq]
        exact tendsto_exp_div_mul_atTop
      simpa [mul_one] using (hExp.const_mul ((g₁ : ℝ) * B₁₂)).sub_const ((g₂ : ℝ) * B₂₁)
    have hRhs : Filter.Tendsto (fun T : ℝ => (g₂ : ℝ) * A₂₁ / u T)
        Filter.atTop (nhds 0) := by
      simpa [div_eq_mul_inv] using
        (tendsto_inv_atTop_zero.comp hUnbounded).const_mul ((g₂ : ℝ) * A₂₁)
    have hEv : (fun T : ℝ => (g₁ : ℝ) * B₁₂ * Real.exp (ħ * ω / (kB * T)) - (g₂ : ℝ) * B₂₁)
        =ᶠ[Filter.atTop] (fun T : ℝ => (g₂ : ℝ) * A₂₁ / u T) := by
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with T hT
      have huNe : u T ≠ 0 := (hu T hT).ne'
      exact eq_div_of_mul_eq huNe (hLinear T hT)
    have hZero : (g₁ : ℝ) * B₁₂ - (g₂ : ℝ) * B₂₁ = 0 :=
      tendsto_nhds_unique hLhs (hRhs.congr' hEv.symm)
    linarith
  have huEq : ∀ T : ℝ, 0 < T →
      u T = (A₂₁ / B₂₁) / (Real.exp (ħ * ω / (kB * T)) - 1) := by
    intro T hT
    have hExpPos : 0 < Real.exp (ħ * ω / (kB * T)) - 1 := by
      have hArg : 0 < ħ * ω / (kB * T) := div_pos (mul_pos hħ hω) (mul_pos hkB hT)
      linarith [Real.one_lt_exp_iff.mpr hArg]
    have hLin := hLinear T hT
    rw [hB] at hLin
    have hFactor : (g₂ : ℝ) * B₂₁ * (Real.exp (ħ * ω / (kB * T)) - 1) * u T =
        (g₂ : ℝ) * A₂₁ := by
      linarith
    have hDenNe : Real.exp (ħ * ω / (kB * T)) - 1 ≠ 0 := hExpPos.ne'
    have hg₂ne : (g₂ : ℝ) ≠ 0 := hg₂'.ne'
    have hB₂₁ne : B₂₁ ≠ 0 := hB₂₁.ne'
    field_simp [hDenNe, hB₂₁ne]
    apply mul_left_cancel₀ hg₂ne
    linarith
  refine ⟨hB, huEq, ?_⟩
  intro c _hc hPlanck
  have h1 : (0 : ℝ) < 1 := one_pos
  have hEq1 := (huEq 1 h1).symm.trans (hPlanck 1 h1)
  have hExpPos : 0 < Real.exp (ħ * ω / (kB * 1)) - 1 := by
    have hArg : 0 < ħ * ω / (kB * 1) := div_pos (mul_pos hħ hω) (mul_pos hkB h1)
    linarith [Real.one_lt_exp_iff.mpr hArg]
  have hDenNe : Real.exp (ħ * ω / (kB * 1)) - 1 ≠ 0 := hExpPos.ne'
  have hEq2 : (A₂₁ / B₂₁) * (Real.exp (ħ * ω / (kB * 1)) - 1)⁻¹ =
      (ħ * ω ^ 3 / (Real.pi ^ 2 * c ^ 3)) * (Real.exp (ħ * ω / (kB * 1)) - 1)⁻¹ := by
    simpa [div_eq_mul_inv] using hEq1
  exact mul_right_cancel₀ (inv_ne_zero hDenNe) hEq2

end WantedExt.Physics
