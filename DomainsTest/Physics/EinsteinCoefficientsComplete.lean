/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Physics.EinsteinCoefficientsComplete
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Algebra.Order.Field

namespace DomainsTest.Physics.EinsteinCoefficientsComplete

open WantedExt.Physics

/-- Positive nonzero test for `einstein_coefficients_from_detailed_balance`:
concrete two-level system with `g₁ = 1`, `g₂ = 2`, `ħ = 1`, `ω = 2`, `kB = 1`, `c = 1`,
`B₁₂ = 2`, `B₂₁ = 1`, `A₂₁ = 8 / π ^ 2`, and Planckian radiation density
`u T = (8 / π ^ 2) / (exp (2 / T) - 1)`. -/
theorem einstein_coefficients_positive_example :
    let u : ℝ → ℝ := fun T => (8 / Real.pi ^ 2) / (Real.exp (2 / T) - 1)
    ((1 : ℕ) : ℝ) * 2 = ((2 : ℕ) : ℝ) * 1 ∧
      (∀ T : ℝ, 0 < T →
        u T = ((8 / Real.pi ^ 2) / 1) / (Real.exp (1 * 2 / (1 * T)) - 1)) ∧
      (8 / Real.pi ^ 2) / 1 = 1 * 2 ^ 3 / (Real.pi ^ 2 * 1 ^ 3) := by
  intro u
  let N₁ : ℝ → ℝ := fun _ => 1
  let N₂ : ℝ → ℝ := fun T => 2 * Real.exp (-(2 / T))
  have hPiPos : (0 : ℝ) < Real.pi ^ 2 := pow_pos Real.pi_pos 2
  have hA : (0 : ℝ) < 8 / Real.pi ^ 2 := div_pos (by norm_num) hPiPos
  have huPos : ∀ T : ℝ, 0 < T → 0 < u T := by
    intro T hT
    have hDen : 0 < Real.exp (2 / T) - 1 := by
      linarith [Real.one_lt_exp_iff.mpr (div_pos (by norm_num : (0 : ℝ) < 2) hT)]
    exact div_pos hA hDen
  have hBoltz : ∀ T : ℝ, 0 < T →
      N₂ T / N₁ T = ((2 : ℕ) / (1 : ℕ) : ℝ) *
        (Chemistry.FiniteEnsembles.boltzmannProb
          (Chemistry.FiniteEnsembles.twoLevelEnergy (1 * 2)) (1 / (1 * T)) 1 /
        Chemistry.FiniteEnsembles.boltzmannProb
          (Chemistry.FiniteEnsembles.twoLevelEnergy (1 * 2)) (1 / (1 * T)) 0) := by
    intro T _hT
    have hZ : Chemistry.FiniteEnsembles.partitionFunction
        (Chemistry.FiniteEnsembles.twoLevelEnergy (1 * 2)) (1 / (1 * T)) ≠ 0 :=
      (Chemistry.FiniteEnsembles.partitionFunction_pos _ _).ne'
    simp only [Chemistry.FiniteEnsembles.boltzmannProb, div_div_div_cancel_right₀ hZ,
      Chemistry.FiniteEnsembles.twoLevelEnergy_one,
      Chemistry.FiniteEnsembles.twoLevelEnergy_zero,
      mul_zero, Real.exp_zero, div_one, N₁, N₂, Nat.cast_ofNat, Nat.cast_one]
    congr 2
    ring
  have hBal : ∀ T : ℝ, 0 < T → N₁ T * 2 * u T = N₂ T * (8 / Real.pi ^ 2 + 1 * u T) := by
    intro T hT
    have hDen : Real.exp (2 / T) - 1 ≠ 0 := by
      linarith [Real.one_lt_exp_iff.mpr (div_pos (by norm_num : (0 : ℝ) < 2) hT)]
    have hExp : Real.exp (-(2 / T)) * Real.exp (2 / T) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    simp only [N₁, N₂, u, one_mul]
    field_simp [hDen]
    rw [sub_add_cancel, hExp]
  have hUnb : Filter.Tendsto u Filter.atTop Filter.atTop := by
    have hArg : Filter.Tendsto (fun T : ℝ => 2 / T) Filter.atTop (nhds 0) := by
      simpa [div_eq_mul_inv] using tendsto_inv_atTop_zero.const_mul (2 : ℝ)
    have hSub : Filter.Tendsto (fun T : ℝ => Real.exp (2 / T) - 1) Filter.atTop (nhds 0) := by
      simpa [Real.exp_zero, Function.comp_def] using
        ((Real.continuous_exp.tendsto 0).comp hArg).sub_const (1 : ℝ)
    have hPosEv : ∀ᶠ T : ℝ in Filter.atTop, 0 < Real.exp (2 / T) - 1 := by
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with T hT
      linarith [Real.one_lt_exp_iff.mpr (div_pos (by norm_num : (0 : ℝ) < 2) hT)]
    have hGt : Filter.Tendsto (fun T : ℝ => Real.exp (2 / T) - 1)
        Filter.atTop (nhdsWithin 0 (Set.Ioi 0)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hSub hPosEv
    have hInv : Filter.Tendsto (fun T : ℝ => (Real.exp (2 / T) - 1)⁻¹)
        Filter.atTop Filter.atTop := by
      simpa [Function.comp_def] using tendsto_inv_nhdsGT_zero.comp hGt
    simpa [u, div_eq_mul_inv] using Filter.Tendsto.const_mul_atTop hA hInv
  have hRes := einstein_coefficients_from_detailed_balance
    1 2 1 2 1 (8 / Real.pi ^ 2) 2 1 u N₁ N₂
    (by decide) (by decide) one_pos (by norm_num) one_pos
    hA (by norm_num) one_pos huPos (fun _ _ => one_pos)
    (fun T _ => mul_pos (by norm_num) (Real.exp_pos _))
    hBoltz hBal hUnb
  refine ⟨hRes.1, hRes.2.1, ?_⟩
  refine hRes.2.2 1 one_pos ?_
  intro T _hT
  simp only [u, one_mul, one_pow, mul_one, mul_one_div]
  norm_num

/-- Genuine negative boundary test: dropping `hUnbounded` while keeping all positivity,
Boltzmann-ratio, and detailed-balance hypotheses allows `g₁ * B₁₂ ≠ g₂ * B₂₁` with a bounded
radiation density `u T = 1 / (2 * exp (1 / T) - 1) ≤ 1`. -/
theorem einstein_coefficients_fails_without_unbounded :
    let u : ℝ → ℝ := fun T => 1 / (2 * Real.exp (1 / T) - 1)
    let N₁ : ℝ → ℝ := fun _ => 1
    let N₂ : ℝ → ℝ := fun T => Real.exp (-(1 / T))
    (∀ T : ℝ, 0 < T → 0 < u T) ∧
      (∀ T : ℝ, 0 < T →
        N₂ T / N₁ T = ((1 : ℕ) / (1 : ℕ) : ℝ) *
          (Chemistry.FiniteEnsembles.boltzmannProb
            (Chemistry.FiniteEnsembles.twoLevelEnergy (1 * 1)) (1 / (1 * T)) 1 /
          Chemistry.FiniteEnsembles.boltzmannProb
            (Chemistry.FiniteEnsembles.twoLevelEnergy (1 * 1)) (1 / (1 * T)) 0)) ∧
      (∀ T : ℝ, 0 < T → N₁ T * 2 * u T = N₂ T * (1 + 1 * u T)) ∧
      ¬ Filter.Tendsto u Filter.atTop Filter.atTop ∧
      ((1 : ℕ) : ℝ) * 2 ≠ ((1 : ℕ) : ℝ) * 1 := by
  intro u N₁ N₂
  refine ⟨?_, ?_, ?_, ?_, by norm_num⟩
  · intro T hT
    have hExp : 1 < Real.exp (1 / T) := Real.one_lt_exp_iff.mpr (div_pos one_pos hT)
    exact div_pos one_pos (by linarith)
  · intro T _hT
    have hZ : Chemistry.FiniteEnsembles.partitionFunction
        (Chemistry.FiniteEnsembles.twoLevelEnergy (1 * 1)) (1 / (1 * T)) ≠ 0 :=
      (Chemistry.FiniteEnsembles.partitionFunction_pos _ _).ne'
    simp only [Chemistry.FiniteEnsembles.boltzmannProb, div_div_div_cancel_right₀ hZ,
      Chemistry.FiniteEnsembles.twoLevelEnergy_one,
      Chemistry.FiniteEnsembles.twoLevelEnergy_zero,
      mul_zero, Real.exp_zero, div_one, N₁, N₂, Nat.cast_one]
    rw [one_mul]
    congr 1
    ring
  · intro T hT
    have hExp : 1 < Real.exp (1 / T) := Real.one_lt_exp_iff.mpr (div_pos one_pos hT)
    have hDen : 2 * Real.exp (1 / T) - 1 ≠ 0 := by linarith
    have hProd : Real.exp (-(1 / T)) * Real.exp (1 / T) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    simp only [N₁, N₂, u, one_mul]
    field_simp [hDen]
    calc (2 : ℝ) = 2 * (Real.exp (-(1 / T)) * Real.exp (1 / T)) := by rw [hProd, mul_one]
      _ = Real.exp (-(1 / T)) * (2 * Real.exp (1 / T) - 1 + 1) := by ring
  · intro hUnb
    have hGt : ∀ᶠ T : ℝ in Filter.atTop, 1 < u T :=
      hUnb.eventually (Filter.eventually_gt_atTop (1 : ℝ))
    have hPos : ∀ᶠ T : ℝ in Filter.atTop, (0 : ℝ) < T := Filter.eventually_gt_atTop 0
    obtain ⟨T, hTgt, hTpos⟩ := (hGt.and hPos).exists
    have hExp : 1 < Real.exp (1 / T) := Real.one_lt_exp_iff.mpr (div_pos one_pos hTpos)
    have hLe : u T ≤ 1 := by
      change 1 / (2 * Real.exp (1 / T) - 1) ≤ 1
      rw [div_le_one (by linarith)]
      linarith
    linarith

end DomainsTest.Physics.EinsteinCoefficientsComplete
