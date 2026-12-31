/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.CancerGenomics.KineticTumourGalerkin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! Checks for the two equilibrium branches and a non-diagonal two-mode projection. -/

open MeasureTheory Set
open Domains.Biology.CancerGenomics.KineticTumourGrowth
open Domains.Biology.CancerGenomics.KineticTumourGalerkin

namespace DomainsTest.Biology.CancerGenomics.KineticTumourGalerkin

noncomputable section

private abbrev Params := (univ : Set (Fin 1 → ℝ))
private def point (a : ℝ) : Params := ⟨fun _ => a, mem_univ _⟩
private def growth (z : Params) : ℝ := if z.val 0 < 0 then 1 / 4 else 3 / 4
private lemma growth_mem (z : Params) : growth z ∈ Ioo 0 1 := by
  unfold growth
  split <;> norm_num

-- The endpoints of the exponent range select different stationary laws.
example (z : Params) :
    IsNoFluxEquilibrium (growth z) 1 1 0 (lognormalEquilibrium (growth z) 1 1) ∧
    IsNoFluxEquilibrium (growth z) 1 1 (-1) (amorosoEquilibrium (growth z) 1 1 (-1)) := by
  have E := (fokkerPlanck_equilibria_galerkin (xL := fun _ => 1) growth_mem
    (fun _ => one_pos) one_ne_zero).2.2.1 z
  exact ⟨by simpa using (E 0 (by norm_num)).1, by simpa using (E (-1) (by norm_num)).1⟩

private def law : Measure Params :=
  (2⁻¹ : ENNReal) • (Measure.dirac (point (-1)) + Measure.dirac (point 1))

private instance : IsProbabilityMeasure law :=
  ⟨by simp [law, ← two_mul, ENNReal.mul_inv_cancel]⟩

private lemma finiteTest (g : Params → ℝ) : Integrable g law := by
  apply Integrable.smul_measure _ (by simp)
  exact (integrable_dirac eNorm_lt_top).add_measure (integrable_dirac eNorm_lt_top)

private lemma average (g : Params → ℝ) :
    (∫ z, g z ∂law) = (g (point (-1)) + g (point 1)) / 2 := by
  rw [law, integral_smul_measure, integral_add_measure (integrable_dirac eNorm_lt_top)
    (integrable_dirac eNorm_lt_top), integral_dirac, integral_dirac]
  simp [div_eq_mul_inv, mul_comm]

private def mode (k : Fin 2) (z : Params) : ℝ := if k = 0 then 1 else z.val 0
private def coeff (k : Fin 2) (_t x : ℝ) : ℝ := if k = 0 then x else 1

-- At x = 2 the first projected flux has contributions 9/2 (diagonal), 1/8 (mixed) and
-- 2 (diffusion). The test integrates the flux of the original expansion x + z.
example : (∫ z, flux (growth z) 1 1 (-1) (fun x => x + z.val 0) 2 ∂law) = 53 / 8 := by
  have H := (fokkerPlanck_equilibria_galerkin (xL := fun _ => 1) growth_mem
    (fun _ => one_pos) one_ne_zero).2.2.2.2.2 1 law (fun _ => -1) mode coeff
  have hp : ∀ k, ∃ p : MvPolynomial (Fin 1) ℝ, p.totalDegree ≤ 1 ∧
      ∀ z : Params, mode k z = p.eval z.val := by
    intro k
    fin_cases k
    · exact ⟨1, by simp, by simp [mode]⟩
    · exact ⟨MvPolynomial.X 0, by simp, by simp [mode]⟩
  have ho : ∀ k h, (∫ z, mode k z * mode h z ∂law) = if k = h then 1 else 0 := by
    intro k h
    rw [average]
    fin_cases k <;> fin_cases h <;> norm_num [mode, point]
  have hf : ∀ h τ x, 0 < τ → 0 < x → DifferentiableAt ℝ (coeff h τ) x := by
    intro h τ x _ _
    fin_cases h
    · exact differentiableAt_id
    · exact differentiableAt_const _
  have h := (H hp (fun _ _ => finiteTest _) ho (fun _ _ _ _ => finiteTest _) hf).2.2
    0 1 2 one_pos (by norm_num)
  have hflux := h.2.2.2.1
  have two (g : Fin (1 + 1) → ℝ) : ∑ i, g i = g 0 + g 1 := Fin.sum_univ_two g
  have hd : deriv (coeff 0 1) 2 = 1 := (hasDerivAt_id' (2 : ℝ)).deriv
  simp only [two, hd] at hflux
  norm_num [mode, coeff, average, growth, point, transition, Real.rpow_neg_one] at hflux ⊢
  exact hflux

end

end DomainsTest.Biology.CancerGenomics.KineticTumourGalerkin
