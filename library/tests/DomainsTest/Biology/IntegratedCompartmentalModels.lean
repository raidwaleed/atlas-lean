/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.IntegratedCompartmentalModels
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Tests for the integrated form of compartmental epidemic models

The tests use one infectious compartment with recovery rate `1`, so that `Σ = -1`, `U` reads the
compartment and the infectivity kernel is `exp (-τ) V`.

* The constant state `1` solves the integrated ODE for the population size `1 / (1 - exp (-1))`.
  The theorem gives its renewal equation, which is the integral of `exp (-τ)` over `[0, ∞)`.
* For `V = 1`, every Kermack–McKendrick history satisfies the conservation law `S + F + w = N`,
  and the
  disease-free history meets all the hypotheses.
* For `V = 0` the state `exp (-t)` solves the integrated ODE but not the renewal equation, so the
  boundary condition in the infinite past cannot be dropped.
-/

namespace DomainsTest.Biology.IntegratedCompartmentalModels

open MeasureTheory Filter WantedExt.Biology.IntegratedCompartmentalModelsWanted
open scoped Topology

private abbrev State := Fin 1 → ℝ

/-- Recovery at rate `1` from a single compartment. -/
private noncomputable def recovery : State →L[ℝ] State := -1

/-- The functional that reads the single compartment. -/
private noncomputable def readout : State →L[ℝ] ℝ := ContinuousLinearMap.proj 0

private theorem recovery_apply (v : State) : recovery v = -v := rfl

private theorem readout_apply (v : State) : readout v = v 0 := rfl

private theorem exp_recovery (τ : ℝ) (v : State) :
    (NormedSpace.exp (τ • recovery)) v = Real.exp (-τ) • v := by
  have h : τ • recovery = algebraMap ℝ (State →L[ℝ] State) (-τ) := by
    ext v
    simp [recovery_apply, Algebra.algebraMap_eq_smul_one]
  rw [h, ← NormedSpace.algebraMap_exp_comm, Algebra.algebraMap_eq_smul_one, Real.exp_eq_exp_ℝ]
  rfl

private theorem kernel_recovery (V : State) (τ : ℝ) :
    infectionKernel readout recovery V τ = Real.exp (-τ) * V 0 := by
  simp [infectionKernel, exp_recovery, readout_apply]

private theorem stable_recovery : ∀ z ∈ spectrum ℂ
    ((LinearMap.toMatrix' recovery.toLinearMap).map Complex.ofReal), z.re < 0 := by
  have h : (LinearMap.toMatrix' recovery.toLinearMap).map Complex.ofReal =
      algebraMap ℂ (Matrix (Fin 1) (Fin 1) ℂ) (-1) := by
    ext i j
    fin_cases i
    fin_cases j
    simp [LinearMap.toMatrix'_apply, recovery_apply, Matrix.algebraMap_matrix_apply]
  rw [h, spectrum.scalar_eq]
  simp

private theorem kernel_nonneg {V : State} (hV : 0 ≤ V 0) :
    ∀ τ, 0 ≤ τ → 0 ≤ infectionKernel readout recovery V τ := fun τ _ => by
  rw [kernel_recovery]
  positivity

/-- The population size for which the constant state `1` is an equilibrium. -/
private noncomputable def size : ℝ := (1 - Real.exp (-1))⁻¹

private theorem one_sub_exp_pos : 0 < 1 - Real.exp (-1) :=
  sub_pos.2 (Real.exp_lt_one_iff.2 (by norm_num))

private theorem response_size : response size 1 = 1 :=
  inv_mul_cancel₀ one_sub_exp_pos.ne'

private theorem equilibrium_ode :
    IntegratedODE size readout recovery 1 (fun _ => (1 : State)) := by
  intro t
  have h : recovery (1 : State) + response size (readout (1 : State)) • (1 : State) = 0 := by
    rw [recovery_apply, readout_apply, Pi.one_apply, response_size, one_smul, neg_add_cancel]
  rw [h]
  exact hasDerivAt_const t 1

/-- The equilibrium is bounded in the past, so it satisfies the boundary condition and renewal. -/
private theorem equilibrium_renewal :
    RenewalEquation size readout recovery 1 (fun _ => 1) := by
  have hmodel := integrated_compartmental_models 1 size (inv_pos.2 one_sub_exp_pos) readout
    recovery 1 stable_recovery (kernel_nonneg zero_le_one)
  have hpast : PastBoundary recovery (fun _ => (1 : State)) :=
    hmodel.2.2.1 _ ⟨‖(1 : State)‖, fun _ _ => le_rfl⟩
  refine ((hmodel.2.1 _ equilibrium_ode hpast).2.2 fun t => ?_).2
  simp only [exp_recovery, readout_apply, Pi.one_apply]
  exact ((Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi
    (integrableOn_exp_neg_Ioi 0)).smul_const (1 : State)).smul (response size 1)

/-- The renewal equation of the equilibrium is the known integral of `exp (-τ)`. -/
example : ∫ τ in Set.Ici (0 : ℝ), Real.exp (-τ) = 1 := by
  have h := equilibrium_renewal 0
  simp only [kernel_recovery, response_size, Pi.one_apply, mul_one] at h
  exact h.symm

/-- Conservation law of the one-compartment epidemic: the susceptibles, the force of infection
and the cumulative force of infection add up to the population size. -/
private theorem conservation {N : ℝ} (hN : 0 < N) {F S : ℝ → ℝ} (hF : Continuous F)
    (hF0 : ∀ t, 0 ≤ F t) (hFint : ∀ t, IntegrableOn F (Set.Iic t))
    (hFpast : Tendsto F atBot (𝓝 0)) (hS : ∀ t, HasDerivAt S (-(F t * S t)) t)
    (hSpast : Tendsto S atBot (𝓝 N))
    (hforce : ∀ t, F t = ∫ τ in Set.Ici (0 : ℝ), Real.exp (-τ) * F (t - τ) * S (t - τ))
    (t : ℝ) : S t + F t + ∫ s in Set.Iic t, F s = N := by
  obtain ⟨hw, hSw, -, hode, hwQ, -⟩ := (integrated_compartmental_models 1 N hN readout recovery 1
    stable_recovery (kernel_nonneg zero_le_one)).2.2.2 F S hF hF0 hFint hFpast hS hSpast
    (by simpa only [kernel_recovery, Pi.one_apply, mul_one] using hforce)
  have hd := (readout.hasFDerivAt.comp_hasDerivAt t (hode t)).congr_of_eventuallyEq
    (Eventually.of_forall hwQ)
  have h := (hw t).unique hd
  rw [← hwQ t, map_add, recovery_apply, map_neg, ← hwQ t, map_smul, readout_apply, Pi.one_apply,
    smul_eq_mul, mul_one, response] at h
  rw [hSw t]
  linarith

/-- The disease-free history satisfies every hypothesis of the epidemic part. -/
example {N : ℝ} (hN : 0 < N) :
    IntegratedODE N readout recovery 1 (integratedState N recovery 1 fun _ => 0) ∧
      N + 0 + ∫ _ in Set.Iic (0 : ℝ), (0 : ℝ) = N := by
  refine ⟨((integrated_compartmental_models 1 N hN readout recovery 1 stable_recovery
    (kernel_nonneg zero_le_one)).1 (fun _ => 0) continuous_const tendsto_const_nhds
    fun t => by simp [response]).2.1, ?_⟩
  exact conservation hN (F := fun _ => 0) (S := fun _ => N) continuous_const (fun _ => le_rfl)
    (fun _ => integrableOn_zero) tendsto_const_nhds
    (fun t => by simpa using hasDerivAt_const t N) tendsto_const_nhds (by simp) 0

/-- With no entry into the compartment, `exp (-t)` solves the integrated ODE. -/
private theorem decaying_ode :
    IntegratedODE 1 readout recovery 0 (fun t => (fun _ => Real.exp (-t) : State)) := by
  intro t
  refine hasDerivAt_pi.2 fun i => ?_
  simpa [recovery_apply] using (hasDerivAt_neg t).exp

/-- That solution does not satisfy renewal. -/
private theorem decaying_not_renewal :
    ¬ RenewalEquation 1 readout recovery 0 (fun t => Real.exp (-t)) := by
  intro h
  simpa [kernel_recovery] using h 0

/-- By the converse part of the theorem it violates the boundary condition. -/
example : ¬ PastBoundary recovery (fun t => (fun _ => Real.exp (-t) : State)) := by
  intro hpast
  refine decaying_not_renewal
    (((integrated_compartmental_models 1 1 one_pos readout recovery 0 stable_recovery
      (kernel_nonneg le_rfl)).2.1 _ decaying_ode hpast).2.2 fun t => ?_).2
  simp

end DomainsTest.Biology.IntegratedCompartmentalModels
