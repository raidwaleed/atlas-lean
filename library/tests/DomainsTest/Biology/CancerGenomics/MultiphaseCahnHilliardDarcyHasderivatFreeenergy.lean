/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.CancerGenomics.MultiphaseCahnHilliardDarcyHasderivatFreeenergy
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Tests for the energy identity

An explicit smooth solution on the unit interval, with constant volume fractions $(2, -1)$ and one
species of density $e^t$ produced at the rate $\sigma$, has chemical free energy $\sigma^2 / 2$;
the energy identity gives its derivative $e^{2t}$. One volume fraction is negative, so the test
covers solutions outside the Gibbs simplex. A second test specialises the identity to solutions
without sources whose energy flux is divergence free.

## Source

H. Garcke, K. F. Lam, R. Nürnberg, E. Sitka, *A multiphase Cahn–Hilliard–Darcy model for tumour
growth with necrosis*, Math. Models Methods Appl. Sci. 28 (2018) 525–577, arXiv:1701.06656.
Equation, theorem and section numbers follow arXiv:1701.06656v1.
-/

namespace DomainsTest.Biology.CancerGenomics.MultiphaseCahnHilliardDarcyHasderivatFreeenergy

open MeasureTheory MetaMathlibExt
open Domains.Biology.CancerGenomics.MultiphaseCahnHilliardDarcy
open WantedExt.Biology.CancerGenomics.MultiphaseCahnHilliardDarcyWanted
open scoped ContDiff

private noncomputable def growthModel : Model 2 1 1 where
  K := 1
  A := 1
  B := 1
  Ψ _ := 0
  a _ _ := 0
  N _ s := s 0 ^ 2 / 2
  C _ _ := 1
  D _ _ := 1
  U _ _ := 0
  S _ s := s
  K_pos := one_pos
  A_pos := one_pos
  B_pos := one_pos
  contDiff_Ψ := contDiff_const
  contDiff_a := contDiff_const
  contDiff_N := by fun_prop
  contDiff_C _ _ := contDiff_const
  contDiff_D _ _ := contDiff_const

private noncomputable def growthState : State 2 1 1 where
  v _ _ := 0
  p _ _ := 0
  φ _ _ := ![2, -1]
  μ _ _ := 0
  σ t _ _ := Real.exp t

private theorem speciesPot_growth (t : ℝ) (x : Fin 1 → ℝ) (m : Fin 1) :
    speciesPot growthModel growthState t x m = Real.exp t := by
  obtain rfl := Subsingleton.elim m 0
  have h : HasDerivAt (fun h : ℝ => (Real.exp t + h) ^ 2 / 2) (Real.exp t) 0 := by
    convert (((hasDerivAt_id (0 : ℝ)).const_add (Real.exp t)).pow 2).div_const 2 using 1 <;>
      simp
  simpa [speciesPot, chemSpecies, partialDeriv, growthModel, growthState] using h.deriv

private theorem speciesFlux_growth (t : ℝ) (x : Fin 1 → ℝ) (m k : Fin 1) :
    speciesFlux growthModel growthState t x m k = 0 := by
  simp [speciesFlux, spatialGrad, speciesPot_growth, partialDeriv]

private theorem isSmoothSolution_growth (Ω : Set (Fin 1 → ℝ)) :
    IsSmoothSolution growthModel growthState Set.univ Ω where
  contDiff_v _ := contDiff_const
  contDiff_p := contDiff_const
  contDiff_φ _ := contDiff_const
  contDiff_μ _ := contDiff_const
  contDiff_σ _ := Real.contDiff_exp.comp contDiff_fst
  sum_φ _ _ _ _ := by norm_num [growthState, Fin.sum_univ_two]
  div_v _ _ _ _ := by simp [spatialDiv, partialDeriv, growthModel, growthState]
  darcy _ _ _ _ _ := by simp [spatialGrad, partialDeriv, growthModel, growthState]
  phase_eq _ _ _ _ _ := by
    simp [timeDeriv, spatialDiv, phaseFlux, spatialGrad, projChemPot, tangentProj, partialDeriv,
      growthModel, growthState]
  chemPot_eq _ _ _ _ _ := by
    simp [gradEnergyPhase, gradEnergyGrad, chemPhase, spatialDiv, partialDeriv, growthModel,
      growthState]
  species_eq _ _ _ _ _ := by
    simp only [speciesFlux_growth]
    simp [timeDeriv, spatialDiv, partialDeriv, growthModel, growthState]

-- The second volume fraction of this solution is negative.
example (t : ℝ) (x : Fin 1 → ℝ) : growthState.φ t x 1 < 0 := by
  norm_num [growthState]

-- The species source is the only power that acts, and the free energy grows at the rate `e²ᵗ`.
example (t : ℝ) :
    HasDerivAt (freeEnergy growthModel growthState (Set.univ.pi fun _ => Set.Ioo 0 1))
      (Real.exp t ^ 2) t := by
  have hb : Bornology.IsBounded (Set.univ.pi fun _ : Fin 1 => Set.Ioo (0 : ℝ) 1) :=
    Bornology.IsBounded.pi fun _ => Metric.isBounded_Ioo 0 1
  have h := hasDerivAt_freeEnergy growthModel growthState isOpen_univ
    (isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioo) hb (isSmoothSolution_growth _)
    (Set.mem_univ t)
  convert h using 1
  have hF (x : Fin 1 → ℝ) : -dissipation growthModel growthState t x +
      sourcePower growthModel growthState t x - volumeChangePower growthModel growthState t x +
      spatialDiv (energyFlux growthModel growthState t) x = Real.exp t ^ 2 := by
    have hE : energyFlux growthModel growthState t = 0 := by
      funext y k
      simp only [energyFlux, speciesFlux_growth]
      simp [phaseFlux, spatialGrad, projChemPot, tangentProj, timeDeriv, partialDeriv,
        growthModel, growthState]
    simp only [hE, dissipation, sourcePower, volumeChangePower, speciesFlux_growth,
      speciesPot_growth]
    simp [spatialDiv, phaseFlux, spatialGrad, projChemPot, tangentProj, partialDeriv,
      growthModel, growthState, sq]
  simp [hF, Measure.real, Real.volume_pi_Ioo]

-- Without sources and with a divergence-free energy flux, the free energy changes at minus the
-- integrated dissipation.
example {L M d : ℕ} (P : Model L M d) (X : State L M d) {I : Set ℝ} {Ω : Set (Fin d → ℝ)}
    (hI : IsOpen I) (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hX : IsSmoothSolution P X I Ω)
    (hU : ∀ t ∈ I, ∀ x ∈ Ω, P.U (X.φ t x) (X.σ t x) = 0)
    (hS : ∀ t ∈ I, ∀ x ∈ Ω, P.S (X.φ t x) (X.σ t x) = 0)
    (hflux : ∀ t ∈ I, ∀ x ∈ Ω, spatialDiv (energyFlux P X t) x = 0) {t : ℝ} (ht : t ∈ I) :
    deriv (freeEnergy P X Ω) t = -∫ x in Ω, dissipation P X t x := by
  rw [(hasDerivAt_freeEnergy P X hI hΩ hΩb hX ht).deriv, ← integral_neg]
  refine setIntegral_congr_fun hΩ.measurableSet fun x hx => ?_
  simp [sourcePower, volumeChangePower, hU t ht x hx, hS t ht x hx, hflux t ht x hx]

end DomainsTest.Biology.CancerGenomics.MultiphaseCahnHilliardDarcyHasderivatFreeenergy
