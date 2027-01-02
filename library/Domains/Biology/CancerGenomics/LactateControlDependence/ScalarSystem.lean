/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.LactateControlDependence.SourceEnergy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Coupled estimates for phase, lactate and damage -/

namespace Domains.Biology.CancerGenomics.LactateDamageControl.Model

open MeasureTheory Set Filter Topology C2Domain
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open MathlibExt.Analysis.PDE.TimePrimitive

variable {d : ℕ} {P : Model d} {χ χ' : (ℝ → E d → ℝ) × (ℝ → E d → ℝ)}
  {s s' : State d} {R : ℝ}

/-- The sum of the spatial gradient energies of the phase, lactate and damage differences. -/
@[expose] public noncomputable def dissipation (P : Model d) (s s' : State d) (t : ℝ) :=
  P.dom.gradientMass (s.Dφ - s'.Dφ) t + P.dom.gradientMass (s.Dσ - s'.Dσ) t +
    P.dom.gradientMass (s.Dz - s'.Dz) t

/-- Every weak solution pair has integrable dissipation on the model time interval. -/
public theorem dissipation_integrable (hs : P.IsWeakSolution χ s) (hs' : P.IsWeakSolution χ' s') :
    IntegrableOn (P.dissipation s s') (Ioc 0 P.T) := by
  have hy := gradientMass_integrable (G := s.Dφ - s'.Dφ)
    (fun i => ((hs.φ_grad i).sub (hs'.φ_grad i)).data.2.1) le_rfl
  have hw := gradientMass_integrable (G := s.Dσ - s'.Dσ)
    (fun i => ((hs.σ_grad i).sub (hs'.σ_grad i)).data.2.1) le_rfl
  have hz := gradientMass_integrable (G := s.Dz - s'.Dz)
    (fun i => ((hs.z_grad i).sub (hs'.z_grad i)).data.2.1) le_rfl
  exact (hy.add hw).add hz

private theorem integrated_scalar (hd : 0 < d) (hχ : P.ControlBound R χ)
    (hχ' : P.ControlBound R χ') (hs : P.IsWeakSolution χ s) (hs' : P.IsWeakSolution χ' s')
    {S : ℝ} (hS : S ≤ P.T) :
    (∫ t in Ioc 0 S, P.dom.mass (s.φ - s'.φ) t) +
    (∫ t in Ioc 0 S, P.dom.mass (s.σ - s'.σ) t) +
    (∫ t in Ioc 0 S, P.dom.mass (s.z - s'.z) t) ≤ ∫ t in Ioc 0 S, P.load χ χ' s s' t := by
  let i : Fin d := ⟨0, hd⟩
  have hy := mass_integrable ((hs.φ_grad i).sub (hs'.φ_grad i)).data.1 hS
  have hw := mass_integrable ((hs.σ_grad i).sub (hs'.σ_grad i)).data.1 hS
  have hz := mass_integrable ((hs.z_grad i).sub (hs'.z_grad i)).data.1 hS
  have hl := (load_integrable hd hχ hχ' hs hs').2.mono_set (Ioc_subset_Ioc_right hS)
  refine le_trans (le_of_eq ((integral_add' (hy.add hw) hz).trans
    (congrArg₂ (· + ·) (integral_add' hy hw) rfl)).symm) ?_
  refine integral_mono ((hy.add hw).add hz) hl fun t => ?_
  exact le_trans (le_add_of_nonneg_left (add_nonneg (P.dom.mass_nonneg _ _)
    (P.dom.mass_nonneg _ _))) (le_add_of_nonneg_right (P.dom.matrixMass_nonneg _ _))

private theorem dissipation_eq (hs : P.IsWeakSolution χ s) (hs' : P.IsWeakSolution χ' s')
    {S : ℝ} (hS : S ≤ P.T) :
    (∫ t in Ioc 0 S, P.dissipation s s' t) =
    (∫ t in Ioc 0 S, P.dom.gradientMass (s.Dφ - s'.Dφ) t) +
    (∫ t in Ioc 0 S, P.dom.gradientMass (s.Dσ - s'.Dσ) t) +
    (∫ t in Ioc 0 S, P.dom.gradientMass (s.Dz - s'.Dz) t) := by
  have hy := gradientMass_integrable (G := s.Dφ - s'.Dφ)
    (fun i => ((hs.φ_grad i).sub (hs'.φ_grad i)).data.2.1) hS
  have hw := gradientMass_integrable (G := s.Dσ - s'.Dσ)
    (fun i => ((hs.σ_grad i).sub (hs'.σ_grad i)).data.2.1) hS
  have hz := gradientMass_integrable (G := s.Dz - s'.Dz)
    (fun i => ((hs.z_grad i).sub (hs'.z_grad i)).data.2.1) hS
  exact (integral_add' (hy.add hw) hz).trans (congrArg₂ (· + ·) (integral_add' hy hw) rfl)

/-- Under (H1)–(H9), for each real `R` there is one positive constant for all pairs of
weak solutions whose controls both satisfy `ControlBound R`. At almost every time, this
constant times the integral of `load` up to that time bounds the scalar difference energy
plus accumulated dissipation. For each pair there is also a nonnegative integrable time
majorant of the sum of squared phase and damage differences, almost everywhere in time
and space. Its integral on every prefix of `[0,T]` obeys the same bound on that prefix. -/
public theorem scalar_bounds (hP : P.Hypotheses) (R : ℝ) : ∃ C > (0 : ℝ),
    ∀ {χ χ' : (ℝ → E d → ℝ) × (ℝ → E d → ℝ)} {s s' : State d},
    P.ControlBound R χ → P.ControlBound R χ' → P.IsWeakSolution χ s → P.IsWeakSolution χ' s' →
    (∀ᵐ S ∂volume.restrict (Ioc 0 P.T), P.scalarMass s s' S +
      (∫ t in Ioc 0 S, P.dissipation s s' t) ≤ C * ∫ t in Ioc 0 S, P.load χ χ' s s' t) ∧
    ∃ M : ℝ → ℝ, (∀ t, 0 ≤ M t) ∧ IntegrableOn M (Ioc 0 P.T) ∧
      (∀ᵐ t ∂volume.restrict (Ioc 0 P.T), ∀ᵐ x ∂volume.restrict P.dom.carrier,
        (s.φ t x - s'.φ t x) ^ 2 + (s.z t x - s'.z t x) ^ 2 ≤ M t) ∧
      ∀ S ∈ Icc 0 P.T, (∫ t in Ioc 0 S, M t) ≤ C * ∫ t in Ioc 0 S, P.load χ χ' s s' t := by
  have hd : 0 < d := by rcases hP.dim with h|h <;> omega
  have hd' : d ≤ 3 := by rcases hP.dim with h|h <;> omega
  obtain ⟨K, hK, hscalar⟩ := P.dom.scalar_estimate hd hd'
  obtain ⟨A, hA, hnut⟩ := nutrient_energy hP
  obtain ⟨L, hL, hsrc⟩ := source_energy hP R
  let C := max (L + A) (K * (L + 1))
  refine ⟨C, lt_of_lt_of_le (by linarith : 0 < L + A) (le_max_left _ _), ?_⟩
  intro χ χ' s s' hc hc' hs hs'
  have hsource := hsrc hc hc' hs hs'
  have hload := fun {S} (h : S ≤ P.T) => integrated_scalar hd hc hc' hs hs' h
  obtain ⟨hy, M, hM, hi, hm, hb⟩ := hscalar ((hs.phase_heat hP hc).sub (hs'.phase_heat hP hc'))
  obtain ⟨hz, N, hN, hj, hn, hb'⟩ := hscalar ((hs.damage_heat hP).sub (hs'.damage_heat hP))
  have hpos (S : ℝ) : 0 ≤ ∫ t in Ioc 0 S, P.load χ χ' s s' t :=
    integral_nonneg (P.load_nonneg χ χ' s s')
  have hnn (S : ℝ) (f : ℝ → E d → ℝ) : 0 ≤ ∫ t in Ioc 0 S, P.dom.mass f t :=
    integral_nonneg (P.dom.mass_nonneg f)
  refine ⟨?_, fun t => M t + N t, fun t => add_nonneg (hM t) (hN t), hi.add hj, ?_, ?_⟩
  · filter_upwards [hy, hz, hnut hc hc' hs hs', ae_restrict_mem measurableSet_Ioc]
      with S hy' hz' hw hS
    rw [dissipation_eq hs hs' hS.2, scalarMass]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left _ _) (hpos S))
    have hsw := mul_le_mul_of_nonneg_left (hload hS.2) (zero_le_one.trans hA)
    have hφ := mul_le_mul_of_nonneg_right hA (hnn S (s.φ - s'.φ))
    have hζ := mul_le_mul_of_nonneg_right hA (hnn S (s.z - s'.z))
    linarith only [hy', hz', hw, hsource S hS.2, hsw, hφ, hζ]
  · filter_upwards [hm, hn] with t ht ht'
    filter_upwards [ht, ht'] with x hx hx' using add_le_add hx hx'
  · intro S hS
    have hle : Ioc 0 S ⊆ Ioc 0 P.T := Ioc_subset_Ioc_right hS.2
    rw [integral_add (hi.mono_set hle) (hj.mono_set hle)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (hpos S))
    have hw := hnn S (s.σ - s'.σ)
    have hf := hnn S (P.feed χ s - P.feed χ' s')
    linarith only [hb S hS, hb' S hS, mul_le_mul_of_nonneg_left (hload hS.2) hK.le,
      mul_le_mul_of_nonneg_left (hsource S hS.2) hK.le, mul_nonneg hK.le hw, mul_nonneg hK.le hf]

end Domains.Biology.CancerGenomics.LactateDamageControl.Model
