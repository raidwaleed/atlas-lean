/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.LactateControlDependence.Strain
import MathlibExt.Analysis.PDE.GronwallEnergy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Closing the coupled energy estimate

The primitive of the velocity gradient controls the displacement gradient. Adding
its energy to the three scalar energies gives a single Gronwall inequality. Continuity
of the primitive of the dissipation supplies the endpoint bound.
-/

namespace Domains.Biology.CancerGenomics.LactateDamageControl.Model

open MeasureTheory Set Filter Topology C2Domain
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open MathlibExt.Analysis.PDE.TimePrimitive
open MathlibExt.Analysis.PDE.GronwallEnergy

variable {d : ℕ} {P : Model d} {χ χ' : (ℝ → E d → ℝ) × (ℝ → E d → ℝ)}
  {s s' : State d} {R : ℝ}
local notation "ν" => volume.restrict (Ioc 0 P.T)

private theorem feedback (hP : P.Hypotheses) (hχ : P.ControlBound R χ)
    (hχ' : P.ControlBound R χ') (hs : P.IsWeakSolution χ s) (hs' : P.IsWeakSolution χ' s')
    {C : ℝ} (hC : 0 < C)
    (h₁ : ∀ᵐ S ∂ν, P.scalarMass s s' S + (∫ t in Ioc 0 S, P.dissipation s s' t) ≤
      C * ∫ t in Ioc 0 S, P.load χ χ' s s' t)
    (h₂ : ∀ S ∈ Icc 0 P.T, (∫ t in Ioc 0 S, P.speedMass s s' t) +
      (∫ t in Ioc 0 S, P.dom.matrixMass (s.Dw - s'.Dw) t) ≤
      C * ∫ t in Ioc 0 S, P.load χ χ' s s' t) :
    ∀ S ∈ Icc 0 P.T, (∫ t in Ioc 0 S, P.load χ χ' s s' t) ≤
      Real.exp ((C + P.T * C) * P.T) * ∫ t in Ioc 0 P.T, P.inputMass χ χ' t := by
  have hd : 0 < d := by rcases hP.dim with h|h <;> omega
  obtain ⟨hi, hl⟩ := load_integrable hd hχ hχ' hs hs'
  have ht := hP.T_pos
  have hn (t : ℝ) : 0 ≤ P.inputMass χ χ' t :=
    add_nonneg (P.dom.mass_nonneg _ _) (P.dom.mass_nonneg _ _)
  intro S hS
  refine integral_bound (by positivity) hl hi (P.load_nonneg _ _ _ _) hn ?_ hS
  filter_upwards [h₁, displacement_difference hP hs hs', ae_restrict_mem measurableSet_Ioc]
    with t h he ht'
  have hvel : (∫ r in Ioc 0 t, P.dom.matrixMass (s.Dw - s'.Dw) r) ≤
      C * ∫ r in Ioc 0 t, P.load χ χ' s s' r := by
    refine le_trans (le_add_of_nonneg_left ?_) (h₂ _ (Ioc_subset_Icc_self ht'))
    exact integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => P.dom.mass_nonneg _ _
  have hnn : 0 ≤ ∫ r in Ioc 0 t, P.dissipation s s' r := by
    have hn := P.dom.gradientMass_nonneg
    exact integral_nonneg fun _ => add_nonneg (add_nonneg (hn _ _) (hn _ _)) (hn _ _)
  change P.inputMass χ χ' t + P.scalarMass s s' t + P.dom.matrixMass (s.Du - s'.Du) t ≤ _
  linarith only [h, he, hnn, mul_le_mul_of_nonneg_left hvel ht.le]

/-- For every model satisfying (H1)–(H9) and every real control bound, a single positive
constant times the integrated input energy bounds, for pairs of bounded controls and weak
solutions, the scalar and displacement-gradient error almost everywhere in time, the total
scalar dissipation, and the accumulated velocity and velocity-gradient difference energies. -/
public theorem closed_estimates (hP : P.Hypotheses) (R : ℝ) : ∃ K > (0 : ℝ),
    ∀ {χ χ' : (ℝ → E d → ℝ) × (ℝ → E d → ℝ)} {s s' : State d},
    P.ControlBound R χ → P.ControlBound R χ' → P.IsWeakSolution χ s → P.IsWeakSolution χ' s' →
    let B := K * ∫ t in Ioc 0 P.T, P.inputMass χ χ' t
    (∀ᵐ t ∂ν, P.scalarMass s s' t + P.dom.matrixMass (s.Du - s'.Du) t ≤ B) ∧
      (∫ t in Ioc 0 P.T, P.dissipation s s' t) ≤ B ∧
      (∫ t in Ioc 0 P.T, P.speedMass s s' t) +
        (∫ t in Ioc 0 P.T, P.dom.matrixMass (s.Dw - s'.Dw) t) ≤ B := by
  obtain ⟨C, hc, hC⟩ := coupled_estimates hP R
  let A := Real.exp ((C + P.T * C) * P.T)
  have hT := hP.T_pos
  have ha : 0 < A := Real.exp_pos _
  refine ⟨(1 + P.T) * (C * A), by positivity, ?_⟩
  intro χ χ' s s' hχ hχ' hs hs'
  obtain ⟨h₁, h₂⟩ := hC hχ hχ' hs hs'
  have hb := feedback hP hχ hχ' hs hs' hc h₁ h₂
  let X := ∫ t in Ioc 0 P.T, P.inputMass χ χ' t
  have hx : 0 ≤ X := integral_nonneg fun _ => add_nonneg (P.dom.mass_nonneg _ _)
    (P.dom.mass_nonneg _ _)
  have hle (S) (hS : S ∈ Icc 0 P.T) :
      C * (∫ t in Ioc 0 S, P.load χ χ' s s' t) ≤ C * A * X := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hb S hS) hc.le
  have hnn (S) : 0 ≤ ∫ t in Ioc 0 S, P.speedMass s s' t :=
    integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => P.dom.mass_nonneg _ _
  have hdn (S) : 0 ≤ ∫ t in Ioc 0 S, P.dissipation s s' t := by
    have h := P.dom.gradientMass_nonneg
    exact integral_nonneg fun _ => add_nonneg (add_nonneg (h _ _) (h _ _)) (h _ _)
  have han (t) : 0 ≤ P.scalarMass s s' t := by
    have h := P.dom.mass_nonneg
    exact add_nonneg (add_nonneg (h _ _) (h _ _)) (h _ _)
  have hfinal : C * A * X ≤ (1 + P.T) * (C * A) * X := by
    linarith only [show 0 ≤ P.T * (C * A * X) by positivity]
  refine ⟨?_, terminal_bound hT (dissipation_integrable hs hs') ?_,
    ((h₂ P.T ⟨hT.le, le_rfl⟩).trans (hle _ ⟨hT.le, le_rfl⟩)).trans hfinal⟩
  · filter_upwards [h₁, displacement_difference hP hs hs', ae_restrict_mem measurableSet_Ioc]
      with t ht hu hS
    have h := hle t (Ioc_subset_Icc_self hS)
    have hj := (h₂ t (Ioc_subset_Icc_self hS)).trans h
    have hvel := le_trans (le_add_of_nonneg_left (hnn t)) hj
    change _ ≤ (1 + P.T) * (C * A) * X
    linarith only [ht.trans h, hdn t, hu, mul_le_mul_of_nonneg_left hvel hT.le]
  · filter_upwards [h₁, ae_restrict_mem measurableSet_Ioc] with t ht hS
    exact ((le_add_of_nonneg_left (han t)).trans ht).trans
      ((hle _ (Ioc_subset_Icc_self hS)).trans hfinal)

end Domains.Biology.CancerGenomics.LactateDamageControl.Model
