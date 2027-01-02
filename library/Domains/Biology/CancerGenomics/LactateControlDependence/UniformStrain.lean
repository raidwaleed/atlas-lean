/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.LactateControlDependence.Displacement
import MathlibExt.Analysis.PDE.GronwallEnergy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform displacement gradient energy

The body force is bounded in the spatial norm. A primitive comparison applied to the
velocity-gradient energy then gives a displacement bound independent of both the control
and the chosen weak solution.
-/

namespace Domains.Biology.CancerGenomics.LactateDamageControl.Model

open MeasureTheory Set Filter Topology C2Domain
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open MathlibExt.Analysis.PDE.TimePrimitive
open MathlibExt.Analysis.PDE.GronwallEnergy
open Domains.Biology.CancerGenomics.ElasticPhaseFieldTumourControl (frobSq)

variable {d : ℕ} {P : Model d}
local notation "μ" => volume.restrict P.dom.carrier
local notation "ν" => volume.restrict (Ioc 0 P.T)

private theorem pointwise_velocity (hP : P.Hypotheses) : ∃ A ≥ (0 : ℝ), ∃ B ≥ (0 : ℝ),
    ∀ {χ : (ℝ → E d → ℝ) × (ℝ → E d → ℝ)} {s : State d}, P.IsWeakSolution χ s →
    ∀ᵐ t ∂ν, P.dom.matrixMass s.Dw t ≤ A + B * P.dom.matrixMass s.Du t := by
  have hd : 0 < d := by rcases hP.dim with h|h <;> omega
  obtain ⟨K, hK, hk⟩ := P.dom.velocity_bound hd hP.A_posDef
  obtain ⟨C, hC, hc, -⟩ := elastic_bounds hP
  obtain ⟨F, hF, hf⟩ := velocity_slices hP
  refine ⟨K * F, by positivity, K * C, by positivity, ?_⟩
  intro χ s hs
  filter_upwards [hf hs, ae_all_iff.mpr fun i => ae_all_iff.mpr fun j =>
    slices (hs.u_grad i j).data.2.1] with t ht hu
  let G (x : E d) := fun i j => s.Du i j t x
  have hg : P.dom.MatrixL2 G := hu
  have he : (∫ x, frobSq (P.elasticStress s t x) ∂μ) ≤ C * P.dom.matrixMass s.Du t := by
    rw [← matrixMass_eq (G := s.Du) (t := t) hg, ← integral_const_mul]
    exact integral_mono (ht.1.stress.contract_mem ht.1.stress)
      ((hg.contract_mem hg).const_mul C) (fun x => hc (s.φ t x) (s.z t x) (G x))
  have h := hk ht.1
  rw [matrixMass_eq (G := s.Dw) (t := t) ht.1.grad] at h
  have hn : 0 ≤ ∫ x, ∑ i, s.w t x i ^ 2 ∂μ :=
    integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  linarith only [hn, h, mul_le_mul_of_nonneg_left ht.2 hK.le,
    mul_le_mul_of_nonneg_left he hK.le]

/-- Under (H1)–(H9), the squared spatial norm of the full displacement gradient is
bounded at almost every time by a single nonnegative constant for all weak solutions,
independent of the control. -/
public theorem uniform_strain (hP : P.Hypotheses) : ∃ U ≥ (0 : ℝ),
    ∀ {χ : (ℝ → E d → ℝ) × (ℝ → E d → ℝ)} {s : State d}, P.IsWeakSolution χ s →
    ∀ᵐ t ∂ν, P.dom.matrixMass s.Du t ≤ U := by
  obtain ⟨A, ha, B, hb, h⟩ := pointwise_velocity hP
  obtain ⟨I, hi, hI⟩ := displacement_bound hP
  let K := B * (2 * P.T)
  let M := A + B * I
  have ht := hP.T_pos
  have hk : 0 ≤ K := by unfold K; positivity
  have hm : 0 ≤ M := by unfold M; positivity
  refine ⟨I + 2 * P.T * (Real.exp (K * P.T) * (P.T * M)), by positivity, ?_⟩
  intro χ s hs
  let J := P.dom.matrixMass s.Dw
  have hj : IntegrableOn J (Ioc 0 P.T) := matrixMass_integrable (U := s.Dw)
    (fun i j => (hs.w_grad i j).data.2.1) le_rfl
  have hle : ∀ᵐ t ∂ν, J t ≤ M + K * ∫ r in Ioc 0 t, J r := by
    filter_upwards [h hs, hI hs] with t ht₁ ht₂
    refine ht₁.trans ?_
    unfold J M K
    linarith only [mul_le_mul_of_nonneg_left ht₂ hb]
  filter_upwards [hI hs, ae_restrict_mem measurableSet_Ioc] with t ht₁ ht₂
  have hgr := integral_bound (g := fun _ => M) hk hj (integrable_const _)
    (P.dom.matrixMass_nonneg _) (fun _ => hm) hle (Ioc_subset_Icc_self ht₂)
  rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc, sub_zero, max_eq_left ht.le] at hgr
  exact ht₁.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hgr (by positivity)))

end Domains.Biology.CancerGenomics.LactateDamageControl.Model
