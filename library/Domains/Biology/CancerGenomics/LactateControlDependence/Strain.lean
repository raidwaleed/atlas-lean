/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.LactateControlDependence.UniformStrain
public import Domains.Biology.CancerGenomics.LactateControlDependence.ScalarSystem
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Estimating the elastic coefficient difference against the background strain -/

namespace Domains.Biology.CancerGenomics.LactateDamageControl.Model

open MeasureTheory Set Filter Topology C2Domain
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open MathlibExt.Analysis.PDE.TimePrimitive
open Domains.Biology.CancerGenomics.ElasticPhaseFieldTumourControl (frobSq)

variable {d : ℕ} {P : Model d} {χ χ' : (ℝ → E d → ℝ) × (ℝ → E d → ℝ)}
  {s s' : State d}
local notation "μ" => volume.restrict P.dom.carrier
local notation "ν" => volume.restrict (Ioc 0 P.T)

/-- Sum of the squared spatial norms of the components of the velocity difference. -/
@[expose] public noncomputable def speedMass (P : Model d) (s s' : State d) (t : ℝ) :=
  ∑ i, P.dom.mass (fun r x => s.w r x i - s'.w r x i) t

/-- In positive dimension, the velocity and velocity-gradient differences of two weak
solutions have integrable squared spatial norms on the model time interval. -/
public theorem speed_integrable (hs : P.IsWeakSolution χ s) (hs' : P.IsWeakSolution χ' s')
    (hd : 0 < d) : IntegrableOn (P.speedMass s s') (Ioc 0 P.T) ∧
      IntegrableOn (P.dom.matrixMass (s.Dw - s'.Dw)) (Ioc 0 P.T) := by
  have hw (i j) := ((hs.w_grad i j).sub (hs'.w_grad i j)).data
  exact ⟨integrable_finsetSum _ (fun i _ => mass_integrable (hw i ⟨0, hd⟩).1 le_rfl),
    matrixMass_integrable (fun i j => (hw i j).2.1) le_rfl⟩

private theorem stress_difference (hP : P.Hypotheses) : ∃ C > (0 : ℝ),
    ∀ {χ χ' : (ℝ → E d → ℝ) × (ℝ → E d → ℝ)} {s s' : State d},
      P.IsWeakSolution χ s → P.IsWeakSolution χ' s' → ∀ᵐ t ∂ν, ∀ M ≥ (0 : ℝ),
      (∀ᵐ x ∂μ, (s.φ t x - s'.φ t x) ^ 2 + (s.z t x - s'.z t x) ^ 2 ≤ M) →
      (∫ x, frobSq (P.elasticStress s t x - P.elasticStress s' t x) ∂μ) ≤
        C * (P.dom.matrixMass (s.Du - s'.Du) t + M) := by
  obtain ⟨K, hk, -, hK⟩ := elastic_bounds hP
  obtain ⟨U, hu, hU⟩ := uniform_strain hP
  obtain ⟨F, -, hf⟩ := velocity_slices hP
  refine ⟨K * (1 + U), by positivity, ?_⟩
  intro χ χ' s s' hs hs'
  filter_upwards [hU hs', hf hs, hf hs',
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => slices (hs.u_grad i j).data.2.1,
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => slices (hs'.u_grad i j).data.2.1]
    with t ht he he' hg hg' M hm hM
  let X (x : E d) := fun i j => s.Du i j t x
  let Y (x : E d) := fun i j => s'.Du i j t x
  have hY : P.dom.MatrixL2 Y := hg'
  have hX : P.dom.MatrixL2 (X - Y) := fun i j => (hg i j).sub (hg' i j)
  have hH := (he.1.sub he'.1).stress
  have h₁ : Integrable (fun x => frobSq (X x - Y x)) μ := hX.contract_mem hX
  have h₂ : Integrable (fun x => frobSq (Y x)) μ := hY.contract_mem hY
  have h₃ : Integrable (fun x => frobSq (P.elasticStress s t x - P.elasticStress s' t x)) μ :=
    hH.contract_mem hH
  have hle : (∫ x, frobSq (P.elasticStress s t x - P.elasticStress s' t x) ∂μ) ≤
      K * (P.dom.matrixMass (s.Du - s'.Du) t + M * P.dom.matrixMass s'.Du t) := by
    rw [← matrixMass_eq (G := s.Du - s'.Du) (t := t) hX,
      ← matrixMass_eq (G := s'.Du) (t := t) hY]
    change _ ≤ K * ((∫ x, frobSq (X x - Y x) ∂μ) + M * ∫ x, frobSq (Y x) ∂μ)
    rw [← integral_const_mul M, ← integral_add h₁ (h₂.const_mul M), ← integral_const_mul]
    apply integral_mono_ae h₃ ((h₁.add (h₂.const_mul M)).const_mul K)
    filter_upwards [hM] with x hx
    refine (hK (s.φ t x) (s.z t x) (s'.φ t x) (s'.z t x) (X x) (Y x)).trans ?_
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right hx (contract_self_nonneg _))) hk.le
  refine hle.trans ?_
  rw [mul_assoc K]
  apply mul_le_mul_of_nonneg_left _ hk.le
  have hn := P.dom.matrixMass_nonneg (s.Du - s'.Du) t
  linarith only [hm, mul_nonneg hu hn, mul_le_mul_of_nonneg_left ht hm]

private theorem speed_bound (hP : P.Hypotheses) : ∃ K > (0 : ℝ),
    ∀ {χ χ' : (ℝ → E d → ℝ) × (ℝ → E d → ℝ)} {s s' : State d},
      P.IsWeakSolution χ s → P.IsWeakSolution χ' s' → ∀ᵐ t ∂ν, ∀ M ≥ (0 : ℝ),
      (∀ᵐ x ∂μ, (s.φ t x - s'.φ t x) ^ 2 + (s.z t x - s'.z t x) ^ 2 ≤ M) →
      P.speedMass s s' t + P.dom.matrixMass (s.Dw - s'.Dw) t ≤
        K * (P.load χ χ' s s' t + M) := by
  have hd : 0 < d := by rcases hP.dim with h|h <;> omega
  obtain ⟨K, hk, hK⟩ := P.dom.velocity_bound hd hP.A_posDef
  obtain ⟨C, hc, hC⟩ := stress_difference hP
  obtain ⟨F, -, hf⟩ := velocity_slices hP
  refine ⟨K * C, mul_pos hk hc, ?_⟩
  intro χ χ' s s' hs hs'
  filter_upwards [hC hs hs', hf hs, hf hs'] with t ht he he' M hm hM
  have h := he.1.sub he'.1
  have hw := hK h
  have hz : (∫ x, ∑ i, (P.f t - P.f t) x i ^ 2 ∂μ) = 0 := by simp
  rw [hz, zero_add] at hw
  change (∫ x, ∑ i, (s.w t - s'.w t) x i ^ 2 ∂μ) +
    (∫ x, frobSq (fun i j => (s.Dw - s'.Dw) i j t x) ∂μ) ≤ _ at hw
  rw [matrixMass_eq (G := s.Dw - s'.Dw) (t := t) h.grad] at hw
  have hsum : (∫ x, ∑ i, (s.w t - s'.w t) x i ^ 2 ∂μ) = P.speedMass s s' t :=
    integral_finsetSum _ fun i _ => (h.vel i).integrable_sq
  rw [hsum] at hw
  refine hw.trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hk.le
  refine (ht M hm hM).trans (mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) hc.le)
  have hn := P.dom.mass_nonneg
  exact le_add_of_nonneg_left (add_nonneg (add_nonneg (hn _ _) (hn _ _))
    (add_nonneg (add_nonneg (hn _ _) (hn _ _)) (hn _ _)))

/-- Under (H1)–(H9), for each control bound there is a common positive constant for
all pairs of weak solutions with those bounded controls. The integrated `load` times that
constant bounds the scalar difference energy and accumulated dissipation at almost every time,
and the accumulated velocity and velocity-gradient difference energies on every time prefix. -/
public theorem coupled_estimates (hP : P.Hypotheses) (R : ℝ) : ∃ C > (0 : ℝ),
    ∀ {χ χ' : (ℝ → E d → ℝ) × (ℝ → E d → ℝ)} {s s' : State d},
    P.ControlBound R χ → P.ControlBound R χ' → P.IsWeakSolution χ s → P.IsWeakSolution χ' s' →
    (∀ᵐ S ∂ν, P.scalarMass s s' S + (∫ t in Ioc 0 S, P.dissipation s s' t) ≤
      C * ∫ t in Ioc 0 S, P.load χ χ' s s' t) ∧
    ∀ S ∈ Icc 0 P.T, (∫ t in Ioc 0 S, P.speedMass s s' t) +
      (∫ t in Ioc 0 S, P.dom.matrixMass (s.Dw - s'.Dw) t) ≤
      C * ∫ t in Ioc 0 S, P.load χ χ' s s' t := by
  obtain ⟨A, ha, hA⟩ := scalar_bounds hP R
  obtain ⟨K, hk, hK⟩ := speed_bound hP
  have hd : 0 < d := by rcases hP.dim with h|h <;> omega
  refine ⟨max A (K * (1 + A)), ha.trans_le (le_max_left _ _), ?_⟩
  intro χ χ' s s' hχ hχ' hs hs'
  obtain ⟨he, M, hm, hi, hb, hu⟩ := hA hχ hχ' hs hs'
  have hn (t) : 0 ≤ ∫ r in Ioc 0 t, P.load χ χ' s s' r := integral_nonneg (P.load_nonneg _ _ _ _)
  refine ⟨he.mono fun t ht => ht.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hn t)), ?_⟩
  intro S hS
  obtain ⟨h₁, h₂⟩ := speed_integrable hs hs' hd
  have hl := (load_integrable hd hχ hχ' hs hs').2
  have hsub : Ioc 0 S ⊆ Ioc 0 P.T := Ioc_subset_Ioc_right hS.2
  have h : ∀ᵐ t ∂ν, P.speedMass s s' t + P.dom.matrixMass (s.Dw - s'.Dw) t ≤
      K * (P.load χ χ' s s' t + M t) := by
    filter_upwards [hK hs hs', hb] with t ht ht' using ht (M t) (hm t) ht'
  have hh := integral_mono_ae ((h₁.mono_set hsub).add (h₂.mono_set hsub))
    (((hl.mono_set hsub).add (hi.mono_set hsub)).const_mul K)
    (ae_mono (Measure.restrict_mono_set volume hsub) h)
  rw [integral_add' (h₁.mono_set hsub) (h₂.mono_set hsub), integral_const_mul,
    integral_add' (hl.mono_set hsub) (hi.mono_set hsub)] at hh
  refine hh.trans (le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (hn S)))
  linarith only [mul_le_mul_of_nonneg_left (hu S hS) hk.le]

end Domains.Biology.CancerGenomics.LactateDamageControl.Model
