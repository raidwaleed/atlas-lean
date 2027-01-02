/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.LactateControlDependence.Scalar
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The scalar diffusion balances of a weak solution -/

namespace Domains.Biology.CancerGenomics.LactateDamageControl.Model

open MeasureTheory Set Filter Topology
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open MathlibExt.Analysis.PDE.EllipticRegularityWanted (IsTestFunctionOn)
open MathlibExt.Analysis.PDE.TimePrimitive
open Domains.Biology.CancerGenomics.ElasticPhaseFieldTumourControl.ControlProblem (strain)

variable {d : ℕ} (P : Model d) (χ : (ℝ → E d → ℝ) × (ℝ → E d → ℝ)) (s : State d)

/-- The net tumour source in the phase equation evaluated along a controlled state. -/
@[expose] public noncomputable def phaseForce (t : ℝ) (x : E d) :=
  P.source (s.φ t x) (s.σ t x) (s.z t x) (χ.1 t x)

/-- The damage source excluding the derivative of the convex potential. -/
@[expose] public noncomputable def regularForce (t : ℝ) (x : E d) :=
  P.ι t x - P.Ψ (x, s.φ t x, strain s.Du t x) - P.perturb (s.z t x)

/-- The full damage source after moving both potential terms to the right. -/
@[expose] public noncomputable def damageForce (t : ℝ) (x : E d) :=
  P.regularForce s t x - P.beta (s.z t x)

variable {P χ s} {R : ℝ}
local notation "μ" => volume.restrict P.dom.carrier
local notation "ν" => volume.restrict (Ioc 0 P.T)
local notation "Q" => Measure.prod (volume.restrict (Ioc 0 P.T)) (volume.restrict P.dom.carrier)

private theorem phase_mem (hP : P.Hypotheses) (hs : P.IsWeakSolution χ s)
    (hχ : P.ControlBound R χ) : OnCylinder μ P.T (P.phaseForce χ s) := by
  let : IsFiniteMeasure μ := P.dom.finite_volume
  let i : Fin d := ⟨0, by rcases hP.dim with h|h <;> omega⟩
  have hφ := (hs.φ_grad i).data.1.aestronglyMeasurable
  have hv := (hs.σ_grad i).data.1.aestronglyMeasurable.prodMk
    (hs.z_grad i).data.1.aestronglyMeasurable
  obtain ⟨A, hA, ha⟩ := hP.p_bounds
  obtain ⟨B, hB, hb⟩ := hP.g_bounds
  have hp := hP.p_contDiff.continuous.comp_aestronglyMeasurable hv
  have hg := hP.g_contDiff.continuous.comp_aestronglyMeasurable hv
  have hχ' := (hχ.onCylinder i.isLt).1.aestronglyMeasurable
  have hm : AEMeasurable (Function.uncurry (P.phaseForce χ s)) Q :=
    (((hp.aemeasurable.sub hχ'.aemeasurable).mul hφ.aemeasurable).mul
      (aemeasurable_const.sub (hφ.aemeasurable.div aemeasurable_const))).sub
      (hφ.aemeasurable.mul hg.aemeasurable)
  have hφ' := hs.φ_bounds
  have hχb := hχ.2.2
  rw [P.dom.cylinder_measure] at hφ' hχb
  refine MemLp.of_bound hm.aestronglyMeasurable ((A + |R|) * P.N * 1 + P.N * B) ?_
  filter_upwards [hφ', hχb] with p hx hc
  let y := s.φ p.1 p.2
  have hh : |1 - y / P.N| ≤ 1 := by
    have h₁ : 0 ≤ y / P.N := div_nonneg hx.1 hP.N_pos.le
    have h₂ := (div_le_one hP.N_pos).mpr hx.2
    rw [abs_of_nonneg (sub_nonneg.mpr h₂)]
    exact sub_le_self _ h₁
  have hy : |y| ≤ P.N := (abs_of_nonneg hx.1).le.trans hx.2
  rw [Real.norm_eq_abs, Function.uncurry_apply_pair, phaseForce, source]
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_mul]
    refine mul_le_mul (mul_le_mul ?_ hy (abs_nonneg _) (by positivity)) hh (abs_nonneg _)
      (mul_nonneg (by positivity) hP.N_pos.le)
    exact (abs_sub _ _).trans (add_le_add ((abs_of_nonneg (ha _ _).1).le.trans (ha _ _).2)
      (hc.1.trans (le_abs_self _)))
  · rw [abs_mul]
    exact mul_le_mul hy ((abs_of_nonneg (hb _ _).1).le.trans (hb _ _).2)
      (abs_nonneg _) hP.N_pos.le

private theorem perturb_bound (hP : P.Hypotheses) :
    ∃ C : ℝ, ∀ z ∈ Ioo (0 : ℝ) 1, |P.perturb z| ≤ C := by
  obtain ⟨K, hK⟩ := hP.perturb_lipschitz
  refine ⟨K + |P.perturb 0|, fun z hz => ?_⟩
  have h := hK.norm_sub_le_of_le (a := z) (b := 0) (r := 1)
    (by rw [sub_zero, Real.norm_of_nonneg hz.1.le]; exact hz.2.le)
  rw [Real.norm_eq_abs, mul_one] at h
  exact (abs_sub_abs_le_abs_sub (P.perturb z) (P.perturb 0)).trans h |>
    fun hh => sub_le_iff_le_add.mp hh

/-- Under (H1)–(H9), the part of the damage source excluding `beta` is almost everywhere
strongly measurable. A common model constant bounds its absolute value almost everywhere
for every weak solution. -/
public theorem regular_bound (hP : P.Hypotheses) : ∃ C : ℝ,
    ∀ {χ : (ℝ → E d → ℝ) × (ℝ → E d → ℝ)} {s : State d}, P.IsWeakSolution χ s →
    AEStronglyMeasurable (Function.uncurry (P.regularForce s)) Q ∧
      ∀ᵐ p ∂Q, |P.regularForce s p.1 p.2| ≤ C := by
  classical
  obtain ⟨K, hK⟩ := hP.Ψ_bounded
  obtain ⟨B, hB⟩ := perturb_bound hP
  have hι := hP.ι_memLp_top
  rw [P.dom.cylinder_measure] at hι
  refine ⟨lpNorm (Function.uncurry P.ι) ⊤ Q + K + B, ?_⟩
  intro χ s hs
  let i : Fin d := ⟨0, by rcases hP.dim with h|h <;> omega⟩
  have hm := (hs.φ_grad i).data.1.aestronglyMeasurable.aemeasurable
  have hz := (hs.z_grad i).data.1.aestronglyMeasurable.aemeasurable
  have he : AEMeasurable (fun p : ℝ × E d => strain s.Du p.1 p.2) Q := by
    apply aemeasurable_pi_iff.mpr
    intro j
    apply aemeasurable_pi_iff.mpr
    intro l
    have h (a b) := (hs.u_grad a b).data.2.1.aestronglyMeasurable.aemeasurable
    exact ((h j l).add (h l j)).div aemeasurable_const
  have hx : ∀ᵐ p : ℝ × E d ∂Q, p.2 ∈ P.dom.carrier :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem P.dom.isOpen.measurableSet)
  have hΨ : AEMeasurable (fun p : ℝ × E d => P.Ψ (p.2, s.φ p.1 p.2, strain s.Du p.1 p.2)) Q := by
    have h := hP.Ψ_contDiffOn.continuousOn.measurable_piecewise
      (continuousOn_const (c := (0 : ℝ))) (P.dom.isOpen.measurableSet.prod MeasurableSet.univ)
    refine (h.comp_aemeasurable (measurable_snd.aemeasurable.prodMk (hm.prodMk he))).congr ?_
    filter_upwards [hx] with p hp
    simp [Function.uncurry, Set.piecewise, hp]
  obtain ⟨L, hL⟩ := hP.perturb_lipschitz
  refine ⟨((hι.aestronglyMeasurable.aemeasurable.sub hΨ).sub
    (hL.continuous.measurable.comp_aemeasurable hz)).aestronglyMeasurable, ?_⟩
  have hzb := hs.z_bounds
  rw [P.dom.cylinder_measure] at hzb
  filter_upwards [ae_le_lpNorm_exponent_top hι, hx, hzb] with p hi hp hz'
  exact (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add hi
    (hK _ ⟨hp, mem_univ _⟩))) (hB _ hz'))

private theorem balance {f v : ℝ → E d → ℝ} {G : Fin d → ℝ → E d → ℝ}
    (hv : OnCylinder μ P.T v) (hf : OnCylinder μ P.T f) (hg : ∀ i, OnCylinder μ P.T (G i))
    {b : ℝ → E d → ℝ} (hb : OnCylinder μ P.T b)
    (he : ∀ᵐ t ∂ν, ∀ φ, IsTestFunctionOn univ φ →
      (∫ x, (v t x * φ x + (∑ i, G i t x * partialDeriv i φ x) + b t x * φ x) ∂μ) =
      ∫ x, (f t x + b t x) * φ x ∂μ) :
    ∀ᵐ t ∂ν, ∀ φ, IsTestFunctionOn univ φ →
      (∫ x, (v t x - f t x) * φ x ∂μ) + (∑ i, ∫ x, G i t x * partialDeriv i φ x ∂μ) = 0 := by
  filter_upwards [he, slices hv, slices hf, slices hb, ae_all_iff.mpr fun i => slices (hg i)]
    with t ht ha hc hd hG φ hφ
  have hp : MemLp φ 2 μ := hφ.1.continuous.memLp_of_hasCompactSupport hφ.2.1
  have hdp (i) : MemLp (partialDeriv i φ) 2 μ :=
    ((hφ.1.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hφ.2.1.fderiv_apply ℝ _)
  have h₁ : Integrable (fun x => v t x * φ x) μ := ha.integrable_mul hp
  have h₂ : Integrable (fun x => f t x * φ x) μ := hc.integrable_mul hp
  have h₃ : Integrable (fun x => b t x * φ x) μ := hd.integrable_mul hp
  have h₄ (i) : Integrable (fun x => G i t x * partialDeriv i φ x) μ :=
    (hG i).integrable_mul (hdp i)
  have h₅ := integrable_finsetSum Finset.univ fun i _ => h₄ i
  have h₆ : Integrable (fun x => v t x * φ x + ∑ i, G i t x * partialDeriv i φ x) μ := h₁.add h₅
  have h := ht φ hφ
  simp only [add_mul] at h
  rw [integral_add h₆ h₃, integral_add h₁ h₅, integral_add h₂ h₃,
    integral_finsetSum _ (fun i _ => h₄ i)] at h
  simp only [sub_mul]
  rw [integral_sub h₁ h₂]
  linarith only [h]

/-- With the model hypotheses and a bounded control, the phase of every weak solution
satisfies the scalar diffusion balance with source `phaseForce` and initial value `φ₀`. -/
public theorem IsWeakSolution.phase_heat (hs : P.IsWeakSolution χ s) (hP : P.Hypotheses)
    (hχ : P.ControlBound R χ) : P.dom.HeatBalance P.T P.φ₀ s.φ s.φt s.Dφ (P.phaseForce χ s) := by
  have hv := hs.φ_time.1
  rw [P.dom.cylinder_measure] at hv
  have hf := phase_mem hP hs hχ
  refine ⟨hs.φ_time, hs.φ_grad, hf, balance (b := 0) hv hf
    (fun i => (hs.φ_grad i).data.2.1) MemLp.zero' ?_⟩
  have he := hs.φ_eq
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc] at he
  simpa only [Pi.zero_apply, zero_mul, add_zero, phaseForce] using he

/-- Under the model hypotheses, the damage of every weak solution satisfies the scalar
diffusion balance with source `damageForce` and initial value `z₀`. -/
public theorem IsWeakSolution.damage_heat (hs : P.IsWeakSolution χ s) (hP : P.Hypotheses) :
    P.dom.HeatBalance P.T P.z₀ s.z s.zt s.Dz (P.damageForce s) := by
  let : IsFiniteMeasure μ := P.dom.finite_volume
  obtain ⟨C, h⟩ := regular_bound hP
  obtain ⟨hm, hC⟩ := h hs
  have hr : OnCylinder μ P.T (P.regularForce s) := MemLp.of_bound hm C hC
  have hb := hs.beta_memLp
  have hv := hs.z_time.1
  rw [P.dom.cylinder_measure] at hb hv
  have hf : OnCylinder μ P.T (P.damageForce s) := hr.sub hb
  refine ⟨hs.z_time, hs.z_grad, hf, ?_⟩
  obtain ⟨K, hK⟩ := hP.perturb_lipschitz
  obtain ⟨B, hB⟩ := perturb_bound hP
  have hz := hs.z_bounds
  rw [P.dom.cylinder_measure] at hz
  have hp : MemLp (fun p : ℝ × E d => P.perturb (s.z p.1 p.2)) 2 Q := by
    let i : Fin d := ⟨0, by rcases hP.dim with h|h <;> omega⟩
    refine MemLp.of_bound (hK.continuous.comp_aestronglyMeasurable
      (hs.z_grad i).data.1.aestronglyMeasurable) B ?_
    filter_upwards [hz] with p hp using hB _ hp
  let b t x := P.beta (s.z t x) + P.perturb (s.z t x)
  have he := hs.z_eq
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc] at he
  refine balance (b := b) hv hf (fun i => (hs.z_grad i).data.2.1) (hb.add hp) ?_
  filter_upwards [he] with t ht φ hφ
  refine Eq.trans ?_ ((ht φ hφ).trans ?_)
  · apply integral_congr_ae
    filter_upwards with x
    simp only [b, add_mul, add_assoc]
  · apply integral_congr_ae
    filter_upwards with x
    simp only [b, damageForce, regularForce]
    ring

end Domains.Biology.CancerGenomics.LactateDamageControl.Model
