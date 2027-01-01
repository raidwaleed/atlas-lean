/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.LactateControlDependence.Velocity
public import Domains.Biology.CancerGenomics.LactateControlDependence.SourceEnergy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Spatial momentum estimates for the lactate model -/

namespace Domains.Biology.CancerGenomics.LactateDamageControl

open MeasureTheory Set Filter Topology
open scoped ENNReal
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open MathlibExt.Analysis.PDE.KornZero
open MathlibExt.Analysis.PDE.TimePrimitive
open Domains.Biology.CancerGenomics.ElasticPhaseFieldTumourControl
  (Tensor2 Tensor4 contract frobSq apply4)
open Domains.Biology.CancerGenomics.ElasticPhaseFieldTumourControl.ControlProblem (strain)

variable {d : ℕ}

namespace C2Domain

variable {D : C2Domain d} {T : ℝ}
local notation "μ" => volume.restrict D.carrier
local notation "ν" => volume.restrict (Ioc 0 T)

/-- For a square-integrable slice, its squared spatial norm is the square of the real
value of its extended `L²` seminorm, by `MeasureTheory.MemLp.eLpNorm_eq_integral_rpow_norm`
at exponent two. -/
public theorem mass_eq {u : ℝ → E d → ℝ} {t : ℝ} (h : MemLp (u t) 2 μ) :
    D.mass u t = (eLpNorm (u t) 2 μ).toReal ^ 2 := by
  rw [h.eLpNorm_eq_integral_rpow_norm (by simp) (by simp)]
  norm_num [Real.norm_eq_abs, ← Real.sqrt_eq_rpow]
  exact (Real.sq_sqrt (D.mass_nonneg u t)).symm

/-- For a matrix field with square-integrable entries at time `t`, integration of the
squared Frobenius norm agrees with the sum of the squared spatial component norms. -/
public theorem matrixMass_eq {G : Fin d → Fin d → ℝ → E d → ℝ} {t : ℝ}
    (hg : D.MatrixL2 (fun x i j => G i j t x)) :
    (∫ x, frobSq (fun i j => G i j t x) ∂μ) = D.matrixMass G t := by
  simp only [frobSq, contract, ← sq, matrixMass, gradientMass, mass]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ =>
    (hg i j).integrable_sq)]
  exact Finset.sum_congr rfl fun i _ => integral_finsetSum _ fun j _ => (hg i j).integrable_sq

private theorem spatial_bound {f : ℝ → E d → ℝ} (h : D.linftyL2 T f < ⊤) :
    ∀ᵐ t ∂ν, MemLp (f t) 2 μ ∧ D.mass f t ≤ (D.linftyL2 T f).toReal ^ 2 := by
  unfold linftyL2 at h ⊢
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc] at h
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  filter_upwards [ae_le_essSup (f := fun t => eLpNorm (f t) 2 μ) («μ» := ν)] with t ht
  have hm : MemLp (f t) 2 μ :=
    (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 (ht.trans_lt h)
  refine ⟨hm, ?_⟩
  rw [mass_eq hm]
  exact pow_le_pow_left₀ ENNReal.toReal_nonneg (ENNReal.toReal_mono h.ne ht) _

end C2Domain

namespace Model

open C2Domain

variable {P : Model d} {χ : (ℝ → E d → ℝ) × (ℝ → E d → ℝ)} {s : State d}
local notation "μ" => volume.restrict P.dom.carrier
local notation "ν" => volume.restrict (Ioc 0 P.T)

/-- The elastic contribution to the spatial stress of a state at a time and point. -/
@[expose] public noncomputable def elasticStress (P : Model d) (s : State d) (t : ℝ) (x : E d) :=
  apply4 (P.B (s.φ t x) (s.z t x)) (strain s.Du t x)

private theorem stress_mem (hP : P.Hypotheses) (hs : P.IsWeakSolution χ s) :
    ∀ᵐ t ∂ν, P.dom.MatrixL2 (P.elasticStress s t) := by
  let k : Fin d := ⟨0, by rcases hP.dim with h|h <;> omega⟩
  obtain ⟨C, hC⟩ := hP.B_bounded
  filter_upwards [slices (hs.φ_grad k).data.1, slices (hs.z_grad k).data.1,
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => slices (hs.u_grad i j).data.2.1]
    with t hy hz hu
  have hU : P.dom.MatrixL2 (fun x i j => s.Du i j t x) := hu
  have hB (i j a b) : MemLp (fun x => P.B (s.φ t x) (s.z t x) i j a b) ⊤ μ := by
    refine memLp_top_of_bound ((hP.B_contDiff i j a b).continuous.comp_aestronglyMeasurable
      (hy.aestronglyMeasurable.prodMk hz.aestronglyMeasurable)) C ?_
    exact Eventually.of_forall fun x => hC _ _ _ _ _ _
  intro i j
  exact memLp_finsetSum Finset.univ fun a _ => memLp_finsetSum Finset.univ fun b _ =>
    (hB i j a b).mul (r := 2) (hU.symPart_mem a b)

private theorem force_bound (hP : P.Hypotheses) : ∃ F ≥ (0 : ℝ),
    ∀ᵐ t ∂ν, (∀ i, MemLp (fun x => P.f t x i) 2 μ) ∧ (∫ x, ∑ i, P.f t x i ^ 2 ∂μ) ≤ F := by
  let F (i) := fun t x => P.f t x i
  refine ⟨∑ i, (P.dom.linftyL2 P.T (F i)).toReal ^ 2,
    Finset.sum_nonneg fun _ _ => sq_nonneg _, ?_⟩
  filter_upwards [ae_all_iff.mpr fun i => spatial_bound (hP.f_bounded i)] with t ht
  refine ⟨fun i => (ht i).1, ?_⟩
  rw [integral_finsetSum _ fun i _ => (ht i).1.integrable_sq]
  exact Finset.sum_le_sum fun i _ => (ht i).2

/-- At almost every time, the velocity of a weak solution has the prescribed gradient
and zero trace in the spatial momentum balance, with square-integrable stresses and loads.
The squared load norm has a nonnegative bound depending only on the model satisfying (H1)–(H9). -/
public theorem velocity_slices (hP : P.Hypotheses) : ∃ F ≥ (0 : ℝ),
    ∀ {χ : (ℝ → E d → ℝ) × (ℝ → E d → ℝ)} {s : State d}, P.IsWeakSolution χ s →
    ∀ᵐ t ∂ν, P.dom.VelocitySlice P.A (s.w t) (fun x i j => s.Dw i j t x)
      (P.elasticStress s t) (P.f t) ∧ (∫ x, ∑ i, P.f t x i ^ 2 ∂μ) ≤ F := by
  obtain ⟨F, hF, hf⟩ := force_bound hP
  refine ⟨F, hF, ?_⟩
  intro χ s hs
  have he := hs.u_eq
  have h₀ := hs.w_dirichlet
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc] at he h₀
  have hD (i j) := (hs.w_grad i j).data
  filter_upwards [hf, stress_mem hP hs, he, h₀,
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => slices (hD i j).2.1,
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => (hD i j).2.2]
    with t hft ht het hzt hg hw
  refine ⟨⟨fun i => (hzt i).1, hft.1, hg, ht, hw, ?_, het⟩, hft.2⟩
  intro i
  obtain ⟨_, G, hG, φ, hφ, hv, hd⟩ := hzt i
  refine ⟨φ, hφ, hv, fun j => ?_⟩
  have h := unique_partial (hG j).1 (hg i j) (hG j).2 (hw i j)
  refine (hd j).congr' (Eventually.of_forall fun k => eLpNorm_congr_ae ?_)
  filter_upwards [h] with x hx
  simp only [Pi.sub_apply, hx]

end Model
end Domains.Biology.CancerGenomics.LactateDamageControl
