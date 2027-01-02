/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.LactateControlDependence.Closure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Component norms of the lactate state error

Pass from the real squared energies to the extended seminorms, with the same factor
for each component. The distance on control pairs is the sum of the two norms.
-/

open MeasureTheory Set Filter Topology
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open MathlibExt.Analysis.PDE.TimePrimitive

namespace Domains.Biology.CancerGenomics.LactateDamageControl

open scoped ENNReal

variable {d : ℕ} {D : C2Domain d} {T : ℝ} {u : ℝ → E d → ℝ}

namespace C2Domain

local notation "μ" => volume.restrict D.carrier

private theorem l2_eq (hu : OnCylinder μ T u) :
    D.l2Q T u = ENNReal.ofReal √(∫ t in Ioc 0 T, D.mass u t) := by
  rw [l2Q, cylinder_measure, hu.eLpNorm_eq_integral_rpow_norm (by simp) (by simp)]
  norm_num [Real.norm_eq_abs, ← Real.sqrt_eq_rpow]
  exact congrArg Real.sqrt (integral_prod _ hu.integrable_sq)

private theorem space_time_le (hu : OnCylinder μ T u) {B M : ℝ}
    (he : ∀ᵐ t ∂volume.restrict (Ioc 0 T), D.mass u t ≤ B)
    (hT : 0 ≤ T) (hB : B ≤ M) (hM : T * B ≤ M) :
    D.linftyL2 T u ≤ ENNReal.ofReal √M ∧ D.l2Q T u ≤ ENNReal.ofReal √M := by
  constructor
  · rw [linftyL2, Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    refine essSup_le_of_ae_le _ ?_
    filter_upwards [he, slices hu] with t ht hm
    have h := Real.le_sqrt_of_sq_le ((mass_eq hm).ge.trans (ht.trans hB))
    exact (ENNReal.ofReal_toReal hm.eLpNorm_ne_top).symm.le.trans (ENNReal.ofReal_le_ofReal h)
  · have h := integral_mono_ae (mass_integrable hu le_rfl) (integrable_const B) he
    rw [setIntegral_const, Real.volume_real_Ioc, sub_zero, max_eq_left hT, smul_eq_mul] at h
    rw [l2_eq hu]
    exact ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt (h.trans hM))

private theorem integral_le (hu : OnCylinder μ T u) {M : ℝ} {f : ℝ → ℝ}
    (hf : IntegrableOn f (Ioc 0 T)) (hd : ∀ t, D.mass u t ≤ f t)
    (hb : (∫ t in Ioc 0 T, f t) ≤ M) : D.l2Q T u ≤ ENNReal.ofReal √M := by
  rw [l2_eq hu]
  exact ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt
    ((integral_mono (mass_integrable hu le_rfl) hf hd).trans hb))

end C2Domain

namespace Model

open C2Domain

variable {P : Model d} {χ χ' : (ℝ → E d → ℝ) × (ℝ → E d → ℝ)}
  {s s' : State d} {R B M : ℝ} {G : Fin d → ℝ → E d → ℝ}
local notation "μ" => volume.restrict P.dom.carrier
local notation "ν" => volume.restrict (Ioc 0 P.T)

private theorem input_bound (hd : 0 < d) (hχ : P.ControlBound R χ)
    (hχ' : P.ControlBound R χ') :
    ENNReal.ofReal √(∫ t in Ioc 0 P.T, P.inputMass χ χ' t) ≤ P.controlDist χ χ' := by
  have ha : OnCylinder μ P.T (χ.1 - χ'.1) := (hχ.onCylinder hd).1.sub (hχ'.onCylinder hd).1
  have hb : OnCylinder μ P.T (χ.2 - χ'.2) := (hχ.onCylinder hd).2.sub (hχ'.onCylinder hd).2
  let A := ∫ t, P.dom.mass (χ.1 - χ'.1) t ∂ν
  let B := ∫ t, P.dom.mass (χ.2 - χ'.2) t ∂ν
  have hA : 0 ≤ A := integral_nonneg (P.dom.mass_nonneg _)
  have hB : 0 ≤ B := integral_nonneg (P.dom.mass_nonneg _)
  unfold inputMass
  rw [integral_add (mass_integrable ha le_rfl) (mass_integrable hb le_rfl),
    controlDist, l2_eq ha, l2_eq hb, ← ENNReal.ofReal_add (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)]
  refine ENNReal.ofReal_le_ofReal (Real.sqrt_le_iff.mpr
    ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), ?_⟩)
  change A + B ≤ (√A + √B) ^ 2
  nlinarith only [Real.sq_sqrt hA, Real.sq_sqrt hB, mul_nonneg (Real.sqrt_nonneg A)
    (Real.sqrt_nonneg B)]

private theorem scalar_component (hT : 0 ≤ P.T) (hd : 0 < d) (hB : B ≤ M) (hM : P.T * B ≤ M)
    (hs : P.IsWeakSolution χ s) (hs' : P.IsWeakSolution χ' s')
    (he : ∀ᵐ t ∂ν, P.scalarMass s s' t + P.dom.matrixMass (s.Du - s'.Du) t ≤ B)
    (hD : (∫ t in Ioc 0 P.T, P.dissipation s s' t) ≤ B)
    (hg : ∀ i, P.dom.IsSliceDeriv P.T i u (G i))
    (hu : ∀ t, P.dom.mass u t ≤ P.scalarMass s s' t)
    (hj : ∀ t, P.dom.gradientMass G t ≤ P.dissipation s s' t) :
    P.dom.linftyL2 P.T u ≤ ENNReal.ofReal √M ∧ P.dom.l2Q P.T u ≤ ENNReal.ofReal √M ∧
      ∀ i, P.dom.l2Q P.T (G i) ≤ ENNReal.ofReal √M := by
  have hu' : ∀ᵐ t ∂ν, P.dom.mass u t ≤ B := he.mono fun t ht => (hu t).trans
    ((le_add_of_nonneg_right (P.dom.matrixMass_nonneg _ _)).trans ht)
  obtain ⟨ha, hb⟩ := space_time_le (hg ⟨0, hd⟩).data.1 hu' hT hB hM
  refine ⟨ha, hb, fun i => integral_le (hg i).data.2.1
    (dissipation_integrable hs hs') (fun t => ?_) (hD.trans hB)⟩
  exact (Finset.single_le_sum (f := fun j => P.dom.mass (G j) t)
    (fun _ _ => P.dom.mass_nonneg _ _) (Finset.mem_univ i)).trans (hj t)

private theorem motion_components (hT : 0 ≤ P.T) (hd : 0 < d) (hB : B ≤ M)
    (hM : P.T * B ≤ M) (hM' : P.T * (P.T * B) ≤ M)
    (hs : P.IsWeakSolution χ s) (hs' : P.IsWeakSolution χ' s')
    (he : ∀ᵐ t ∂ν, P.scalarMass s s' t + P.dom.matrixMass (s.Du - s'.Du) t ≤ B)
    (hv : (∫ t in Ioc 0 P.T, P.speedMass s s' t) +
      (∫ t in Ioc 0 P.T, P.dom.matrixMass (s.Dw - s'.Dw) t) ≤ B) :
    ∀ i, P.dom.l2Q P.T (fun t x => s.u t x i - s'.u t x i) ≤ ENNReal.ofReal √M ∧
      P.dom.l2Q P.T (fun t x => s.w t x i - s'.w t x i) ≤ ENNReal.ofReal √M ∧
      ∀ j, P.dom.l2Q P.T (s.Du i j - s'.Du i j) ≤ ENNReal.ofReal √M ∧
        P.dom.l2Q P.T (s.Dw i j - s'.Dw i j) ≤ ENNReal.ofReal √M := by
  obtain ⟨hw, hg⟩ := speed_integrable hs hs' hd
  have hn t : 0 ≤ P.speedMass s s' t := Finset.sum_nonneg fun _ _ => P.dom.mass_nonneg _ _
  have hv₁ := (le_add_of_nonneg_right (integral_nonneg (P.dom.matrixMass_nonneg _))).trans hv
  have hv₂ := (le_add_of_nonneg_left (integral_nonneg hn)).trans hv
  have hdu : ∀ᵐ t ∂ν, P.dom.matrixMass (s.Du - s'.Du) t ≤ B := by
    filter_upwards [he] with t ht
    have h := P.dom.mass_nonneg
    exact (le_add_of_nonneg_left (add_nonneg (add_nonneg (h _ _) (h _ _)) (h _ _))).trans ht
  have hentry (A : Fin d → Fin d → ℝ → E d → ℝ) (i j : Fin d) (t : ℝ) :
      P.dom.mass (A i j) t ≤ P.dom.matrixMass A t := by
    have h := Finset.single_le_sum (f := fun i => P.dom.gradientMass (A i) t)
      (fun _ _ => P.dom.gradientMass_nonneg _ _) (Finset.mem_univ i)
    exact (Finset.single_le_sum (f := fun j => P.dom.mass (A i j) t)
      (fun _ _ => P.dom.mass_nonneg _ _) (Finset.mem_univ j)).trans h
  intro i
  let U t x := s.u t x i - s'.u t x i
  let W t x := s.w t x i - s'.w t x i
  have hU (j) := ((hs.u_grad i j).sub (hs'.u_grad i j)).data
  have hW (j) := ((hs.w_grad i j).sub (hs'.w_grad i j)).data
  have hi : OnCylinder μ P.T W := (hW ⟨0, hd⟩).1
  have hle (t) : P.dom.mass W t ≤ P.speedMass s s' t :=
    Finset.single_le_sum (f := fun j => P.dom.mass (fun t x => s.w t x j - s'.w t x j) t)
      (fun _ _ => P.dom.mass_nonneg _ _) (Finset.mem_univ i)
  have hup : ∀ᵐ t ∂ν, P.dom.mass U t ≤ P.T * B := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have ht' := Ioc_subset_Icc_self ht
    have hp := ((hs.u_time i).sub (hs'.u_time i)).2 t ht'
    have eq : P.dom.mass U t = ∫ x, (∫ r in Ioc 0 t, W r x) ^ 2 ∂μ := by
      apply integral_congr_ae
      filter_upwards [hp] with x hx
      simpa [U, W, Pi.sub_apply] using congrArg (fun a : ℝ => a ^ 2) hx
    rw [eq]
    refine (primitive_bound hi ht').2.trans (mul_le_mul ht.2 ?_
      (integral_nonneg (P.dom.mass_nonneg W)) hT)
    have h₁ := integral_mono (mass_integrable hi le_rfl) hw hle
    exact (setIntegral_mono_set (mass_integrable hi le_rfl)
      (Eventually.of_forall (P.dom.mass_nonneg W)) (Eventually.of_forall fun r hr =>
        Ioc_subset_Ioc_right ht.2 hr)).trans (h₁.trans hv₁)
  refine ⟨(space_time_le (u := U) (hU ⟨0, hd⟩).1 hup hT hM hM').2,
    integral_le hi hw hle (hv₁.trans hB), fun j => ⟨?_, ?_⟩⟩
  · have h : ∀ᵐ t ∂ν, P.dom.mass (s.Du i j - s'.Du i j) t ≤ B :=
      hdu.mono fun t ht => (hentry (s.Du - s'.Du) i j t).trans ht
    exact (space_time_le (hU j).2.1 h hT hB hM).2
  · exact integral_le (hW j).2.1 hg (hentry (s.Dw - s'.Dw) i j) (hv₂.trans hB)

end Model
end Domains.Biology.CancerGenomics.LactateDamageControl

namespace WantedExt.Biology.CancerGenomics.LactateDamageControlWanted

open Domains.Biology.CancerGenomics.LactateDamageControl
open Domains.Biology.CancerGenomics.LactateDamageControl.Model
open MathlibExt.Analysis.PDE.CylinderSobolev (cylinder)

/-- **Lipschitz dependence of the lactate–damage state on the controls** (Cavalleri and
Miranville, Theorem 2.6 (iii)). Let the model `P` satisfy the hypotheses (H1)–(H9)
(`Model.Hypotheses`). For every `R` there is a constant `C` such that, for controls `χ, χ'` with
`Model.ControlBound R χ`, `Model.ControlBound R χ'`, and `χ₂ ≥ 0`, `χ₂' ≥ 0` almost everywhere in
`Q`, and weak solutions `s` for `χ` and `s'` for `χ'` (`Model.IsWeakSolution`), each of the norms
`‖φ - φ'‖_{L^∞(0,T;L²) ∩ L²(0,T;H¹)}`, `‖σ - σ'‖_{L^∞(0,T;L²) ∩ L²(0,T;H¹)}`,
`‖u - u'‖_{H¹(0,T;H¹)}` and `‖z - z'‖_{L^∞(0,T;L²) ∩ L²(0,T;H¹)}` is at most
`C ‖χ - χ'‖_{L²(Q)}`, each component norm separately (`Model.DifferenceBound`).

Source: G. Cavalleri, A. Miranville, *DCDS-B* 32 (2026), 219–245, arXiv:2503.17049v1,
Theorem 2.6 (iii). -/
public theorem weakSolution_lipschitz_dependence {d : ℕ} (P : Model d)
    (hP : P.Hypotheses) :
    ∀ R : ℝ, ∃ C : ℝ, ∀ (χ χ' : (ℝ → E d → ℝ) × (ℝ → E d → ℝ)) (s s' : State d),
      P.ControlBound R χ → P.ControlBound R χ' →
      (∀ᵐ y ∂(volume.restrict (cylinder P.T P.dom.carrier)), 0 ≤ χ.2 y.1 y.2) →
      (∀ᵐ y ∂(volume.restrict (cylinder P.T P.dom.carrier)), 0 ≤ χ'.2 y.1 y.2) →
      P.IsWeakSolution χ s → P.IsWeakSolution χ' s' → P.DifferenceBound C χ χ' s s' := by
  intro R
  obtain ⟨K, hk, hK⟩ := closed_estimates hP R
  let L := (1 + P.T + P.T ^ 2) * K
  have ht := hP.T_pos
  have hl : 0 ≤ L := by unfold L; positivity
  refine ⟨√L, ?_⟩
  intro χ χ' s s' hc hc' _ _ hs hs'
  have hd : 0 < d := by rcases hP.dim with h|h <;> omega
  obtain ⟨he, hg, hv⟩ := hK hc hc' hs hs'
  let X := ∫ t in Ioc 0 P.T, P.inputMass χ χ' t
  have hx : 0 ≤ X := integral_nonneg fun _ => add_nonneg (P.dom.mass_nonneg _ _)
    (P.dom.mass_nonneg _ _)
  let B := K * X
  let M := L * X
  have hb : 0 ≤ B := mul_nonneg hk.le hx
  have hM : M = (1 + P.T + P.T ^ 2) * B := mul_assoc _ _ _
  have hb₁ : B ≤ M := by rw [hM]; nlinarith [mul_nonneg ht.le hb, mul_nonneg (sq_nonneg P.T) hb]
  have hb₂ : P.T * B ≤ M := by rw [hM]; nlinarith [mul_nonneg (sq_nonneg P.T) hb]
  have hb₃ : P.T * (P.T * B) ≤ M := by rw [hM]; nlinarith [mul_nonneg ht.le hb]
  have hδ : ENNReal.ofReal √M ≤ ENNReal.ofReal √L * P.controlDist χ χ' := by
    unfold M
    rw [Real.sqrt_mul hl, ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
    exact mul_le_mul_right (input_bound hd hc hc') _
  let δ := ENNReal.ofReal √L * P.controlDist χ χ'
  have hscalar {v : ℝ → E d → ℝ} {H : Fin d → ℝ → E d → ℝ}
      (hgrad : ∀ i, P.dom.IsSliceDeriv P.T i v (H i))
      (hsq : ∀ t, P.dom.mass v t ≤ P.scalarMass s s' t)
      (hgrad' : ∀ t, P.dom.gradientMass H t ≤ P.dissipation s s' t) :
      P.dom.linftyL2 P.T v ≤ δ ∧ P.dom.l2Q P.T v ≤ δ ∧ ∀ i, P.dom.l2Q P.T (H i) ≤ δ := by
    obtain ⟨h₁, h₂, h₃⟩ := scalar_component ht.le hd hb₁ hb₂ hs hs' he hg hgrad hsq hgrad'
    exact ⟨h₁.trans hδ, h₂.trans hδ, fun i => (h₃ i).trans hδ⟩
  have hvel := motion_components ht.le hd hb₁ hb₂ hb₃ hs hs' he hv
  have hn := P.dom.mass_nonneg
  have hj := P.dom.gradientMass_nonneg
  refine ⟨hscalar (fun i => (hs.φ_grad i).sub (hs'.φ_grad i)) ?_ ?_,
    hscalar (fun i => (hs.σ_grad i).sub (hs'.σ_grad i)) ?_ ?_, ?_,
    hscalar (fun i => (hs.z_grad i).sub (hs'.z_grad i)) ?_ ?_⟩
  · exact fun t => (le_add_of_nonneg_right (hn _ t)).trans (le_add_of_nonneg_right (hn _ t))
  · exact fun t => (le_add_of_nonneg_right (hj _ t)).trans (le_add_of_nonneg_right (hj _ t))
  · exact fun t => (le_add_of_nonneg_left (hn _ t)).trans (le_add_of_nonneg_right (hn _ t))
  · exact fun t => (le_add_of_nonneg_left (hj _ t)).trans (le_add_of_nonneg_right (hj _ t))
  · intro i
    obtain ⟨hu, hw, hD⟩ := hvel i
    exact ⟨hu.trans hδ, hw.trans hδ, fun j => ⟨(hD j).1.trans hδ, (hD j).2.trans hδ⟩⟩
  · exact fun t => le_add_of_nonneg_left (add_nonneg (hn _ t) (hn _ t))
  · exact fun t => le_add_of_nonneg_left (add_nonneg (hj _ t) (hj _ t))

end WantedExt.Biology.CancerGenomics.LactateDamageControlWanted
