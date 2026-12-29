/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.CancerGenomics.LactateDamageControlExistsUniqueWeakSolution
import DomainsTest.Biology.CancerGenomics.LactateDamageControl
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.SpecialFunctions.Sigmoid

/-!
# Tests for existence and uniqueness of weak solutions of the lactate–damage system

* A concrete family on the unit disk. `growthModel` has the proliferation rate `p = 1`, the lactate
  uptake `k₁ = k₂ = 1` and the initial density `φ₀ = 1/2`; it satisfies (H1)–(H9). For constant
  controls `(c, κ)` with `c, κ ∈ [0, 1]`, every weak solution agrees almost everywhere on the
  cylinder with the logistic density `φ(t) = 1 / (1 + exp (-(1 - c) t))`, zero lactate and
  displacement, and damage `1/2`. For constant lactate controls in `[0, 1]`, weak solutions for
  two different doses `c ≠ c'` in `[0, 1]` cannot agree in density almost everywhere.
* `sourceModel` is `growthModel` with the lactate source `S = 1`. For the control
  `χ₂ = 1` on the times after `1/2` and `χ₂ = 0` before, a weak solution exists and the lactate of
  every weak solution is positive on a set of positive measure. No formula for the solution is used.
* Consequences for an arbitrary model in dimension three: the solution map on the controls with
  `χ₂ ≥ 0` is well defined almost everywhere, and the `L²(Q)` norms of the density, lactate and
  damage depend on the control only.
-/

open MeasureTheory Set
open scoped ContDiff
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open MathlibExt.Analysis.PDE.EllipticRegularityWanted (IsTestFunctionOn IsWeakPartialDerivOn)
open MathlibExt.Analysis.PDE.CylinderSobolev (cylinder)
open Domains.Biology.CancerGenomics.LactateDamageControl
open WantedExt.Biology.CancerGenomics.LactateDamageControlWanted (existsUnique_weakSolution)
open DomainsTest.Biology.CancerGenomics.LactateDamageControl

namespace DomainsTest.Biology.CancerGenomics.LactateDamageControlExistsUniqueWeakSolution

/-! ### Logistic growth on the unit disk -/

/-- The model `model₀` on the unit disk with `p = 1`, `k₁ = 1` and `φ₀ = 1/2`. -/
private noncomputable def growthModel : Model 2 :=
  { model₀ with
    p := fun _ _ => 1
    k₁ := fun _ _ => 1
    φ₀ := fun _ => 1 / 2 }

private theorem growthModel_hypotheses : growthModel.Hypotheses :=
  { model₀_hypotheses with
    p_lipschitz := ⟨0, LipschitzWith.const 1⟩
    p_contDiff := contDiff_const
    p_bounds := ⟨1, one_pos, fun _ _ => ⟨zero_le_one, le_rfl⟩⟩
    k₁_lipschitz := ⟨0, LipschitzWith.const 1⟩
    k₁_contDiff := contDiff_const
    k₁_bounds := ⟨1, fun _ _ => ⟨zero_le_one, le_rfl⟩⟩
    φ₀_mem := memNeumannH2_const disk.isBounded.measure_lt_top (1 / 2)
    φ₀_bounds := ae_of_all _ fun _ =>
      ⟨by norm_num [growthModel], by norm_num [growthModel, model₀]⟩ }

/-- The logistic density `1 / (1 + exp (-(1 - c) t))`. -/
private noncomputable def density (c t : ℝ) : ℝ := Real.sigmoid ((1 - c) * t)

private theorem hasDerivAt_density (c t : ℝ) :
    HasDerivAt (density c) ((1 - c) * (density c t * (1 - density c t))) t := by
  have h := (Real.hasDerivAt_sigmoid ((1 - c) * t)).comp t ((hasDerivAt_id t).const_mul (1 - c))
  exact h.congr_deriv (by simp only [density]; ring)

private theorem continuous_density (c : ℝ) : Continuous (density c) :=
  continuous_sigmoid.comp (continuous_const.mul continuous_id)

private theorem density_mem (c t : ℝ) : 0 ≤ density c t ∧ density c t ≤ 1 :=
  ⟨Real.sigmoid_nonneg _, Real.sigmoid_le_one _⟩

/-- The constant control `(c, κ)`. -/
private def constControl (c κ : ℝ) : (ℝ → E 2 → ℝ) × (ℝ → E 2 → ℝ) := (fun _ _ => c, fun _ _ => κ)

/-- The state with density `density c`, zero lactate and displacement, and damage `1/2`. -/
private noncomputable def growthState (c : ℝ) : State 2 :=
  { state₀ with
    φ := fun t _ => density c t
    φt := fun t _ => (1 - c) * (density c t * (1 - density c t)) }

/-- A bounded continuous function of time alone is in `L²` of the cylinder. -/
private theorem memLp_time {f : ℝ → ℝ} (hf : Continuous f) {C : ℝ} (hC : ∀ t, |f t| ≤ C) :
    MemLp (Function.uncurry fun t (_ : E 2) => f t) 2
      (volume.restrict (cylinder 1 disk.carrier)) := by
  have : IsFiniteMeasure (volume.restrict (cylinder 1 disk.carrier)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact volume_cylinder_lt_top disk 1⟩
  exact MemLp.of_bound (hf.comp continuous_fst).aestronglyMeasurable C (ae_of_all _ fun y => hC y.1)

private theorem density_timeDeriv_bound {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) (t : ℝ) :
    |(1 - c) * (density c t * (1 - density c t))| ≤ 1 := by
  obtain ⟨h0, h1⟩ := density_mem c t
  have h2 : 0 ≤ density c t * (1 - density c t) := mul_nonneg h0 (sub_nonneg.mpr h1)
  have h3 : density c t * (1 - density c t) ≤ 1 := by nlinarith
  rw [abs_of_nonneg (mul_nonneg (sub_nonneg.mpr hc.2) h2)]
  nlinarith [mul_le_mul (show 1 - c ≤ 1 by linarith [hc.1]) h3 h2 zero_le_one]

private theorem isWeakSolution_growthState {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) (κ : ℝ) :
    growthModel.IsWeakSolution (constControl c κ) (growthState c) :=
  have hφ : MemLp (Function.uncurry (growthState c).φ) 2
      (volume.restrict (cylinder 1 disk.carrier)) :=
    memLp_time (continuous_density c) (C := 1) fun t => by
      change |density c t| ≤ 1
      rw [abs_of_nonneg (density_mem c t).1]; exact (density_mem c t).2
  have hd : Continuous fun t => (1 - c) * (density c t * (1 - density c t)) :=
    continuous_const.mul ((continuous_density c).mul (continuous_const.sub (continuous_density c)))
  { isWeakSolution_state₀ with
    φ_time := ⟨memLp_time hd (density_timeDeriv_bound hc), fun t ht => ae_of_all _ fun x => by
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s _ => hasDerivAt_density c s) (hd.intervalIntegrable 0 t)
      rw [intervalIntegral.integral_of_le ht.1] at h
      have h0 : density c 0 = 1 / 2 := by simp [density]
      change density c t = 1 / 2 + ∫ s in Ioc 0 t, (1 - c) * (density c s * (1 - density c s))
      rw [h, h0]; ring⟩
    φ_grad := fun i => ⟨hφ, MemLp.zero', ae_of_all _ fun t => isWeakPartialDerivOn_const i _⟩
    φ_bounds := ae_of_all _ fun y => density_mem c y.1
    φ_eq := ae_of_all _ fun t η _ => by
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      change (1 - c) * (density c t * (1 - density c t)) * η x + ∑ _i : Fin 2, (0 : ℝ) * _ =
        ((1 - c) * density c t * (1 - density c t / 1) - density c t * 0) * η x
      rw [Finset.sum_eq_zero fun _ _ => zero_mul _]
      ring
    σ_eq := fun t _ η _ => by
      simp [growthState, growthModel, model₀, state₀, constControl, Model.uptake] }

/-- The constant controls with parameters in `[0, 1]` lie in one bounded set. -/
private theorem controlBound_constControl {c κ : ℝ} (hc : c ∈ Icc (0 : ℝ) 1)
    (hκ : κ ∈ Icc (0 : ℝ) 1) : growthModel.ControlBound 2 (constControl c κ) := by
  refine ⟨⟨fun _ _ _ => 0, fun i => isSliceDeriv_const _ _ i c, ?_⟩, aestronglyMeasurable_const,
    ae_of_all _ fun _ => ⟨?_, ?_⟩⟩
  · have hπ : volume.real (cylinder 1 disk.carrier) = Real.pi := by
      rw [measureReal_def, volume_cylinder_disk, ENNReal.toReal_ofReal Real.pi_pos.le]
    change ∫ _ in cylinder 1 disk.carrier, (c ^ 2 + ∑ _i : Fin 2, (0 : ℝ) ^ 2) ≤ 2 ^ 2
    rw [setIntegral_const, hπ, smul_eq_mul]
    have h1 : c ^ 2 ≤ 1 := pow_le_one₀ hc.1 hc.2
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero,
      add_zero]
    nlinarith [Real.pi_le_four, Real.pi_pos, sq_nonneg c]
  · change |c| ≤ 2
    rw [abs_of_nonneg hc.1]; linarith [hc.2]
  · change |κ| ≤ 2
    rw [abs_of_nonneg hκ.1]; linarith [hκ.2]

/-- Every weak solution of `growthModel` for the control `(c, κ)` agrees with `growthState c`. -/
private theorem eq_growthState {c κ : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) (hκ : κ ∈ Icc (0 : ℝ) 1)
    {s : State 2} (hs : growthModel.IsWeakSolution (constControl c κ) s) :
    ∀ᵐ y ∂volume.restrict (cylinder 1 disk.carrier),
      s.φ y.1 y.2 = density c y.1 ∧ s.σ y.1 y.2 = 0 ∧ s.u y.1 y.2 = 0 ∧ s.z y.1 y.2 = 1 / 2 :=
  (existsUnique_weakSolution growthModel growthModel_hypotheses (constControl c κ)
    ⟨2, controlBound_constControl hc hκ⟩ (ae_of_all _ fun _ => hκ.1)).2 s (growthState c) hs
      (isWeakSolution_growthState hc κ)

/-- For constant controls `(c, κ)` with `c, κ ∈ [0, 1]`, every weak solution of `growthModel`
agrees almost everywhere on the cylinder with the logistic density `1 / (1 + exp (-(1 - c) t))`,
zero lactate and displacement, and damage `1/2`. -/
example {c κ : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) (hκ : κ ∈ Icc (0 : ℝ) 1) (s : State 2)
    (hs : growthModel.IsWeakSolution (constControl c κ) s) :
    ∀ᵐ y ∂volume.restrict (cylinder 1 disk.carrier),
      s.φ y.1 y.2 = 1 / (1 + Real.exp (-((1 - c) * y.1))) ∧ s.σ y.1 y.2 = 0 ∧
        s.u y.1 y.2 = 0 ∧ s.z y.1 y.2 = 1 / 2 := by
  filter_upwards [eq_growthState hc hκ hs] with y hy
  rw [hy.1, density, Real.sigmoid_def, one_div]
  exact ⟨rfl, hy.2⟩

/-- Weak solutions of `growthModel` for two different doses `c ≠ c'` in `[0, 1]` do not have the
same density almost everywhere, for any constant lactate controls `κ, κ' ∈ [0, 1]`. -/
example {c c' κ κ' : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) (hc' : c' ∈ Icc (0 : ℝ) 1)
    (hκ : κ ∈ Icc (0 : ℝ) 1) (hκ' : κ' ∈ Icc (0 : ℝ) 1) (hne : c ≠ c') (s s' : State 2)
    (hs : growthModel.IsWeakSolution (constControl c κ) s)
    (hs' : growthModel.IsWeakSolution (constControl c' κ') s') :
    ¬ ∀ᵐ y ∂volume.restrict (cylinder 1 disk.carrier), s.φ y.1 y.2 = s'.φ y.1 y.2 := by
  intro h
  have hfalse : ∀ᵐ y ∂volume.restrict (cylinder 1 disk.carrier), False := by
    filter_upwards [h, eq_growthState hc hκ hs, eq_growthState hc' hκ' hs',
      ae_restrict_mem (disk.measurableSet_cylinder 1)] with y h1 h2 h3 hy
    rw [h2.1, h3.1] at h1
    have h4 : (1 - c) * y.1 = (1 - c') * y.1 := Real.sigmoid_injective h1
    have h5 := mul_right_cancel₀ (ne_of_gt hy.1.1) h4
    exact hne (by linarith)
  rw [Filter.eventually_false_iff_eq_bot, ae_eq_bot, Measure.restrict_eq_zero,
    volume_cylinder_disk, ENNReal.ofReal_eq_zero] at hfalse
  exact absurd Real.pi_pos (not_lt.mpr hfalse)

/-! ### A lactate source switched on at time `1/2` -/

/-- The model `growthModel` with the lactate source `S = 1`. -/
private noncomputable def sourceModel : Model 2 := { growthModel with S := fun _ _ => 1 }

private theorem sourceModel_hypotheses : sourceModel.Hypotheses :=
  { growthModel_hypotheses with
    S_lipschitz := ⟨0, LipschitzWith.const 1⟩
    S_contDiff := contDiff_const
    S_bounds := ⟨1, fun _ _ => ⟨zero_le_one, le_rfl⟩⟩ }

/-- The control with `χ₁ = 0`, and `χ₂ = 1` on the times after `1/2` and `0` before. -/
private noncomputable def lateControl : (ℝ → E 2 → ℝ) × (ℝ → E 2 → ℝ) :=
  (fun _ _ => 0, fun t _ => (Ioi (1 / 2 : ℝ)).indicator (fun _ => 1) t)

private theorem lateControl_nonneg (t : ℝ) (x : E 2) : 0 ≤ lateControl.2 t x :=
  indicator_nonneg (fun _ _ => zero_le_one) t

private theorem isControl_lateControl : sourceModel.IsControl lateControl := by
  refine ⟨1, ⟨fun _ _ _ => 0, fun i => isSliceDeriv_zero _ _ i, by simp [lateControl]⟩,
    Measurable.aestronglyMeasurable ?_, ae_of_all _ fun y => ⟨by simp [lateControl], ?_⟩⟩
  · exact (measurable_const.indicator measurableSet_Ioi).comp measurable_fst
  · rw [abs_of_nonneg (lateControl_nonneg _ _)]
    exact indicator_le_self' (fun _ _ => zero_le_one) y.1

/-- A smooth bump supported in the closed disk of radius `1/2`. -/
private noncomputable def bump : ContDiffBump (0 : E 2) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩

private theorem isTestFunctionOn_bump : IsTestFunctionOn disk.carrier bump := by
  refine ⟨bump.contDiff, bump.hasCompactSupport, ?_⟩
  rw [bump.tsupport_eq]
  exact Metric.closedBall_subset_ball (by norm_num [bump])

private theorem integral_bump_pos : 0 < ∫ x in disk.carrier, bump x := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
    by_contra h
    exact hx (isTestFunctionOn_bump.2.2 (subset_tsupport _ h))]
  exact bump.integral_pos

/-- The partial derivatives of a test function are test functions. -/
private theorem isTestFunctionOn_partialDeriv {Ω : Set (E 2)} {η : E 2 → ℝ}
    (hη : IsTestFunctionOn Ω η) (i : Fin 2) : IsTestFunctionOn Ω (partialDeriv i η) :=
  ⟨(hη.1.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const,
    hη.2.1.fderiv_apply (𝕜 := ℝ) _, (tsupport_fderiv_apply_subset ℝ _).trans hη.2.2⟩

/-- The gradient of a function that vanishes almost everywhere in the disk is orthogonal to the
gradients of the test functions of the disk. -/
private theorem setIntegral_gradient_eq_zero {σ : E 2 → ℝ} {Dσ : Fin 2 → E 2 → ℝ}
    (hσ : ∀ᵐ x ∂volume.restrict disk.carrier, σ x = 0)
    (hw : ∀ i, IsWeakPartialDerivOn disk.carrier i σ (Dσ i)) {η : E 2 → ℝ}
    (hη : IsTestFunctionOn disk.carrier η) (i : Fin 2) :
    ∫ x in disk.carrier, Dσ i x * partialDeriv i η x = 0 := by
  have h := hw i _ (isTestFunctionOn_partialDeriv hη i)
  rw [integral_eq_zero_of_ae (by filter_upwards [hσ] with x hx; simp [hx])] at h
  exact neg_eq_zero.mp h.symm

/-- Boundary integrals against a test function of the disk vanish. -/
private theorem integral_surface_eq_zero (g : E 2 → ℝ) {η : E 2 → ℝ}
    (hη : IsTestFunctionOn disk.carrier η) : ∫ x, g x * η x ∂disk.surface = 0 := by
  refine integral_eq_zero_of_ae (Measure.ae_smul_measure ?_ _)
  filter_upwards [ae_restrict_mem isClosed_frontier.measurableSet] with x hx
  have h0 : η x = 0 := by
    by_contra h
    have hmem : x ∈ disk.carrier ∩ frontier disk.carrier :=
      ⟨hη.2.2 (subset_tsupport _ h), hx⟩
    rw [disk.isOpen.inter_frontier_eq] at hmem
    exact hmem
  simp [h0]

/-- The lactate of a weak solution of `sourceModel` for `lateControl` does not vanish almost
everywhere. -/
private theorem lactate_ne_zero {s : State 2} (hs : sourceModel.IsWeakSolution lateControl s) :
    ¬ ∀ᵐ y ∂volume.restrict (cylinder 1 disk.carrier), s.σ y.1 y.2 = 0 := by
  intro h
  have hprod : volume.restrict (cylinder 1 disk.carrier) =
      (volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict disk.carrier) := by
    rw [cylinder, Measure.volume_eq_prod, Measure.prod_restrict]
  have hfin : IsFiniteMeasure (volume.restrict (cylinder 1 disk.carrier)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact volume_cylinder_lt_top disk 1⟩
  have hslice : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1),
      ∀ᵐ x ∂volume.restrict disk.carrier, s.σ t x = 0 := by
    rw [hprod] at h
    exact Measure.ae_ae_of_ae_prod h
  have hint : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1),
      ∀ i, Integrable (s.Dσ i t) (volume.restrict disk.carrier) := by
    refine ae_all_iff.mpr fun i => ?_
    have h1 : Integrable (Function.uncurry (s.Dσ i))
        (volume.restrict (cylinder 1 disk.carrier)) :=
      MemLp.integrable (by norm_num) (hs.σ_grad i).2.1
    rw [hprod] at h1
    exact h1.prod_right_ae
  have hweak : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1),
      ∀ i, IsWeakPartialDerivOn disk.carrier i (s.σ t) (s.Dσ i t) :=
    ae_all_iff.mpr fun i => (hs.σ_grad i).2.2
  set I : ℝ := ∫ x in disk.carrier, bump x with hI
  have hinner : ∀ᵐ τ ∂volume.restrict (Ioo (0 : ℝ) 1),
      (∫ x in disk.carrier, (∑ i, s.Dσ i τ x * partialDeriv i bump x +
          sourceModel.uptake (s.φ τ x) (s.σ τ x) (s.z τ x) * bump x -
          lateControl.2 τ x * sourceModel.S (s.φ τ x) (s.z τ x) * bump x)) +
        ∫ x, (s.σb τ x - sourceModel.σΓ τ x) * bump x ∂disk.surface =
      (Ioi (1 / 2 : ℝ)).indicator (fun _ => -I) τ := by
    filter_upwards [hslice, hint, hweak] with τ h1 h2 h3
    have hD : ∀ i, Integrable (fun x => s.Dσ i τ x * partialDeriv i bump x)
        (volume.restrict disk.carrier) := fun i => by
      obtain ⟨hc, hcpt, -⟩ := isTestFunctionOn_partialDeriv isTestFunctionOn_bump i
      obtain ⟨C, hC⟩ := hcpt.exists_bound_of_continuous hc.continuous
      exact (h2 i).mul_bdd hc.continuous.aestronglyMeasurable (ae_of_all _ hC)
    have hb : Integrable (fun x => lateControl.2 τ x * bump x)
        (volume.restrict disk.carrier) :=
      (bump.integrable.const_mul ((Ioi (1 / 2 : ℝ)).indicator (fun _ => 1) τ)).restrict
    rw [integral_surface_eq_zero _ isTestFunctionOn_bump, add_zero]
    have hcongr : ∫ x in disk.carrier, (∑ i, s.Dσ i τ x * partialDeriv i bump x +
          sourceModel.uptake (s.φ τ x) (s.σ τ x) (s.z τ x) * bump x -
          lateControl.2 τ x * sourceModel.S (s.φ τ x) (s.z τ x) * bump x) =
        ∫ x in disk.carrier, (∑ i, s.Dσ i τ x * partialDeriv i bump x -
          lateControl.2 τ x * bump x) := by
      refine integral_congr_ae ?_
      filter_upwards [h1] with x hx
      simp [Model.uptake, hx, sourceModel]
    rw [hcongr, integral_sub (integrable_finsetSum _ fun i _ => hD i) hb,
      integral_finsetSum _ fun i _ => hD i,
      Finset.sum_eq_zero fun i _ => setIntegral_gradient_eq_zero h1 h3 isTestFunctionOn_bump i,
      zero_sub]
    change -∫ x in disk.carrier, (Ioi (1 / 2 : ℝ)).indicator (fun _ => (1 : ℝ)) τ * bump x = _
    rw [integral_const_mul, ← hI]
    by_cases hτ : τ ∈ Ioi (1 / 2 : ℝ)
    · rw [indicator_of_mem hτ, indicator_of_mem hτ, one_mul]
    · rw [indicator_of_notMem hτ, indicator_of_notMem hτ, zero_mul, neg_zero]
  -- a time after `1/2` at which the lactate vanishes almost everywhere
  obtain ⟨t, ht, hσt⟩ : ∃ t ∈ Ioo (1 / 2 : ℝ) 1,
      ∀ᵐ x ∂volume.restrict disk.carrier, s.σ t x = 0 := by
    have hsub : Ioo (1 / 2 : ℝ) 1 ⊆ Ioo 0 1 := Ioo_subset_Ioo_left (by norm_num)
    have h1 : ∀ᵐ t ∂volume.restrict (Ioo (1 / 2 : ℝ) 1),
        ∀ᵐ x ∂volume.restrict disk.carrier, s.σ t x = 0 :=
      ae_mono (Measure.restrict_mono_set volume hsub) hslice
    have hne : (ae (volume.restrict (Ioo (1 / 2 : ℝ) 1))).NeBot := by
      rw [ae_neBot, Ne, Measure.restrict_eq_zero, Real.volume_Ioo]
      norm_num
    obtain ⟨t, h2, h3⟩ := (h1.and (ae_restrict_mem measurableSet_Ioo)).exists
    exact ⟨t, h3, h2⟩
  have heq := hs.σ_eq t ⟨by linarith [ht.1], ht.2.le⟩ bump
    ⟨isTestFunctionOn_bump.1, isTestFunctionOn_bump.2.1, subset_univ _⟩
  have h1 : ∫ x in disk.carrier, s.σ t x * bump x = 0 :=
    integral_eq_zero_of_ae (by filter_upwards [hσt] with x hx; simp [hx])
  have h2 : ∫ x in disk.carrier, sourceModel.σ₀ x * bump x = 0 :=
    integral_eq_zero_of_ae (ae_of_all _ fun x => zero_mul _)
  have hsub : Ioc 0 t ⊆ Ioo (0 : ℝ) 1 := fun τ hτ => ⟨hτ.1, hτ.2.trans_lt ht.2⟩
  have h3 := integral_congr_ae (ae_mono (Measure.restrict_mono_set volume hsub) hinner)
  change (∫ x in disk.carrier, s.σ t x * bump x) -
    (∫ x in disk.carrier, sourceModel.σ₀ x * bump x) + _ = 0 at heq
  rw [h1, h2, sub_zero, zero_add] at heq
  have h4 : ∫ τ in Ioc 0 t, (Ioi (1 / 2 : ℝ)).indicator (fun _ => -I) τ = 0 := h3.symm.trans heq
  have h5 : Ioc 0 t ∩ Ioi (1 / 2 : ℝ) = Ioc (1 / 2) t := by
    ext τ
    simp only [mem_inter_iff, mem_Ioc, mem_Ioi]
    constructor
    · exact fun hτ => ⟨hτ.2, hτ.1.2⟩
    · exact fun hτ => ⟨⟨by linarith [hτ.1], hτ.2⟩, hτ.1⟩
  rw [setIntegral_indicator measurableSet_Ioi, h5, setIntegral_const, Real.volume_real_Ioc_of_le
    ht.1.le, smul_eq_mul] at h4
  have hpos : 0 < I := integral_bump_pos
  nlinarith [mul_pos (sub_pos.mpr ht.1) hpos]

/-- With the lactate source switched on at time `1/2`, a weak solution exists, and the lactate of
every weak solution is positive on a set of positive measure. -/
example : (∃ s : State 2, sourceModel.IsWeakSolution lateControl s) ∧
    ∀ s : State 2, sourceModel.IsWeakSolution lateControl s →
      0 < volume.restrict (cylinder 1 disk.carrier) {y | 0 < s.σ y.1 y.2} := by
  refine ⟨(existsUnique_weakSolution sourceModel sourceModel_hypotheses lateControl
    isControl_lateControl (ae_of_all _ fun y => lateControl_nonneg y.1 y.2)).1, fun s hs => ?_⟩
  refine pos_iff_ne_zero.mpr fun h0 => lactate_ne_zero hs ?_
  obtain ⟨M, hM⟩ := hs.σ_bounds
  have h1 : ∀ᵐ y ∂volume.restrict (cylinder 1 disk.carrier), ¬ 0 < s.σ y.1 y.2 :=
    measure_eq_zero_iff_ae_notMem.mp h0
  have h2 : ∀ᵐ y ∂volume.restrict (cylinder 1 disk.carrier), 0 ≤ s.σ y.1 y.2 := by
    filter_upwards [hM] with y hy using hy.1
  filter_upwards [h1, h2] with y h3 h4 using le_antisymm (not_lt.mp h3) h4

/-! ### Consequences for an arbitrary model -/

/-- The solution map of a model in dimension three: one map assigns a weak solution to every
control with `χ₂ ≥ 0`, and every weak solution agrees with it almost everywhere. -/
example (P : Model 3) (hP : P.Hypotheses) :
    ∃ F : (ℝ → E 3 → ℝ) × (ℝ → E 3 → ℝ) → State 3, ∀ χ, P.IsControl χ →
      (∀ᵐ y ∂volume.restrict (cylinder P.T P.dom.carrier), 0 ≤ χ.2 y.1 y.2) →
        P.IsWeakSolution χ (F χ) ∧ ∀ s, P.IsWeakSolution χ s →
          ∀ᵐ y ∂volume.restrict (cylinder P.T P.dom.carrier),
            s.φ y.1 y.2 = (F χ).φ y.1 y.2 ∧ s.σ y.1 y.2 = (F χ).σ y.1 y.2 ∧
              s.u y.1 y.2 = (F χ).u y.1 y.2 ∧ s.z y.1 y.2 = (F χ).z y.1 y.2 := by
  have h : ∀ χ, ∃ s : State 3, P.IsControl χ →
      (∀ᵐ y ∂volume.restrict (cylinder P.T P.dom.carrier), 0 ≤ χ.2 y.1 y.2) →
        P.IsWeakSolution χ s := fun χ => by
    by_cases hχ : P.IsControl χ ∧
        ∀ᵐ y ∂volume.restrict (cylinder P.T P.dom.carrier), 0 ≤ χ.2 y.1 y.2
    · obtain ⟨s, hs⟩ := (existsUnique_weakSolution P hP χ hχ.1 hχ.2).1
      exact ⟨s, fun _ _ => hs⟩
    · exact ⟨⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩, fun h1 h2 => absurd ⟨h1, h2⟩ hχ⟩
  choose F hF using h
  exact ⟨F, fun χ h1 h2 => ⟨hF χ h1 h2, fun s hs =>
    (existsUnique_weakSolution P hP χ h1 h2).2 s (F χ) hs (hF χ h1 h2)⟩⟩

/-- In dimension three, the `L²(Q)` norms of the density, the lactate and the damage are the same
for any two weak solutions for one control. -/
example (P : Model 3) (hP : P.Hypotheses) (χ : (ℝ → E 3 → ℝ) × (ℝ → E 3 → ℝ))
    (hχ : P.IsControl χ)
    (hpos : ∀ᵐ y ∂volume.restrict (cylinder P.T P.dom.carrier), 0 ≤ χ.2 y.1 y.2)
    (s s' : State 3) (hs : P.IsWeakSolution χ s) (hs' : P.IsWeakSolution χ s') :
    P.dom.l2Q P.T s.φ = P.dom.l2Q P.T s'.φ ∧ P.dom.l2Q P.T s.σ = P.dom.l2Q P.T s'.σ ∧
      P.dom.l2Q P.T s.z = P.dom.l2Q P.T s'.z := by
  have h := (existsUnique_weakSolution P hP χ hχ hpos).2 s s' hs hs'
  exact ⟨eLpNorm_congr_ae (h.mono fun _ hy => hy.1),
    eLpNorm_congr_ae (h.mono fun _ hy => hy.2.1),
    eLpNorm_congr_ae (h.mono fun _ hy => hy.2.2.2)⟩

end DomainsTest.Biology.CancerGenomics.LactateDamageControlExistsUniqueWeakSolution
