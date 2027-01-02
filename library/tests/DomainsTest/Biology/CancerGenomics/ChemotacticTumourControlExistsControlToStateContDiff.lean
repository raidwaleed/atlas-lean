/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.ChemotacticTumourControlExistsControlToStateContDiff
import DomainsTest.Biology.CancerGenomics.ChemotacticTumourControl
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Tests for the differentiability of the chemotactic tumour control-to-state map

A concrete model on the unit ball: constant proliferation `P ≡ 1`, `𝕙 ≡ 1`, unit constants, zero
initial data and the potential `F(r) = r⁴/4 + sin r - r - r²/2`, for which `F'(0) = 0`,
`F''(0) = -1` and `F⁽³⁾(0) = -1`. The model satisfies every assumption, and at the control
`(1, 1)`, which balances the proliferation, the zero functions are a state.

* `model_linearized`, `model_bilinearized`: in the direction `(-1, 1)` the linearized state is
  `(t - t², t², t)`, and the bilinearized state for this direction taken twice is
  `(-t⁵/5, t⁵/5, 0)`.
* `model_controlToState`: the theorem gives a twice continuously differentiable control-to-state
  map with these first and second derivatives.
* `model_controlToState_not_affine`: such a map is not affine.
-/

open MeasureTheory Set
open scoped ContDiff

@[expose] public section

namespace DomainsTest.Biology.CancerGenomics.ChemotacticTumourControlExistsControlToStateContDiff

open Domains.Biology.CancerGenomics.ChemotacticTumourControl
open DomainsTest.Biology.CancerGenomics.ChemotacticTumourControl
open MathlibExt.Analysis.PDE.NeumannCylinder
open WantedExt.Biology.CancerGenomics.ChemotacticTumourControlWanted

/-- A model on the unit ball with constant proliferation and `F(r) = r⁴/4 + sin r - r - r²/2`. -/
noncomputable def model : Model where
  Ω := Metric.ball 0 1
  T := 1
  α := 1
  β := 1
  χ := 1
  P := fun _ => 1
  h := fun _ => 1
  F₁ := fun r => ENNReal.ofReal (r ^ 4 / 4)
  F₂ := fun r => Real.sin r - r - r ^ 2 / 2
  rMinus := ⊥
  rPlus := ⊤
  μ₀ := 0
  φ₀ := 0
  σ₀ := 0

theorem model_deriv_F₂ : deriv model.F₂ = fun r => Real.cos r - 1 - r := by
  funext r
  have h := ((Real.hasDerivAt_sin r).sub (hasDerivAt_id r)).sub ((hasDerivAt_pow 2 r).div_const 2)
  refine h.deriv.trans ?_
  push_cast; ring

theorem model_deriv_F : deriv model.F = fun r => r ^ 3 + (Real.cos r - 1 - r) := by
  have e : model.F = fun r => r ^ 4 / 4 + (Real.sin r - r - r ^ 2 / 2) := by
    funext r
    simp only [Model.F, model]
    rw [ENNReal.toReal_ofReal (by positivity)]
  funext r
  have h := ((hasDerivAt_pow 4 r).div_const 4).add
    (((Real.hasDerivAt_sin r).sub (hasDerivAt_id r)).sub ((hasDerivAt_pow 2 r).div_const 2))
  rw [e]
  refine h.deriv.trans ?_
  push_cast; ring

theorem model_deriv2_F : iteratedDeriv 2 model.F = fun r => 3 * r ^ 2 + (-Real.sin r - 1) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, model_deriv_F]
  funext r
  have h := (hasDerivAt_pow 3 r).add
    (((Real.hasDerivAt_cos r).sub_const 1).sub (hasDerivAt_id r))
  refine h.deriv.trans ?_
  push_cast; ring

theorem model_deriv3_F : iteratedDeriv 3 model.F = fun r => 6 * r - Real.cos r := by
  rw [iteratedDeriv_succ, model_deriv2_F]
  funext r
  have h := ((hasDerivAt_pow 2 r).const_mul 3).add ((Real.hasDerivAt_sin r).neg.sub_const 1)
  refine h.deriv.trans ?_
  push_cast; ring

theorem model_assumptions : model.Assumptions where
  domain := isSmoothBoundedDomain_ball
  T_pos := one_pos
  α_pos := one_pos
  β_pos := one_pos
  χ_pos := one_pos
  F₁_convex := witness_assumptions.F₁_convex
  F₁_lsc := witness_assumptions.F₁_lsc
  F₁_zero := witness_assumptions.F₁_zero
  F₂_contDiff := by
    change ContDiff ℝ 5 fun r => Real.sin r - r - r ^ 2 / 2
    fun_prop
  F₂_deriv_lipschitz := by
    refine ⟨2, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    have h := Real.abs_cos_sub_cos_le x y
    rw [model_deriv_F₂, Real.dist_eq, Real.dist_eq, NNReal.coe_ofNat]
    calc |Real.cos x - 1 - x - (Real.cos y - 1 - y)|
        = |(Real.cos x - Real.cos y) - (x - y)| := by congr 1; ring
      _ ≤ |Real.cos x - Real.cos y| + |x - y| := abs_sub _ _
      _ ≤ 2 * |x - y| := by linarith
  rMinus_neg := witness_assumptions.rMinus_neg
  rPlus_pos := witness_assumptions.rPlus_pos
  F₁_ne_top := witness_assumptions.F₁_ne_top
  F₁_contDiffOn := witness_assumptions.F₁_contDiffOn
  deriv_F_upper := by
    intro C
    refine ⟨|C| + 3, by simp only [show model.interval = univ from witness_interval, mem_univ], fun r _ hr => ?_⟩
    rw [model_deriv_F]
    have h2 : 3 ≤ r := by linarith [abs_nonneg C]
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ r) (by nlinarith : (0 : ℝ) ≤ r ^ 2 - 3),
      le_abs_self C, Real.neg_one_le_cos r]
  deriv_F_lower := by
    intro C
    refine ⟨-(|C| + 3), by simp only [show model.interval = univ from witness_interval, mem_univ], fun r _ hr => ?_⟩
    rw [model_deriv_F]
    have h2 : r ≤ -3 := by linarith [abs_nonneg C]
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ -r) (by nlinarith : (0 : ℝ) ≤ r ^ 2 - 3),
      neg_abs_le C, Real.cos_le_one r]
  P_nonneg := fun _ => zero_le_one
  P_contDiff := contDiff_const
  P_bounded := witness_assumptions.h_bounded
  P_lipschitz := ⟨0, LipschitzWith.const 1⟩
  h_nonneg := fun _ => zero_le_one
  h_contDiff := contDiff_const
  h_bounded := witness_assumptions.h_bounded
  h_lipschitz := ⟨0, LipschitzWith.const 1⟩
  h_pos := fun _ _ => one_pos
  μ₀_memH1 := witness_assumptions.μ₀_memH1
  μ₀_bdd := MemLp.zero
  σ₀_memH1 := witness_assumptions.σ₀_memH1
  σ₀_bdd := MemLp.zero
  φ₀_memW0 := memNeumannH2_zero _
  φ₀_continuousOn := continuousOn_const
  φ₀_mem := fun _ _ => by simp only [show model.interval = univ from witness_interval, mem_univ]

/-- The controls of the model. -/
abbrev Controls : Type :=
  Lp ℝ ⊤ (volume.restrict model.Q) × Lp ℝ ⊤ (volume.restrict model.Q)

/-- The constant control `(a, b)`. -/
noncomputable def constControl (a b : ℝ) : Controls :=
  ((memLp_top_const a).toLp, (memLp_top_const b).toLp)

theorem constControl_ae (a b : ℝ) : ∀ᵐ z ∂(volume.restrict model.Q),
    (constControl a b).1 z = a ∧ (constControl a b).2 z = b := by
  filter_upwards [(memLp_top_const (μ := volume.restrict model.Q) a).coeFn_toLp,
    (memLp_top_const (μ := volume.restrict model.Q) b).coeFn_toLp] with z h1 h2 using ⟨h1, h2⟩

/-- Continuous functions of time are square integrable on the cylinder. -/
theorem memLp_time {f : ℝ → ℝ} (hf : Continuous f) :
    MemLp (fun z : SpaceTime => f z.2) 2 (volume.restrict model.Q) := by
  have : IsFiniteMeasure (volume.restrict model.Q) := witness_isFiniteMeasure
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hf.continuousOn
  refine MemLp.of_bound (hf.comp continuous_snd).aestronglyMeasurable C ?_
  filter_upwards [ae_restrict_mem (Metric.isOpen_ball.prod isOpen_Ioo).measurableSet] with z hz
  exact hC _ (Ioo_subset_Icc_self hz.2)

/-- The classical time derivative of a smooth function of time vanishing at time zero. -/
theorem hasWeakTimeDeriv_time {f g : ℝ → ℝ} (hf : ∀ t, HasDerivAt f (g t) t) (hg : Continuous g)
    (h0 : f 0 = 0) :
    HasWeakTimeDerivInitial model.Ω model.T (fun z => f z.2) (fun z => g z.2) 0 := by
  have hfc : Continuous f := continuous_iff_continuousAt.2 fun t => (hf t).continuousAt
  refine ⟨memLp_time hfc, memLp_time hg, MemLp.zero, fun ψ hψ => ?_⟩
  have hψd : Differentiable ℝ ψ := hψ.1.differentiable (by simp)
  have hψ' : Continuous fun z => fderiv ℝ ψ z (0, 1) :=
    (hψ.1.continuous_fderiv (by simp)).clm_apply continuous_const
  have hint : ∀ {u v : SpaceTime → ℝ}, Continuous u → Continuous v → HasCompactSupport v →
      Integrable (fun z => u z * v z) := fun hu hv hs =>
    (hu.mul hv).integrable_of_hasCompactSupport hs.mul_left
  have i1 := hint (hfc.comp continuous_snd) hψ' (hψ.2.1.fderiv_apply (𝕜 := ℝ) (0, 1))
  have i2 := hint (hg.comp continuous_snd) hψ.1.continuous hψ.2.1
  refine (integral_add i1.integrableOn i2.integrableOn).symm.trans ?_
  refine (setIntegral_prod (μ := (volume : Measure Space)) (ν := (volume : Measure ℝ)) _
    (i1.add i2).integrableOn).trans ?_
  have hz : ∀ x : Space, ∫ t in Ioo 0 model.T,
      ((f t * fderiv ℝ ψ (x, t) (0, 1)) + g t * ψ (x, t)) = 0 := fun x => by
    have hd : ∀ t, HasDerivAt (fun t => f t * ψ (x, t))
        (g t * ψ (x, t) + f t * fderiv ℝ ψ (x, t) (0, 1)) t := fun t =>
      (hf t).mul ((hψd (x, t)).hasFDerivAt.comp_hasDerivAt t
        ((hasDerivAt_const t x).prodMk (hasDerivAt_id t)))
    have hc : Continuous fun t => g t * ψ (x, t) + f t * fderiv ℝ ψ (x, t) (0, 1) :=
      (hg.mul (hψ.1.continuous.comp (by fun_prop))).add (hfc.mul (hψ'.comp (by fun_prop)))
    have hT : ψ (x, model.T) = 0 := image_eq_zero_of_notMem_tsupport fun h =>
      lt_irrefl _ (hψ.2.2 h).2
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := model.T)
      (fun t _ => hd t) (hc.intervalIntegrable _ _)
    rw [hT, h0, intervalIntegral.integral_of_le model_assumptions.T_pos.le,
      integral_Ioc_eq_integral_Ioo] at h
    simpa [add_comm] using h
  simp [hz]

/-- The Neumann Laplacian of a smooth function of time vanishes. -/
theorem hasNeumannLaplacian_time {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    HasNeumannLaplacian model.Ω model.T (fun z => f z.2) 0 0 := by
  refine ⟨⟨memLp_time hf.continuous, fun _ => MemLp.zero, fun ψ hψ i => ?_⟩, MemLp.zero,
    fun v _ => by simp⟩
  have hfs : ContDiff ℝ ∞ fun z : SpaceTime => f z.2 := hf.comp contDiff_snd
  have hd : ∀ z : SpaceTime,
      fderiv ℝ (fun z : SpaceTime => f z.2) z (EuclideanSpace.single i 1, 0) = 0 := fun z => by
    have h := ((hf.differentiable (by simp)) z.2).hasFDerivAt.comp z
      (hasFDerivAt_snd (𝕜 := ℝ) (E := Space) (F := ℝ))
    have e : fderiv ℝ (fun z : SpaceTime => f z.2) z = _ := h.fderiv
    rw [e]; simp
  have hψ' : Continuous fun z => fderiv ℝ ψ z (EuclideanSpace.single i 1, 0) :=
    (hψ.1.continuous_fderiv (by simp)).clm_apply continuous_const
  have hsupp : ∀ z, z ∉ cylinder model.Ω model.T →
      f z.2 * fderiv ℝ ψ z (EuclideanSpace.single i 1, 0) = 0 := fun z hz => by
    have : z ∉ tsupport (fderiv ℝ ψ) := fun h => hz (hψ.2.2 (tsupport_fderiv_subset ℝ h))
    rw [image_eq_zero_of_notMem_tsupport this]; simp
  have : (volume : Measure SpaceTime).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]; infer_instance
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hsupp,
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable]
  · simp [hd]
  · simp [hd]
  · exact (hf.continuous.comp continuous_snd |>.mul hψ').integrable_of_hasCompactSupport
      (hψ.2.1.fderiv_apply (𝕜 := ℝ) _).mul_left
  · exact (hf.continuous.comp continuous_snd |>.mul hψ.1.continuous).integrable_of_hasCompactSupport
      hψ.2.1.mul_left
  · exact fun z _ => hfs.differentiable (by simp) z
  · exact fun z _ => hψ.1.differentiable (by simp) z

/-- The zero state belongs to the control `(1, 1)`, which balances the proliferation. -/
theorem model_state :
    model.IsStateSolution (⇑(constControl 1 1).1, ⇑(constControl 1 1).2) 0 0 0 := by
  refine ⟨⟨0, 0, 0, 0, 0, 0, 0, 0, 0, hasWeakTimeDerivInitial_zero _ _,
    hasWeakTimeDerivInitial_zero _ _, hasWeakTimeDerivInitial_zero _ _,
    hasNeumannLaplacian_zero _ _, hasNeumannLaplacian_zero _ _, hasNeumannLaplacian_zero _ _, ?_⟩,
    MemLp.zero, MemLp.zero, continuousOn_const, fun _ _ => by simp only [show model.interval = univ from witness_interval, mem_univ]⟩
  filter_upwards [constControl_ae 1 1] with z hz
  simp only [hz, model_deriv_F]
  simp [model, Model.coupling]

/-- The linearized state in the direction `(-1, 1)` is `(t - t², t², t)`. -/
theorem model_linearized :
    model.IsLinearizedSolution (⇑(constControl 1 1).1, ⇑(constControl 1 1).2) 0 0 0
      (⇑(constControl (-1) 1).1, ⇑(constControl (-1) 1).2) (fun z => z.2 - z.2 ^ 2)
      (fun z => z.2 ^ 2) (fun z => z.2) := by
  refine ⟨fun z => 1 - 2 * z.2, fun z => 2 * z.2, fun _ => 1, 0, 0, 0, 0, 0, 0,
    hasWeakTimeDeriv_time (f := fun t => t - t ^ 2) (g := fun t => 1 - 2 * t)
      (fun t => by simpa using (hasDerivAt_id' t).fun_sub (hasDerivAt_pow 2 t)) (by fun_prop)
      (by simp),
    hasWeakTimeDeriv_time (f := fun t => t ^ 2) (g := fun t => 2 * t)
      (fun t => by simpa using hasDerivAt_pow 2 t) (by fun_prop) (by simp),
    hasWeakTimeDeriv_time (f := fun t => t) (g := fun _ => 1) hasDerivAt_id (by fun_prop) rfl,
    hasNeumannLaplacian_time (f := fun t => t - t ^ 2) (by fun_prop),
    hasNeumannLaplacian_time (f := fun t => t ^ 2) (by fun_prop),
    hasNeumannLaplacian_time (f := fun t => t) (by fun_prop), ?_⟩
  filter_upwards [constControl_ae 1 1, constControl_ae (-1) 1] with z h1 h2
  simp only [h1, h2, model_deriv2_F]
  simp only [model, Pi.zero_apply]
  refine ⟨?_, ?_, ?_⟩
  · simp
  · simp; ring
  · simp

/-- The bilinearized state in the direction `(-1, 1)`, taken twice, is `(-t⁵/5, t⁵/5, 0)`. -/
theorem model_bilinearized :
    model.IsBilinearizedSolution (⇑(constControl 1 1).1, ⇑(constControl 1 1).2) 0 0 0
      (⇑(constControl (-1) 1).1, ⇑(constControl (-1) 1).2)
      (⇑(constControl (-1) 1).1, ⇑(constControl (-1) 1).2)
      (fun z => z.2 - z.2 ^ 2) (fun z => z.2 ^ 2) (fun z => z.2)
      (fun z => z.2 - z.2 ^ 2) (fun z => z.2 ^ 2) (fun z => z.2)
      (fun z => -(z.2 ^ 5 / 5)) (fun z => z.2 ^ 5 / 5) 0 := by
  have hd : ∀ t : ℝ, HasDerivAt (fun t : ℝ => t ^ 5 / 5) (t ^ 4) t := fun t => by
    convert (hasDerivAt_pow 5 t).div_const 5 using 1
    push_cast; ring
  refine ⟨fun z => -z.2 ^ 4, fun z => z.2 ^ 4, 0, 0, 0, 0, 0, 0, 0,
    hasWeakTimeDeriv_time (f := fun t => -(t ^ 5 / 5)) (g := fun t => -t ^ 4)
      (fun t => (hd t).neg) (by fun_prop) (by simp),
    hasWeakTimeDeriv_time (f := fun t => t ^ 5 / 5) (g := fun t => t ^ 4) hd (by fun_prop)
      (by simp), hasWeakTimeDerivInitial_zero _ _,
    hasNeumannLaplacian_time (f := fun t => -(t ^ 5 / 5)) (by fun_prop),
    hasNeumannLaplacian_time (f := fun t => t ^ 5 / 5) (by fun_prop),
    hasNeumannLaplacian_zero _ _, ae_of_all _ fun z => ?_⟩
  simp only [model_deriv2_F, model_deriv3_F]
  refine ⟨?_, ?_, ?_⟩
  · simp [model, iteratedDeriv_const]
  · simp [model]; ring
  · simp [model, iteratedDeriv_const]

/-- **The control-to-state map near the reference control.** The model has a twice continuously
differentiable control-to-state map. At the control `(1, 1)` its derivative in the direction
`k = (-1, 1)` is `(t - t², t², t)` and its second derivative in the directions `k, k` is
`(-t⁵/5, t⁵/5, 0)`. -/
theorem model_controlToState :
    ∃ S : Controls → Lp ℝ ⊤ (volume.restrict model.Q) × Lp ℝ ⊤ (volume.restrict model.Q) ×
        Lp ℝ ⊤ (volume.restrict model.Q),
      ContDiff ℝ 2 S ∧
      (∀ u : Controls, ∃ μ φ σ : SpaceTime → ℝ, model.IsStateSolution (⇑u.1, ⇑u.2) μ φ σ ∧
        ⇑(S u).1 =ᵐ[volume.restrict model.Q] μ ∧ ⇑(S u).2.1 =ᵐ[volume.restrict model.Q] φ ∧
        ⇑(S u).2.2 =ᵐ[volume.restrict model.Q] σ) ∧
      (∀ᵐ z ∂(volume.restrict model.Q),
        (fderiv ℝ S (constControl 1 1) (constControl (-1) 1)).1 z = z.2 - z.2 ^ 2 ∧
        (fderiv ℝ S (constControl 1 1) (constControl (-1) 1)).2.1 z = z.2 ^ 2 ∧
        (fderiv ℝ S (constControl 1 1) (constControl (-1) 1)).2.2 z = z.2) ∧
      ∀ᵐ z ∂(volume.restrict model.Q),
        (fderiv ℝ (fderiv ℝ S) (constControl 1 1) (constControl (-1) 1)
          (constControl (-1) 1)).1 z = -(z.2 ^ 5 / 5) ∧
        (fderiv ℝ (fderiv ℝ S) (constControl 1 1) (constControl (-1) 1)
          (constControl (-1) 1)).2.1 z = z.2 ^ 5 / 5 ∧
        (fderiv ℝ (fderiv ℝ S) (constControl 1 1) (constControl (-1) 1)
          (constControl (-1) 1)).2.2 z = 0 := by
  refine (exists_controlToState_contDiff model model_assumptions).imp fun S h =>
    ⟨h.2.1, h.1, ?_, ?_⟩
  · have a := (h.2.2.1 _ _ _ _ _ model_state).2 _ _ _ model_linearized
    filter_upwards [a.1, a.2.1, a.2.2] with z c1 c2 c3 using ⟨c1, c2, c3⟩
  · have b := (h.2.2.2 _ _ _ _ _ _ _ _ _ _ _ _ model_state model_linearized
      model_linearized).2 _ _ _ model_bilinearized
    filter_upwards [b.1, b.2.1, b.2.2] with z c1 c2 c3 using ⟨c1, c2, c3⟩

/-- The second derivative of an affine map vanishes. -/
theorem fderiv_fderiv_affine {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {S : V → W} (A : V →L[ℝ] W) (b : W)
    (hS : ∀ u, S u = A u + b) (x y z : V) : fderiv ℝ (fderiv ℝ S) x y z = 0 := by
  have e : fderiv ℝ S = fun _ => A := by
    funext u
    rw [funext hS]
    exact (A.hasFDerivAt.add_const b).fderiv
  rw [e]; simp

/-- The control-to-state map of the model is not affine: its second derivative does not vanish. -/
theorem model_controlToState_not_affine :
    ∃ S : Controls → Lp ℝ ⊤ (volume.restrict model.Q) × Lp ℝ ⊤ (volume.restrict model.Q) ×
        Lp ℝ ⊤ (volume.restrict model.Q),
      (∀ u : Controls, ∃ μ φ σ : SpaceTime → ℝ, model.IsStateSolution (⇑u.1, ⇑u.2) μ φ σ ∧
        ⇑(S u).1 =ᵐ[volume.restrict model.Q] μ ∧ ⇑(S u).2.1 =ᵐ[volume.restrict model.Q] φ ∧
        ⇑(S u).2.2 =ᵐ[volume.restrict model.Q] σ) ∧
      ¬ ∃ (A : Controls →L[ℝ] Lp ℝ ⊤ (volume.restrict model.Q) ×
          Lp ℝ ⊤ (volume.restrict model.Q) × Lp ℝ ⊤ (volume.restrict model.Q))
          (b : Lp ℝ ⊤ (volume.restrict model.Q) × Lp ℝ ⊤ (volume.restrict model.Q) ×
            Lp ℝ ⊤ (volume.restrict model.Q)), ∀ u, S u = A u + b := by
  refine model_controlToState.imp fun S h => ⟨h.2.1, fun hA => ?_⟩
  obtain ⟨A, b, hA⟩ := hA
  have e := fderiv_fderiv_affine A b hA (constControl 1 1) (constControl (-1) 1)
    (constControl (-1) 1)
  have : (ae (volume.restrict model.Q)).NeBot := witness_ae_neBot
  have hQ : ∀ᵐ z ∂(volume.restrict model.Q), z ∈ model.Q :=
    ae_restrict_mem (Metric.isOpen_ball.prod isOpen_Ioo).measurableSet
  obtain ⟨z, hz, h0, hzQ⟩ :=
    (h.2.2.2.and ((Lp.coeFn_zero ℝ ⊤ (volume.restrict model.Q)).and hQ)).exists
  have h2 := hz.2.1
  rw [e] at h2
  have h3 : (0 : ℝ) = z.2 ^ 5 / 5 := h0.symm.trans h2
  have h4 : 0 < z.2 := hzQ.2.1
  exact absurd h3 (by positivity : (0 : ℝ) < z.2 ^ 5 / 5).ne

end DomainsTest.Biology.CancerGenomics.ChemotacticTumourControlExistsControlToStateContDiff
