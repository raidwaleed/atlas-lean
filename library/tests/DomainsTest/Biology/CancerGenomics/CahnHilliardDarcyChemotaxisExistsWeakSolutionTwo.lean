/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.CancerGenomics.CahnHilliardDarcyChemotaxisExistsWeakSolutionTwo
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Tests for the weak solutions of the Cahn–Hilliard–Darcy tumour model in two dimensions

The three conclusions of
`WantedExt.Biology.CancerGenomics.CahnHilliardDarcyChemotaxisWanted.exists_weakSolution_two` on the
unit disc of `ℝ²`, which is shown to be a bounded domain with `C³` boundary. The data are not
constant: `φ₀(x) = x₀`, `σ₀ = 1`, `σ_∞ = 1`, the sources depend on `φ`, `μ` and `σ`, and the mass
source is `Γ_v(t, x) = s x₀`, with `s = 1` for the first two conclusions and `s = 0` for the third.
Both growth conditions of (A5) are used: a quadratic potential with `Θ_φ = 0` (no strictly positive
lower bound), and
the double well potential `(1 - t²)² / 4` with `Θ_φ = 1`.
-/


open MeasureTheory Set Filter
open scoped ENNReal ContDiff RealInnerProductSpace
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open Domains.Biology.CancerGenomics.CahnHilliardDarcyChemotaxis
open WantedExt.Biology.CancerGenomics.CahnHilliardDarcyChemotaxisWanted

namespace DomainsTest.Biology.CancerGenomics.CahnHilliardDarcyChemotaxisExistsWeakSolutionTwo

/-- The unit disc. -/
private noncomputable def disc : Set (E 2) := Metric.ball 0 1

/-- The unit disc is a bounded domain with `C³` boundary: near a boundary point `x` it is the side
`⟪y, x⟫ < √(1 - ‖y‖² + ⟪y, x⟫²)` of a graph. -/
private theorem disc_domain : IsBoundedC3Domain disc := by
  refine ⟨(convex_ball _ _).isConnected ⟨0, by simp⟩, Metric.isBounded_ball,
    Metric.isOpen_ball, fun x hx => ?_⟩
  have hx1 : ‖x‖ = 1 := by
    rw [disc, frontier_ball _ one_ne_zero] at hx
    simpa using hx
  have key : ∀ y ∈ Metric.ball x (1 / 2), 0 < ⟪y, x⟫ ∧ 0 < 1 - ‖y‖ ^ 2 + ⟪y, x⟫ ^ 2 := by
    intro y hy
    rw [Metric.mem_ball, dist_eq_norm] at hy
    have h1 : ‖y - x‖ ^ 2 = ‖y‖ ^ 2 - 2 * ⟪y, x⟫ + 1 := by
      rw [norm_sub_sq_real, hx1]; ring
    have h2 : ‖y - x‖ ^ 2 < 1 / 4 := by nlinarith [norm_nonneg (y - x)]
    constructor
    · nlinarith [sq_nonneg ‖y‖]
    · nlinarith [sq_nonneg (⟪y, x⟫ - 1)]
  refine ⟨1 / 2, by norm_num, x, hx1, fun y => √(1 - ‖y‖ ^ 2 + ⟪y, x⟫ ^ 2), ?_, ?_, ?_⟩
  · intro y hy
    have h0 : ContDiff ℝ 3 fun y : E 2 => 1 - ‖y‖ ^ 2 + ⟪y, x⟫ ^ 2 :=
      (contDiff_const.sub (contDiff_norm_sq ℝ)).add ((contDiff_id.inner ℝ contDiff_const).pow 2)
    exact (h0.contDiffAt.sqrt (key y hy).2.ne').contDiffWithinAt
  · intro y s
    have h1 : ‖y + s • x‖ ^ 2 = ‖y‖ ^ 2 + 2 * s * ⟪y, x⟫ + s ^ 2 := by
      rw [norm_add_sq_real, inner_smul_right, norm_smul, hx1, mul_one, Real.norm_eq_abs, sq_abs]
      ring
    have h2 : ⟪y + s • x, x⟫ = ⟪y, x⟫ + s := by
      rw [inner_add_left, inner_smul_left, real_inner_self_eq_norm_sq, hx1]
      simp
    change √(1 - ‖y + s • x‖ ^ 2 + ⟪y + s • x, x⟫ ^ 2) = √(1 - ‖y‖ ^ 2 + ⟪y, x⟫ ^ 2)
    rw [h1, h2]
    ring_nf
  · ext y
    simp only [disc, mem_inter_iff, mem_ball_zero_iff, mem_ofPred_eq]
    rw [and_comm]
    refine and_congr_right fun hy => ?_
    obtain ⟨h1, h2⟩ := key y hy
    rw [Real.lt_sqrt h1.le]
    constructor
    · intro h; nlinarith [norm_nonneg y]
    · intro h; nlinarith [norm_nonneg y]

/-- The model on the disc with potential `Ψ`, absorption coefficient `θ` and mass source `s x₀`. -/
noncomputable def model (Ψ : ℝ → ℝ) (θ s : ℝ) : Model 2 where
  A := 1
  B := 1
  D := 1
  m := fun _ => 1
  n := fun _ => 2
  Ψ := Ψ
  Λφ := fun φ σ => σ - φ
  Θφ := fun _ _ => θ
  ΛS := fun _ σ => σ
  ΘS := fun _ _ => 1
  Γv := fun _ x => s * x 0
  σInfty := fun _ _ => 1
  φ₀ := fun x => x 0
  σ₀ := fun _ => 1

theorem model_quadratic : CoefficientAssumptions (model (fun t => 4 * t ^ 2) 0 1) 1 := by
  have h1 : deriv (fun t : ℝ => 4 * t ^ 2) = fun t => 8 * t := by
    funext t
    have h : HasDerivAt (fun t : ℝ => 4 * t ^ 2) (4 * ((2 : ℕ) * t ^ (2 - 1))) t :=
      HasDerivAt.const_mul 4 (hasDerivAt_pow 2 t)
    rw [h.deriv]; norm_num; ring
  have h2 : deriv (fun t : ℝ => 8 * t) = fun _ => 8 := by
    funext t
    have h : HasDerivAt (fun t : ℝ => 8 * t) (8 * 1) t := HasDerivAt.const_mul 8 (hasDerivAt_id' t)
    rw [h.deriv, mul_one]
  refine ⟨one_pos, one_pos, one_pos, one_pos, continuous_const, continuous_const,
    ⟨1, 1, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, fun t => by simp [model]⟩,
    by simp only [model]; fun_prop, by simp only [model]; fun_prop,
    by simp only [model]; fun_prop, by simp only [model]; fun_prop,
    by simp only [model]; fun_prop, fun t => by simp only [model]; positivity,
    1, 4, 1, one_pos, by norm_num, one_pos, fun φ σ => ?_, fun t => by simp only [model]; linarith,
    by simp only [model]; norm_num, Or.inl ⟨4, 8, by norm_num, by norm_num, fun t => ?_⟩⟩
  · simp only [model]
    refine ⟨le_rfl, by simp, by simp, ?_, ?_⟩
    · have := abs_sub σ φ
      linarith
    · linarith [abs_nonneg φ]
  · simp only [model, h1, h2]
    refine ⟨by linarith, ?_, by norm_num⟩
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
    linarith

theorem model_doubleWell (s : ℝ) :
    CoefficientAssumptions (model (fun t => (1 - t ^ 2) ^ 2 / 4) 1 s) 1 := by
  have h1 : deriv (fun t : ℝ => (1 - t ^ 2) ^ 2 / 4) = fun t => t ^ 3 - t := by
    funext t
    have h : HasDerivAt (fun t : ℝ => 1 - t ^ 2) (-((2 : ℕ) * t ^ (2 - 1))) t :=
      HasDerivAt.const_sub 1 (hasDerivAt_pow 2 t)
    have h' : HasDerivAt (fun t : ℝ => (1 - t ^ 2) ^ 2 / 4) _ t :=
      HasDerivAt.div_const (HasDerivAt.fun_pow h 2) 4
    rw [h'.deriv]; norm_num; ring
  have h2 : deriv (fun t : ℝ => t ^ 3 - t) = fun t => 3 * t ^ 2 - 1 := by
    funext t
    have h : HasDerivAt (fun t : ℝ => t ^ 3 - t) ((3 : ℕ) * t ^ (3 - 1) - 1) t :=
      HasDerivAt.fun_sub (hasDerivAt_pow 3 t) (hasDerivAt_id' t)
    rw [h.deriv]; norm_num
  refine ⟨one_pos, one_pos, one_pos, one_pos, continuous_const, continuous_const,
    ⟨1, 1, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, fun t => by simp [model]⟩,
    by simp only [model]; fun_prop, by simp only [model]; fun_prop,
    by simp only [model]; fun_prop, by simp only [model]; fun_prop,
    by simp only [model]; fun_prop, fun t => by simp only [model]; positivity,
    1, 4, 20, one_pos, by norm_num, by norm_num, fun φ σ => ?_,
    fun t => by simp only [model]; nlinarith [sq_nonneg (t ^ 2 - 9)],
    by simp only [model]; norm_num,
    Or.inr ⟨1, 3, 2, one_pos, by norm_num, by norm_num, by norm_num, fun φ σ => le_rfl,
      fun t => ?_⟩⟩
  · simp only [model]
    refine ⟨zero_le_one, by simp, by simp, ?_, ?_⟩
    · have := abs_sub σ φ
      linarith
    · linarith [abs_nonneg φ]
  · simp only [model, h1, h2]
    have : |t| ^ (2 : ℝ) = t ^ 2 := by rw [Real.rpow_two, sq_abs]
    rw [this, abs_le]
    constructor <;> nlinarith [sq_nonneg t]

/-- The unit circle has finite length. -/
theorem circle_finite : Measure.hausdorffMeasure 1 (frontier disc) < ⊤ := by
  let c : ℝ → E 2 := fun t => !₂[Real.cos t, Real.sin t]
  have hl : LipschitzWith 2 c := by
    refine LipschitzWith.of_dist_le_mul fun s t => ?_
    have h1 : |Real.cos s - Real.cos t| ≤ |s - t| := by
      simpa using Real.abs_cos_sub_cos_le s t
    have h2 : |Real.sin s - Real.sin t| ≤ |s - t| := by
      simpa using Real.abs_sin_sub_sin_le s t
    rw [EuclideanSpace.dist_eq, Real.dist_eq]
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    simp only [c, Fin.sum_univ_two, Real.dist_eq, sq_abs, Matrix.cons_val_zero,
      Matrix.cons_val_one, NNReal.coe_ofNat]
    nlinarith [sq_le_sq' (by linarith [neg_abs_le (Real.cos s - Real.cos t)])
      ((le_abs_self _).trans h1), sq_le_sq' (by linarith [neg_abs_le (Real.sin s - Real.sin t)])
      ((le_abs_self _).trans h2), abs_nonneg (s - t)]
  have hs : frontier disc ⊆ c '' Icc (-Real.pi) Real.pi := by
    intro x hx
    rw [disc, frontier_ball _ one_ne_zero, mem_sphere_zero_iff_norm] at hx
    have h1 : x 0 ^ 2 + x 1 ^ 2 = 1 := by
      have := EuclideanSpace.norm_sq_eq x
      rw [hx, Fin.sum_univ_two] at this
      simpa using this.symm
    obtain ⟨z, h0, h1'⟩ : ∃ z : ℂ, z.re = x 0 ∧ z.im = x 1 := ⟨⟨x 0, x 1⟩, rfl, rfl⟩
    have hn : ‖z‖ = 1 := by
      rw [Complex.norm_def, Complex.normSq_apply, Real.sqrt_eq_one, h0, h1']
      linarith
    have hz0 : z ≠ 0 := by
      intro h; rw [h] at hn; simp at hn
    refine ⟨z.arg, ⟨(Complex.neg_pi_lt_arg z).le, Complex.arg_le_pi z⟩, ?_⟩
    ext i
    fin_cases i
    · simp [c, Complex.cos_arg hz0, hn, h0]
    · simp [c, Complex.sin_arg, hn, h1']
  calc Measure.hausdorffMeasure 1 (frontier disc)
      ≤ Measure.hausdorffMeasure 1 (c '' Icc (-Real.pi) Real.pi) := measure_mono hs
    _ ≤ (2 : ℝ≥0∞) ^ (1 : ℝ) * Measure.hausdorffMeasure 1 (Icc (-Real.pi) Real.pi) := by
        simpa using hl.hausdorffMeasure_image_le zero_le_one (Icc (-Real.pi) Real.pi)
    _ < ⊤ := by
        rw [hausdorffMeasure_real, Real.volume_Icc]
        exact ENNReal.mul_lt_top (by simp) ENNReal.ofReal_lt_top

theorem surface_finite : IsFiniteMeasure (surfaceMeasure disc) := by
  refine ⟨?_⟩
  rw [surfaceMeasure, smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
  refine ENNReal.mul_lt_top (ENNReal.div_lt_top measure_ball_lt_top.ne (by simp)) ?_
  simpa using circle_finite

/-- The first coordinate is an element of `H¹` of the disc with gradient `(1, 0)`. -/
theorem coord_witness : IsSobolevWitness 1 2 disc (fun x => x 0)
    fun α => if α = 0 then fun x => x 0 else if α = Pi.single 0 1 then 1 else 0 := by
  have hf : IsFiniteMeasure (volume.restrict disc) := ⟨by simpa [disc] using measure_ball_lt_top⟩
  have hb : ∀ᵐ x ∂(volume.restrict disc), ‖x 0‖ ≤ 1 := by
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
    exact (PiLp.norm_apply_le x 0).trans (mem_ball_zero_iff.1 hx).le
  have h0 : MemLp (fun x : E 2 => x 0) 2 (volume.restrict disc) :=
    MemLp.of_bound (by fun_prop) 1 hb
  have hc : ∀ c : ℝ, MemLp (fun _ : E 2 => c) 2 (volume.restrict disc) := fun c => memLp_const c
  have hl : ∀ {f : E 2 → ℝ}, Continuous f → LocallyIntegrableOn f disc := fun hf =>
    hf.locallyIntegrable.locallyIntegrableOn _
  have hr : ∀ ψ : E 2 → ℝ, tsupport ψ ⊆ disc → ∀ f : E 2 → ℝ,
      ∫ x in disc, f x * ψ x = ∫ x, f x * ψ x := fun ψ hs f =>
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport fun h => hx (hs h), mul_zero]
  have hip : ∀ (i : Fin 2) (ψ : E 2 → ℝ), ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      ∫ x : E 2, x 0 * fderiv ℝ ψ x (EuclideanSpace.single i 1) =
        -∫ x : E 2, (if i = 0 then 1 else 0) * ψ x := by
    intro i ψ h1 h2
    have hd : ∀ x : E 2, HasFDerivAt (fun y : E 2 => y 0)
        (EuclideanSpace.proj 0 : E 2 →L[ℝ] ℝ) x := fun x =>
      (EuclideanSpace.proj 0 : E 2 →L[ℝ] ℝ).hasFDerivAt
    have hd' : ∀ x : E 2, fderiv ℝ (fun y : E 2 => y 0) x (EuclideanSpace.single i 1) =
        if i = 0 then 1 else 0 := by
      intro x
      rw [(hd x).fderiv]
      fin_cases i <;> simp
    have c1 : Continuous ψ := h1.continuous
    have c2 : Continuous fun x => fderiv ℝ ψ x (EuclideanSpace.single i (1 : ℝ)) :=
      (h1.continuous_fderiv (by simp)).clm_apply continuous_const
    have s2 : HasCompactSupport fun x => fderiv ℝ ψ x (EuclideanSpace.single i (1 : ℝ)) :=
      h2.fderiv_apply (𝕜 := ℝ) _
    have i1 : Integrable fun x : E 2 => (if i = 0 then (1 : ℝ) else 0) * ψ x :=
      (continuous_const.mul c1).integrable_of_hasCompactSupport h2.mul_left
    have i2 : Integrable fun x : E 2 => x 0 * fderiv ℝ ψ x (EuclideanSpace.single i (1 : ℝ)) :=
      (Continuous.mul (by fun_prop) c2).integrable_of_hasCompactSupport s2.mul_left
    have i3 : Integrable fun x : E 2 => x 0 * ψ x :=
      (Continuous.mul (by fun_prop) c1).integrable_of_hasCompactSupport h2.mul_left
    rw [integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (by simpa only [hd'] using i1) i2 i3
      (fun x _ => (hd x).differentiableAt) fun x _ => h1.differentiable (by simp) x]
    simp only [hd']
  refine ⟨h0, fun α hα => ?_⟩
  rw [Fin.sum_univ_two] at hα
  have hcase : α = 0 ∨ α = Pi.single 0 1 ∨ α = Pi.single 1 1 := by
    have : (α 0 = 0 ∧ α 1 = 0) ∨ (α 0 = 1 ∧ α 1 = 0) ∨ (α 0 = 0 ∧ α 1 = 1) := by omega
    rcases this with h | h | h
    · exact Or.inl (funext fun i => by fin_cases i <;> simp [h])
    · exact Or.inr (Or.inl (funext fun i => by fin_cases i <;> simp [h]))
    · exact Or.inr (Or.inr (funext fun i => by fin_cases i <;> simp [h]))
  have hne : (Pi.single 0 1 : Fin 2 → ℕ) ≠ 0 := fun h => by simpa using congrFun h 0
  have hne' : (Pi.single 1 1 : Fin 2 → ℕ) ≠ 0 := fun h => by simpa using congrFun h 1
  have hne2 : (Pi.single 1 1 : Fin 2 → ℕ) ≠ Pi.single 0 1 := fun h => by simpa using congrFun h 0
  rcases hcase with rfl | rfl | rfl
  · refine ⟨by simpa using h0, hl (by fun_prop), by simpa using hl (by fun_prop), fun ψ hη => ?_⟩
    simp [MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem.mixedDeriv,
      List.finRange_succ]
  · simp only [ite_eq_right hne, ite_true]
    refine ⟨hc 1, hl (by fun_prop), hl continuous_const, fun ψ hη => ?_⟩
    have hs : tsupport (fun x => fderiv ℝ ψ x (EuclideanSpace.single 0 (1 : ℝ))) ⊆ disc :=
      (tsupport_fderiv_apply_subset ℝ _).trans hη.2.2
    have h1 : ∫ x in disc, ψ x = ∫ x, ψ x := by simpa using hr ψ hη.2.2 fun _ => 1
    simpa [MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem.mixedDeriv,
      MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem.partialDeriv,
      List.finRange_succ, hr _ hs, h1] using hip 0 ψ hη.1 hη.2.1
  · simp only [ite_eq_right hne', ite_eq_right hne2]
    refine ⟨hc 0, hl (by fun_prop), hl continuous_const, fun ψ hη => ?_⟩
    have hs : tsupport (fun x => fderiv ℝ ψ x (EuclideanSpace.single 1 (1 : ℝ))) ⊆ disc :=
      (tsupport_fderiv_apply_subset ℝ _).trans hη.2.2
    simpa [MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem.mixedDeriv,
      MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem.partialDeriv,
      List.finRange_succ, hr _ hs] using hip 1 ψ hη.1 hη.2.1

theorem coord_mean : ∫ x in disc, x 0 = 0 := by
  have h := (LinearIsometryEquiv.neg ℝ (E := E 2)).measurePreserving
  have h1 : ∫ x in disc, (-x) 0 = ∫ x in disc, x 0 := by
    have := h.setIntegral_preimage_emb
      (LinearIsometryEquiv.neg ℝ (E := E 2)).toHomeomorph.measurableEmbedding
      (fun x : E 2 => x 0) disc
    have hp : (LinearIsometryEquiv.neg ℝ (E := E 2)) ⁻¹' disc = disc := by
      ext x; simp [disc]
    rw [hp] at this
    simpa using this
  have h2 : ∫ x in disc, (-x) 0 = -∫ x in disc, x 0 := by
    rw [← integral_neg]; rfl
  linarith

theorem model_data (Ψ : ℝ → ℝ) (θ s : ℝ) : DataAssumptions (model Ψ θ s) disc 1 := by
  have hf : IsFiniteMeasure (volume.restrict disc) := ⟨by simpa [disc] using measure_ball_lt_top⟩
  have hs := surface_finite
  have hw := coord_witness
  have hc : ∀ (c p : ℝ≥0∞), c ≠ ⊤ →
      eLpNorm (fun _ : ℝ => c) p (volume.restrict (Ioo (0 : ℝ) 1)) < ⊤ := by
    intro c p hc
    lift c to NNReal using hc
    have h := (memLp_const (μ := volume.restrict (Ioo (0 : ℝ) 1)) (p := p) (c : ℝ)).eLpNorm_lt_top
    refine lt_of_eq_of_lt (eLpNorm_congr_eNorm_ae ?_ ?_ (Eventually.of_forall fun t => ?_)) h
    all_goals first | fun_prop | simp
  have h1 : MemLp (fun x : E 2 => s * x 0) 2 (volume.restrict disc) := hw.1.const_mul s
  refine ⟨?_, .of_forall fun t => ⟨h1, ?_⟩, hc _ _ h1.eLpNorm_lt_top.ne, measurable_const,
    hc _ _ (memLp_const (1 : ℝ)).eLpNorm_lt_top.ne, memLp_const 1, _, hw⟩
  · have : Continuous fun z : ℝ × E 2 => s * z.2 0 := by fun_prop
    exact this.aestronglyMeasurable
  · simp only [model]
    rw [integral_const_mul, coord_mean, mul_zero]

/-- The first conclusion for the quadratic potential, `Γ_v = x₀`, `K = 2`, `b = 3`, `χ = 1`: one
solution has the regularity of all admissible exponents, here two choices. -/
example : ∃ (φ μ σ p : ℝ → E 2 → ℝ) (v : Fin 2 → ℝ → E 2 → ℝ),
    Nonempty (RegularWeakSolution (model (fun t => 4 * t ^ 2) 0 1) 2 1 3 disc 1
      (ENNReal.ofReal (4 / 3)) 2 (ENNReal.ofReal (9 / 8)) (ENNReal.ofReal 1) (ENNReal.ofReal 1)
      φ μ σ p v) ∧
    Nonempty (RegularWeakSolution (model (fun t => 4 * t ^ 2) 0 1) 2 1 3 disc 1
      (ENNReal.ofReal (3 / 2)) 2 (ENNReal.ofReal (10 / 9)) (ENNReal.ofReal (3 / 2))
      (ENNReal.ofReal (5 / 4)) φ μ σ p v) := by
  obtain ⟨φ, μ, σ, p, v, h⟩ := (exists_weakSolution_two disc disc_domain 1 one_pos _
    (model_data (fun t => 4 * t ^ 2) 0 1)).1 2 1 3 two_pos three_pos model_quadratic
  exact ⟨φ, μ, σ, p, v,
    h 1 1 (9 / 8) (4 / 3) le_rfl (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num)
      le_rfl (by norm_num),
    h (3 / 2) (5 / 4) (10 / 9) (3 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

/-- The initial values are attained: for the solution of the first conclusion with the double well
potential, `S.φt` witnesses that `φ` has weak initial datum `x₀`. -/
example : ∃ (φ μ σ p : ℝ → E 2 → ℝ) (v : Fin 2 → ℝ → E 2 → ℝ)
    (S : RegularWeakSolution (model (fun t => (1 - t ^ 2) ^ 2 / 4) 1 1) 1 1 1 disc 1
      (ENNReal.ofReal (3 / 2)) 2 (ENNReal.ofReal (9 / 8)) (ENNReal.ofReal 1) (ENNReal.ofReal 1)
      φ μ σ p v),
    IsWeakTimeDerivDual 2 (ENNReal.ofReal (3 / 2)) disc 1 φ (fun x => x 0) S.φt := by
  obtain ⟨φ, μ, σ, p, v, h⟩ := (exists_weakSolution_two disc disc_domain 1 one_pos _
    (model_data (fun t => (1 - t ^ 2) ^ 2 / 4) 1 1)).1 1 1 1 one_pos one_pos (model_doubleWell 1)
  obtain ⟨S⟩ := h 1 1 (9 / 8) (3 / 2) le_rfl (by norm_num) le_rfl (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  exact ⟨φ, μ, σ, p, v, S, S.φ_time⟩

/-- The second conclusion for the double well potential and `Γ_v = x₀`: the `L²(H¹)` norms of the
chemical potentials are bounded as `b` and `χ` tend to zero along `1 / (j + 1)`. -/
example : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ j : ℕ, ∃ (φ μ σ p : ℝ → E 2 → ℝ) (v : Fin 2 → ℝ → E 2 → ℝ)
    (S : RegularWeakSolution (model (fun t => (1 - t ^ 2) ^ 2 / 4) 1 1) (1 / 2) (1 / (j + 1))
      (1 / (j + 1)) disc 1 (ENNReal.ofReal (3 / 2)) 2 (ENNReal.ofReal (9 / 8)) (ENNReal.ofReal 1)
      (ENNReal.ofReal 1) φ μ σ p v), bochnerSobolevNorm 1 2 2 disc 1 S.Dμ ≤ C := by
  obtain ⟨C, hC, h⟩ := (exists_weakSolution_two disc disc_domain 1 one_pos _
    (model_data (fun t => (1 - t ^ 2) ^ 2 / 4) 1 1)).2.1 1 1 (9 / 8) (3 / 2) le_rfl (by norm_num)
      le_rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) 1 le_rfl
      (model_doubleWell 1) (1 / 2) (by norm_num)
  refine ⟨C, hC, fun j => ?_⟩
  have h0 : (0 : ℝ) < 1 / (j + 1) := by positivity
  have h1 : (1 : ℝ) / (j + 1) ≤ 1 := div_le_one_of_le₀ (by linarith [j.cast_nonneg (α := ℝ)])
    (by positivity)
  obtain ⟨φ, μ, σ, p, v, S, hS⟩ := h _ _ h0 h1 h0 h1
  refine ⟨φ, μ, σ, p, v, S, le_trans ?_ hS⟩
  unfold RegularWeakSolution.normSum
  exact ((((le_add_self.trans le_self_add).trans le_self_add).trans le_self_add).trans le_self_add)

/-- The third conclusion with `Γ_v = 0`: the bound also holds as the permeability `K` tends to zero,
so `K^{-1/2} ‖v‖` stays bounded. -/
example : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ j : ℕ, ∃ (φ μ σ p : ℝ → E 2 → ℝ) (v : Fin 2 → ℝ → E 2 → ℝ)
    (S : RegularWeakSolution (model (fun t => (1 - t ^ 2) ^ 2 / 4) 1 0) (1 / (j + 1)) 1 (1 / 2)
      disc 1 (ENNReal.ofReal (3 / 2)) 2 (ENNReal.ofReal (9 / 8)) (ENNReal.ofReal (3 / 2))
      (ENNReal.ofReal (5 / 4)) φ μ σ p v), S.normSum ≤ C := by
  obtain ⟨C, hC, h⟩ := (exists_weakSolution_two disc disc_domain 1 one_pos _
    (model_data (fun t => (1 - t ^ 2) ^ 2 / 4) 1 0)).2.2 (fun t x => by simp [model])
      (3 / 2) (5 / 4) (9 / 8) (3 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) 1 le_rfl (model_doubleWell 0)
  refine ⟨C, hC, fun j => ?_⟩
  have h0 : (0 : ℝ) < 1 / (j + 1) := by positivity
  have h1 : (1 : ℝ) / (j + 1) ≤ 1 := div_le_one_of_le₀ (by linarith [j.cast_nonneg (α := ℝ)])
    (by positivity)
  obtain ⟨φ, μ, σ, p, v, S, hS⟩ := h _ (1 / 2) 1 h0 h1 (by norm_num) (by norm_num) one_pos le_rfl
  exact ⟨φ, μ, σ, p, v, S, hS⟩

end DomainsTest.Biology.CancerGenomics.CahnHilliardDarcyChemotaxisExistsWeakSolutionTwo
