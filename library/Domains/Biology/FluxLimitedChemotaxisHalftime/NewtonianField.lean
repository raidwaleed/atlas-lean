/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.FluxLimitedChemotaxisHalftime.Hessian
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The planar Newtonian field

For a compactly supported density with two continuous derivatives the field
is a convolution with a locally integrable kernel. Differentiate on the density
side. Regularizing the kernel in this derivative formula gives positivity of
the divergence of the outward field for nonnegative densities. Comparing with
a smooth majorant then bounds the divergence uniformly on bounded families
supported in the unit disk.
-/

namespace FluxLimitedChemotaxis

open MeasureTheory Filter Topology Set
open scoped ENNReal ContDiff

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "Δ" => Laplacian.laplacian

private noncomputable def kernel (z : E) : E := (‖z‖ ^ 2)⁻¹ • z

private lemma kernel_norm (z : E) : ‖kernel z‖ = ‖z‖⁻¹ := by
  rw [kernel, norm_smul, Real.norm_of_nonneg (by positivity)]
  by_cases hz : z = 0
  · simp [hz]
  have := norm_pos_iff.mpr hz
  field_simp

private lemma kernel_local : LocallyIntegrable kernel := by
  apply locallyIntegrable_of_norm_le_rpow (C := 1) (α := 1) (by simp) (by norm_num)
  · exact Eventually.of_forall fun x ↦ by simp [kernel_norm, Real.rpow_neg_one]
  · unfold kernel
    exact (by fun_prop : Measurable (fun z : E ↦ (‖z‖ ^ 2)⁻¹ • z)).aestronglyMeasurable

private noncomputable def scaleMap : E →L[ℝ] ℝ →L[ℝ] E :=
  (ContinuousLinearMap.lsmul ℝ ℝ).flip

/-- Unnormalized outward Newtonian field of the density `f` on the plane.
The integrand uses the value zero at the diagonal. -/
public noncomputable def outwardField (f : E → ℝ) : E → E :=
  convolution kernel f scaleMap volume

variable {f : E → ℝ}

/-- The integral of the inward kernel against `f` is the negative outward field,
by `convolution_eq_swap`. -/
public theorem inward_eq_neg (f : E → ℝ) (x : E) :
    (∫ y, (f y / ‖x - y‖ ^ 2) • (y - x)) = -outwardField f x := by
  rw [outwardField, convolution_eq_swap, ← integral_neg]
  apply integral_congr_ae
  refine Eventually.of_forall fun y ↦ ?_
  change (f y / ‖x - y‖ ^ 2) • (y - x) = -(f y • kernel (x - y))
  rw [kernel, ← mul_smul, div_eq_mul_inv, ← neg_sub x y, smul_neg]

/-- For a compactly supported continuous density the inward Newtonian integrand
is integrable at every evaluation point. -/
public lemma inward_integrable (hs : HasCompactSupport f) (hf : Continuous f) (x : E) :
    Integrable (fun y ↦ (f y / ‖x - y‖ ^ 2) • (y - x)) := by
  have hi : Integrable (fun z ↦ f (x - z) • kernel z) :=
    hs.convolutionExists_right scaleMap kernel_local hf x
  apply (hi.comp_sub_left x).neg.congr
  refine Eventually.of_forall fun y ↦ ?_
  simp only [Pi.neg_apply, sub_sub_cancel, kernel, ← mul_smul, div_eq_mul_inv]
  rw [← neg_sub x y, smul_neg]

/-- A twice continuously differentiable compactly supported density has a twice
continuously differentiable field, by `HasCompactSupport.contDiff_convolution_right`. -/
public lemma outwardField_smooth (hs : HasCompactSupport f) (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 2 (outwardField f) :=
  hs.contDiff_convolution_right (n := 2) scaleMap kernel_local hf

private noncomputable def traceMap : (E →L[ℝ] E) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap ((LinearMap.trace ℝ E).comp (ContinuousLinearMap.coeLM ℝ))

private lemma field_trace (hs : HasCompactSupport f) (hf : ContDiff ℝ 1 f) (x : E) :
    divergence ℝ (outwardField f) x = ∫ z, fderiv ℝ f (x - z) (kernel z) := by
  let B := ContinuousLinearMap.precompR E scaleMap
  have hd := hs.hasFDerivAt_convolution_right scaleMap kernel_local hf x
  have hi : Integrable (fun z ↦ B (kernel z) (fderiv ℝ f (x - z))) :=
    (hs.fderiv ℝ).convolutionExists_right B kernel_local (hf.continuous_fderiv one_ne_zero) x
  change traceMap (fderiv ℝ (convolution kernel f scaleMap volume) x) = _
  rw [hd.fderiv]
  change traceMap (∫ z, B (kernel z) (fderiv ℝ f (x - z))) = _
  rw [← traceMap.integral_comp_comm hi]
  apply integral_congr_ae
  exact Eventually.of_forall fun z ↦
    LinearMap.trace_smulRight (fderiv ℝ f (x - z)).toLinearMap (kernel z)

private noncomputable def regularized (h : ℝ) (z : E) : E := (h + ‖z‖ ^ 2)⁻¹ • z

private lemma regularized_smooth {h : ℝ} (hh : 0 < h) : ContDiff ℝ 1 (regularized h) :=
  ((contDiff_const.add (contDiff_norm_sq ℝ)).inv (fun z ↦ by
    change h + ‖z‖ ^ 2 ≠ 0
    positivity)).smul contDiff_id

private lemma regularized_trace {h : ℝ} (hh : 0 < h) (z : E) :
    0 ≤ divergence ℝ (regularized h) z := by
  let H (s : ℝ) := (h + s)⁻¹
  have hp : h + ‖z‖ ^ 2 ≠ 0 := by positivity
  have hd : HasDerivAt H (-(1 : ℝ) / (h + ‖z‖ ^ 2) ^ 2) (‖z‖ ^ 2) :=
    ((hasDerivAt_id' _).const_add h).inv hp
  have hg : HasGradientAt (fun y : E ↦ ‖y‖ ^ 2) ((2 : ℝ) • z) z := by
    simpa only [real_inner_self_eq_norm_sq] using hasGradientAt_inner_self z
  have hc := HasDerivAt.comp_hasGradientAt hg hd
  have hi : divergence ℝ (fun y : E ↦ y) z = 2 := by
    simp [divergence]
  change 0 ≤ divergence ℝ (fun y : E ↦ H (‖y‖ ^ 2) • y) z
  rw [plane_div_smul hc.differentiableAt differentiableAt_fun_id, hi, hc.gradient,
    real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
  unfold H
  field_simp
  linarith

private lemma kernel_majorant {G : E → ℝ} (hs : HasCompactSupport G) (hc : Continuous G)
    (hp : ∀ x, 0 ≤ G x) :
    ∃ C : ℝ, ∀ x, Integrable (fun z ↦ G (x - z) * ‖kernel z‖) ∧
      (∫ z, G (x - z) * ‖kernel z‖) ≤ C := by
  let D := Metric.closedBall (0 : E) 1
  have hD : IsCompact D := isCompact_closedBall _ _
  let K := D.indicator (fun z ↦ ‖kernel z‖)
  have hi : Integrable K :=
    IntegrableOn.integrable_indicator (kernel_local.integrableOn_isCompact hD).norm hD.measurableSet
  obtain ⟨B, hb⟩ := hs.exists_bound_of_continuous hc
  refine ⟨B * (∫ z, K z) + ∫ z, G z, ?_⟩
  intro x
  have h (z) : G (x - z) * ‖kernel z‖ ≤ B * K z + G (x - z) := by
    by_cases hz : z ∈ D
    · rw [show K z = ‖kernel z‖ from indicator_of_mem hz _]
      exact (mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hb _)) (norm_nonneg _)).trans
        (le_add_of_nonneg_right (hp _))
    rw [show K z = 0 from indicator_of_notMem hz _, mul_zero, zero_add, kernel_norm]
    unfold D at hz
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hz
    exact mul_le_of_le_one_right (hp _) (inv_le_one_of_one_le₀ hz.le)
  have hj := (hc.integrable_of_hasCompactSupport (μ := volume) hs).comp_sub_left x
  have hf : Integrable (fun z ↦ G (x - z) * ‖kernel z‖) := by
    apply ((hi.const_mul B).add hj).mono'
      ((hc.comp (continuous_const.sub continuous_id')).aestronglyMeasurable.mul
        kernel_local.aestronglyMeasurable.norm)
    apply Eventually.of_forall
    intro z
    change ‖G (x - z) * ‖kernel z‖‖ ≤ _
    rw [Real.norm_of_nonneg (mul_nonneg (hp _) (norm_nonneg _))]
    exact h z
  refine ⟨hf, (integral_mono hf ((hi.const_mul B).add hj) h).trans ?_⟩
  erw [integral_add (hi.const_mul B) hj, integral_const_mul, integral_sub_left_eq_self]

private lemma regularized_positive (hs : HasCompactSupport f) (hf : ContDiff ℝ 1 f)
    (hp : ∀ x, 0 ≤ f x) (x : E) {h : ℝ} (hh : 0 < h) :
    0 ≤ ∫ z, fderiv ℝ f (x - z) (regularized h z) := by
  let w := fun z ↦ f (x - z)
  let F := fun z ↦ w z • regularized h z
  have hw : ContDiff ℝ 1 w := hf.comp (contDiff_const.sub contDiff_id)
  have hF : ContDiff ℝ 1 F := hw.smul (regularized_smooth hh)
  have hw' : HasCompactSupport w := hs.comp_homeomorph (Homeomorph.subLeft x)
  have hv : HasCompactSupport F := hw'.smul_right
  let D := tsupport F
  have hi := integral_plane_divergence (D := D) hv hF
    (fun z hz ↦ image_eq_zero_of_notMem_tsupport hz)
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz ↦ by
    have he : F =ᶠ[𝓝 z] fun _ ↦ 0 := notMem_tsupport_iff_eventuallyEq.mp hz
    simp [plane_divergence, he.fderiv_eq])] at hi
  let a z := w z * divergence ℝ (regularized h) z
  let b z := fderiv ℝ f (x - z) (regularized h z)
  have he (z) : divergence ℝ F z = a z - b z := by
    have hd : HasFDerivAt w ((fderiv ℝ f (x - z)).comp
        (-(ContinuousLinearMap.id ℝ E))) z :=
      (hf.differentiable one_ne_zero _).hasFDerivAt.comp z ((hasFDerivAt_id _).const_sub x)
    unfold F a b
    rw [plane_div_smul hd.differentiableAt ((regularized_smooth hh).differentiable one_ne_zero z),
      inner_gradient_left, hd.fderiv]
    simp [sub_eq_add_neg]
  have ha : Integrable a := (hw.continuous.mul (continuous_divergence
    (regularized_smooth hh))).integrable_of_hasCompactSupport hw'.mul_right
  have hb : Integrable b := by
    have hc := (hf.continuous_fderiv one_ne_zero).comp
      ((continuous_const (y := x)).sub (continuous_id' (X := E)))
    apply (hc.clm_apply (regularized_smooth hh).continuous).integrable_of_hasCompactSupport
    have ht := (hs.fderiv ℝ).comp_homeomorph (Homeomorph.subLeft x)
    apply HasCompactSupport.intro ht
    intro z hz
    have hz' := image_eq_zero_of_notMem_tsupport hz
    change fderiv ℝ f (x - z) = 0 at hz'
    simp [hz']
  simp_rw [he] at hi
  rw [integral_sub ha hb, sub_eq_zero] at hi
  exact hi ▸ (integral_nonneg fun z ↦ mul_nonneg (hp (x - z)) (regularized_trace hh z))

private lemma kernel_le {h : ℝ} (hh : 0 < h) (z : E) : ‖regularized h z‖ ≤ ‖kernel z‖ := by
  by_cases hz : z = 0
  · simp [hz, regularized, kernel]
  have := norm_pos_iff.mpr hz
  rw [regularized, kernel, norm_smul, norm_smul, Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (by positivity)]
  gcongr
  exact le_add_of_nonneg_left hh.le

private lemma kernel_limit (z : E) : Tendsto (fun h ↦ regularized h z) (𝓝[>] 0) (𝓝 (kernel z)) := by
  by_cases hz : z = 0
  · simp [hz, regularized, kernel]
  have hc : ContinuousAt (fun h ↦ regularized h z) 0 := by
    have := norm_pos_iff.mpr hz
    unfold regularized
    fun_prop (disch := simp [hz])
  simpa [kernel, regularized] using hc.continuousWithinAt (s := Ioi 0) |>.tendsto

private lemma trace_integrable (hs : HasCompactSupport f) (hf : ContDiff ℝ 1 f) (x : E) :
    Integrable (fun z ↦ fderiv ℝ f (x - z) (kernel z)) := by
  let B := ContinuousLinearMap.precompR E scaleMap
  have hi : Integrable (fun z ↦ B (kernel z) (fderiv ℝ f (x - z))) :=
    (hs.fderiv ℝ).convolutionExists_right B kernel_local (hf.continuous_fderiv one_ne_zero) x
  apply (traceMap.integrable_comp hi).congr
  exact Eventually.of_forall fun z ↦
    LinearMap.trace_smulRight (fderiv ℝ f (x - z)).toLinearMap (kernel z)

/-- The outward field of a compactly supported nonnegative continuously
differentiable density has nonnegative divergence at every point. -/
public lemma outward_divergence_nonneg (hs : HasCompactSupport f) (hf : ContDiff ℝ 1 f)
    (hp : ∀ x, 0 ≤ f x) (x : E) : 0 ≤ divergence ℝ (outwardField f) x := by
  rw [field_trace hs hf]
  have hd := hf.continuous_fderiv one_ne_zero
  obtain ⟨C, hC⟩ := kernel_majorant (hs.fderiv ℝ).norm hd.norm (fun _ ↦ norm_nonneg _)
  have lim : Tendsto (fun h ↦ ∫ z, fderiv ℝ f (x - z) (regularized h z))
      (𝓝[>] 0) (𝓝 (∫ z, fderiv ℝ f (x - z) (kernel z))) := by
    apply tendsto_integral_filter_of_dominated_convergence _ _ _ (hC x).1
    · exact Eventually.of_forall fun z ↦
        (fderiv ℝ f (x - z)).continuous.continuousAt.tendsto.comp (kernel_limit z)
    · filter_upwards [self_mem_nhdsWithin] with h hh
      exact ((hd.comp (continuous_const.sub continuous_id')).clm_apply
        (regularized_smooth hh).continuous).aestronglyMeasurable
    filter_upwards [self_mem_nhdsWithin] with h hh
    exact Eventually.of_forall fun z ↦ (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_left (kernel_le hh z) (norm_nonneg _))
  exact ge_of_tendsto lim (mem_of_superset self_mem_nhdsWithin fun _ hh ↦
    regularized_positive hs hf hp x hh)

private lemma divergence_mono {g : E → ℝ} (hs : HasCompactSupport f) (hf : ContDiff ℝ 1 f)
    (ht : HasCompactSupport g) (hg : ContDiff ℝ 1 g) (h : ∀ x, f x ≤ g x) (x : E) :
    divergence ℝ (outwardField f) x ≤ divergence ℝ (outwardField g) x := by
  have hp := outward_divergence_nonneg (ht.sub hs) (hg.sub hf)
    (fun y ↦ sub_nonneg.mpr (h y)) x
  rw [field_trace (ht.sub hs) (hg.sub hf)] at hp
  rw [field_trace hs hf, field_trace ht hg, ← sub_nonneg, ← integral_sub
    (trace_integrable ht hg x) (trace_integrable hs hf x)]
  simp_rw [fderiv_sub (hg.differentiable one_ne_zero _) (hf.differentiable one_ne_zero _)] at hp
  exact hp

private lemma bound_by_majorant {g : E → ℝ} (ht : HasCompactSupport g) (hg : ContDiff ℝ 1 g)
    (hp : ∀ x, 0 ≤ g x) :
    ∃ R : ℝ, ∀ f : E → ℝ, HasCompactSupport f → ContDiff ℝ 1 f →
      (∀ y, 0 ≤ f y) → (∀ y, f y ≤ g y) → ∀ x,
      ‖outwardField f x‖ ≤ R ∧ |divergence ℝ (outwardField f) x| ≤ R := by
  obtain ⟨B, hb⟩ := kernel_majorant ht hg.continuous hp
  obtain ⟨C, hc⟩ := kernel_majorant (ht.fderiv ℝ).norm
    (hg.continuous_fderiv one_ne_zero).norm (fun _ ↦ norm_nonneg _)
  refine ⟨max B C, ?_⟩
  intro f hs hf hn h x
  constructor
  · apply le_max_of_le_left
    have hi : Integrable (fun z ↦ f (x - z) • kernel z) :=
      hs.convolutionExists_right scaleMap kernel_local hf.continuous x
    apply le_trans (norm_integral_le_integral_norm _)
    apply le_trans _ (hb x).2
    refine integral_mono hi.norm (hb x).1 fun z ↦ ?_
    change ‖f (x - z) • kernel z‖ ≤ _
    rw [norm_smul, Real.norm_of_nonneg (hn _)]
    exact mul_le_mul_of_nonneg_right (h _) (norm_nonneg _)
  apply le_max_of_le_right
  rw [abs_of_nonneg (outward_divergence_nonneg hs hf hn x)]
  apply (divergence_mono hs hf ht hg h x).trans
  rw [field_trace ht hg]
  apply le_trans _ (hc x).2
  exact integral_mono (trace_integrable ht hg x) (hc x).1 fun z ↦
    (le_abs_self _).trans ((fderiv ℝ g (x - z)).le_opNorm (kernel z))

/-- A uniform upper bound on the gradient norm and absolute Laplacian of
twice continuously differentiable potentials with gradients given by the
inward Newtonian integral with fixed real multiplier `k`. The
nonnegative twice continuously differentiable
densities are bounded by `B ≥ 0` and vanish outside the closed unit disk.
The gradient of each such potential has two continuous derivatives. -/
public theorem newtonian_bounds {B : ℝ} (hB : 0 ≤ B) (k : ℝ) :
    ∃ R : ℝ, ∀ f c : E → ℝ, ContDiff ℝ 2 f → ContDiff ℝ 2 c →
      (∀ x, f x ∈ Icc (0 : ℝ) B) → (∀ x ∉ Metric.closedBall (0 : E) 1, f x = 0) →
      (∀ x, gradient c x = k • ∫ y, (f y / ‖x - y‖ ^ 2) • (y - x)) →
      ContDiff ℝ 2 (gradient c) ∧ (∀ x, ‖gradient c x‖ ≤ R) ∧ (∀ x, |Δ c x| ≤ R) := by
  let φ : ContDiffBump (0 : E) := ⟨1, 2, by norm_num, by norm_num⟩
  let g := fun x ↦ B * φ x
  have hg : ContDiff ℝ 1 g := contDiff_const.mul (φ.contDiff (n := 1))
  have ht : HasCompactSupport g := φ.hasCompactSupport.mul_left
  have hp (x) : 0 ≤ g x := mul_nonneg hB φ.nonneg
  obtain ⟨R, hR⟩ := bound_by_majorant ht hg hp
  refine ⟨|k| * R, ?_⟩
  intro f c hf hc hb hs he
  have hs' := HasCompactSupport.intro (isCompact_closedBall _ _) hs
  have hu (x) : f x ≤ g x := by
    by_cases hx : x ∈ Metric.closedBall (0 : E) 1
    · simpa [g, φ.one_of_mem_closedBall hx] using (hb x).2
    rw [hs _ hx]
    exact hp x
  have h := hR f hs' (hf.of_le (by norm_num)) (fun x ↦ (hb x).1) hu
  have heq : gradient c = fun x ↦ (-k) • outwardField f x := by
    ext x
    rw [he x, inward_eq_neg, neg_smul, smul_neg]
  have hd := outwardField_smooth hs' hf
  constructor
  · rw [heq]
    exact (contDiff_const (c := -k)).smul hd
  constructor
  · intro x
    rw [heq, norm_smul, norm_neg, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (h x).1 (abs_nonneg _)
  intro x
  rw [← plane_div_gradient hc, heq,
    divergence_const_smul (hd.differentiable (by norm_num) x), abs_mul, abs_neg]
  exact mul_le_mul_of_nonneg_left (h x).2 (abs_nonneg _)

end FluxLimitedChemotaxis
