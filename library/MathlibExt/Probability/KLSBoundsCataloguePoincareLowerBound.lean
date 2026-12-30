/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Geometry.KLSLowerBound
public import MathlibExt.Probability.Geometry.KLSPoincareCheeger
public import MathlibExt.Probability.Geometry.StdGaussianInverseCheeger
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import MathlibExt.Probability.Distributions.GaussianDensity
import MathlibExt.Probability.Geometry.ThinShellMoments
import MathlibExt.Probability.Martingale.BipowerVariation
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# Lower Poincaré–Cheeger comparison with coefficient `1/π`

For an isotropic log-concave probability measure `μ` on `ℝⁿ` with `n ≥ 1`, inverse Cheeger
constant `ψ(μ)` and smooth Poincaré constant `C_P(μ)`, both in `[0, ∞]`, this module proves
`(1/π) ψ(μ)² ≤ C_P(μ)`.

## Main results

* `MathlibExt.Probability.KLS.catalogue_poincare_lower_bound`: the comparison above.

## Proof outline

Let `C > 0` be a finite smooth Poincaré bound for `μ`, let `X` have law `μ`, let `W` be an
independent standard Gaussian vector and let `μ_κ` be the law of `Y = X + κ W`.

1. Log-concavity makes the conditional mean `y ↦ E[X | Y = y]` a `C¹` map with derivative of
   norm at most one. The Markov chain which moves `y` to
   `cos t • y + (1 - cos t) • E[X | Y = y]` and adds a Gaussian vector of standard deviation
   `κ sin t` is compared with a rotation of `W`, which bounds the change of a covariance in one
   step by the `L¹` norm of a gradient.
2. For a function `g` with values in `[-1, 1]`, Gaussian integration by parts and induction on the
   number `k` of steps bound the gradient of the `k`-th iterate by `√(2 / (π k)) / (κ sin t)`.
3. The Poincaré inequality of `μ` passes to `μ_κ` up to an error of order `κ²`, and the variance
   contracts by the factor `C / (C + κ² sin² t)` in each step, up to small errors.
4. Summing over `N` steps with `N κ² sin² t = s`, and letting first `N → ∞` and then `κ → 0`,
   gives `Var g (1 - exp (-s / (2 C))) ≤ √(2 s / π) E ‖∇g‖`. With `s = 5 C / 2` and the numerical
   bound `√5 ≤ π (1 - exp (-5 / 4))` this becomes `Var f ≤ (√(π C) / 2) E ‖∇f‖` for `C¹`
   functions `f` with values in `[0, 1]` and bounded gradient.
5. Applied to smooth cutoffs between a set and its enlargements, this bounds the outer Minkowski
   boundary measure of a set `A` from below by `2 μ(A) (1 - μ(A)) / √(π C)`, which is at least
   `min (μ(A)) (1 - μ(A)) / √(π C)`.

Source: proof derived here for the Poincaré–Cheeger comparison stated in
`WantedExt.Probability.KLSBoundsWanted` (T. Tao et al., "Optimization problems" catalogue,
`constants/20c.md`, Poincaré comparison display (not read; unverified); cf. B. Klartag,
"Logarithmic bounds for isoperimetry and slices of convex sets", Ars Inveniendi Analytica
(2023), Paper No. 4, arXiv:2303.14938v1 (not read; unverified), which states the weaker
coefficient `1/9`).
-/

open MeasureTheory ProbabilityTheory Set Filter Real
open scoped NNReal ENNReal Topology RealInnerProductSpace ContDiff MeasureTheory
open MathlibExt.Probability.ThinShell

namespace MathlibExt.Probability.KLS

/-! ### Gaussian integration by parts -/

section Gauss

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "γ" => stdGaussian (EuclideanSpace ℝ (Fin n))

private lemma integrable_norm_pow (k : ℕ) : Integrable (fun x : E => ‖x‖ ^ k) γ := by
  have h : MemLp (id : E → E) (k : ℝ≥0∞) γ := IsGaussian.memLp_id _ _ (by simp)
  simpa using h.integrable_norm_pow'

/-- Functions of at most quadratic growth are Gaussian integrable. -/
private lemma integrable_growth {F : Type*} [NormedAddCommGroup F] {f : E → F}
    (hf : Continuous f) (A : ℝ) (h : ∀ x, ‖f x‖ ≤ A * (1 + ‖x‖) ^ 2) : Integrable f γ := by
  refine Integrable.mono' (g := fun x : E => A * (1 + 2 * ‖x‖ ^ 1 + ‖x‖ ^ 2)) ?_
    hf.aestronglyMeasurable (ae_of_all _ fun x => (h x).trans_eq (by ring))
  exact (((integrable_const 1).add ((integrable_norm_pow 1).const_mul 2)).add
    (integrable_norm_pow 2)).const_mul A

private lemma growth_of_fderiv {f : E → ℝ} (hf : ContDiff ℝ 1 f) {L : ℝ}
    (hL : ∀ x, ‖fderiv ℝ f x‖ ≤ L) (x : E) : |f x| ≤ |f 0| + L * ‖x‖ := by
  have h := (convex_univ : Convex ℝ (univ : Set E)).norm_image_sub_le_of_norm_fderiv_le
    (𝕜 := ℝ) (f := f) (fun y _ => hf.differentiable one_ne_zero y) (fun y _ => hL y)
    (mem_univ 0) (mem_univ x)
  rw [sub_zero, Real.norm_eq_abs] at h
  linarith [abs_sub_abs_le_abs_sub (f x) (f 0)]

private lemma hasFDerivAt_pdf (x : E) :
    HasFDerivAt (MetaMathlibExt.stdGaussianPDFReal (ι := Fin n))
      (-(MetaMathlibExt.stdGaussianPDFReal x) • innerSL ℝ x) x := by
  unfold MetaMathlibExt.stdGaussianPDFReal
  have h0 : HasFDerivAt (fun v : E => -(‖v‖ ^ 2) / 2) (-(innerSL ℝ x)) x := by
    have h1 := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (-1 / 2 : ℝ)
    refine (h1.congr_fderiv ?_).congr_of_eventuallyEq (.of_forall fun v => by ring)
    ext y
    simp
    ring
  have h := h0.exp.const_mul ((√(2 * Real.pi)) ^ Fintype.card (Fin n))⁻¹
  refine h.congr_fderiv ?_
  ext y
  simp
  ring

private lemma integral_gauss (f : E → ℝ) :
    ∫ x, f x ∂γ = ∫ x, MetaMathlibExt.stdGaussianPDFReal x * f x := by
  rw [MetaMathlibExt.stdGaussian_eq_withDensity, integral_withDensity_eq_integral_toReal_smul
    MetaMathlibExt.measurable_stdGaussianPDFReal.ennreal_ofReal
    (ae_of_all _ fun x => ENNReal.ofReal_lt_top)]
  simp [ENNReal.toReal_ofReal (MetaMathlibExt.stdGaussianPDFReal_nonneg _)]

private lemma integrable_gauss {f : E → ℝ} (hf : Integrable f γ) :
    Integrable (fun x => MetaMathlibExt.stdGaussianPDFReal x * f x) := by
  rw [MetaMathlibExt.stdGaussian_eq_withDensity, integrable_withDensity_iff_integrable_smul'
    MetaMathlibExt.measurable_stdGaussianPDFReal.ennreal_ofReal
    (ae_of_all _ fun x => ENNReal.ofReal_lt_top)] at hf
  simpa [ENNReal.toReal_ofReal (MetaMathlibExt.stdGaussianPDFReal_nonneg _)] using hf

/-- Gaussian integration by parts for a function with bounded gradient. -/
private lemma stein {f : E → ℝ} (hf : ContDiff ℝ 1 f) {L : ℝ}
    (hL : ∀ x, ‖fderiv ℝ f x‖ ≤ L) (v : E) :
    ∫ x, f x * ⟪x, v⟫ ∂γ = ∫ x, fderiv ℝ f x v ∂γ := by
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL 0)
  have hc := hf.continuous
  have hc' : Continuous (fderiv ℝ f) := hf.continuous_fderiv one_ne_zero
  have hg := growth_of_fderiv hf hL
  have h1 : Integrable (fun x => f x * ⟪x, v⟫) γ := by
    refine integrable_growth (by fun_prop) ((|f 0| + L) * ‖v‖) fun x => ?_
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    have h2 := abs_real_inner_le_norm x v
    have h3 := norm_nonneg x
    have h4 := norm_nonneg v
    have h5 := abs_nonneg (f 0)
    calc |f x| * |⟪x, v⟫| ≤ (|f 0| + L * ‖x‖) * (‖x‖ * ‖v‖) :=
          mul_le_mul (hg x) h2 (abs_nonneg _) (by positivity)
      _ ≤ (|f 0| + L) * ‖v‖ * (1 + ‖x‖) ^ 2 := by
          have : 0 ≤ ‖v‖ * (|f 0| * (1 + ‖x‖ + ‖x‖ ^ 2) + L * (1 + 2 * ‖x‖)) := by positivity
          nlinarith
  have h2 : Integrable (fun x => fderiv ℝ f x v) γ := by
    refine integrable_growth (by fun_prop) (L * ‖v‖) fun x => ?_
    refine ((fderiv ℝ f x).le_of_opNorm_le (hL x) v).trans ?_
    exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by linarith [norm_nonneg x]))
  have h3 : Integrable f γ := by
    refine integrable_growth hc (|f 0| + L) fun x => (hg x).trans ?_
    have := norm_nonneg x
    have := abs_nonneg (f 0)
    have : 0 ≤ |f 0| * (2 * ‖x‖ + ‖x‖ ^ 2) + L * (1 + ‖x‖ + ‖x‖ ^ 2) := by positivity
    nlinarith
  have hp (x : E) := hasFDerivAt_pdf x
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (𝕜 := ℝ) (μ := volume)
    (f := MetaMathlibExt.stdGaussianPDFReal (ι := Fin n)) (g := f) (v := v)
    (by
      refine (integrable_gauss h1).neg.congr (ae_of_all _ fun x => ?_)
      simp [(hp x).fderiv]
      ring)
    (integrable_gauss h2) (integrable_gauss h3) (fun x _ => (hp x).differentiableAt)
    (fun x _ => hf.differentiable one_ne_zero x)
  rw [integral_gauss, integral_gauss, h, ← integral_neg]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp [(hp x).fderiv]
  ring

private lemma stein_le {f : E → ℝ} (hf : ContDiff ℝ 1 f) {L : ℝ}
    (hL : ∀ x, ‖fderiv ℝ f x‖ ≤ L) (l : E →L[ℝ] ℝ) :
    |∫ x, f x * l x ∂γ| ≤ ‖l‖ * ∫ x, ‖fderiv ℝ f x‖ ∂γ := by
  obtain ⟨v, rfl⟩ := (InnerProductSpace.toDual ℝ E).surjective l
  have hc' : Continuous (fderiv ℝ f) := hf.continuous_fderiv one_ne_zero
  have h1 := stein hf hL v
  simp only [InnerProductSpace.toDual_apply_apply, real_inner_comm] at h1 ⊢
  rw [h1, ← integral_const_mul, LinearIsometryEquiv.norm_map, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le ?_ (ae_of_all _ fun x => ?_)
  · refine (integrable_growth (by fun_prop) L fun x => ?_).const_mul _
    rw [norm_norm]
    exact (hL x).trans (le_mul_of_one_le_right ((norm_nonneg _).trans (hL 0))
      (one_le_pow₀ (by linarith [norm_nonneg x])))
  · rw [mul_comm]
    exact (fderiv ℝ f x).le_opNorm v

/-! ### Rotation of two Gaussian points -/

private lemma rot_map (s : ℝ) : MeasurePreserving
    (fun p : E × E => (cos s • p.1 + sin s • p.2, -sin s • p.1 + cos s • p.2))
    (Measure.prod γ γ) (Measure.prod γ γ) := by
  have h : MeasurePreserving (ContinuousLinearMap.rotation s : (E × E) →L[ℝ] (E × E))
      (Measure.prod γ γ) (Measure.prod γ γ) :=
    ⟨(ContinuousLinearMap.rotation s : (E × E) →L[ℝ] (E × E)).continuous.measurable,
      IsGaussian.map_rotation_eq_self (by simp) _⟩
  exact h

private lemma integrable_norm_prod :
    Integrable (fun p : E × E => ‖p.1‖ + ‖p.2‖) (Measure.prod γ γ) := by
  have h : Integrable (fun x : E => ‖x‖) γ := by simpa using integrable_norm_pow (n := n) 1
  exact (h.comp_fst _).add (h.comp_snd _)

/-- Covariance of a function with a small rotation of another one. -/
private lemma rotation_le {f h : E → ℝ} (hf : ContDiff ℝ 1 f) (hh : ContDiff ℝ 1 h) {M D L : ℝ}
    (hM : ∀ x, |f x| ≤ M) (hD : ∀ x, ‖fderiv ℝ f x‖ ≤ D) (hL : ∀ x, ‖fderiv ℝ h x‖ ≤ L)
    {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ π / 2) :
    (∫ p : E × E, f p.1 * h p.1 ∂(Measure.prod γ γ)) -
      ∫ p : E × E, f p.1 * h (cos t • p.1 + sin t • p.2) ∂(Measure.prod γ γ) ≤
      (1 - cos t) * (L * ∫ x, ‖fderiv ℝ f x‖ ∂γ) := by
  let P : Measure (E × E) := Measure.prod γ γ
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL 0)
  have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD 0)
  have hcf := hf.continuous
  have hch := hh.continuous
  have hcf' : Continuous (fderiv ℝ f) := hf.continuous_fderiv one_ne_zero
  have hch' : Continuous (fderiv ℝ h) := hh.continuous_fderiv one_ne_zero
  let I := ∫ x, ‖fderiv ℝ f x‖ ∂γ
  let R (s : ℝ) (p : E × E) : E := cos s • p.1 + sin s • p.2
  let R' (s : ℝ) (p : E × E) : E := -sin s • p.1 + cos s • p.2
  have hR (s p) : ‖R s p‖ ≤ ‖p.1‖ + ‖p.2‖ := by
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [norm_smul, Real.norm_eq_abs]
    · exact mul_le_of_le_one_left (norm_nonneg _) (abs_cos_le_one _)
    · exact mul_le_of_le_one_left (norm_nonneg _) (abs_sin_le_one _)
  have hR' (s p) : ‖R' s p‖ ≤ ‖p.1‖ + ‖p.2‖ := by
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [norm_smul, Real.norm_eq_abs]
    · rw [abs_neg]; exact mul_le_of_le_one_left (norm_nonneg _) (abs_sin_le_one _)
    · exact mul_le_of_le_one_left (norm_nonneg _) (abs_cos_le_one _)
  have hPm (s : ℝ) : P.map (fun p : E × E => (cos s • p.1 + sin s • p.2,
      -sin s • p.1 + cos s • p.2)) = P := (rot_map s).map_eq
  have hFc (s : ℝ) : Continuous fun p : E × E => f p.1 * h (R s p) := by unfold R; fun_prop
  have hFc' (s : ℝ) : Continuous fun p : E × E => f p.1 * fderiv ℝ h (R s p) (R' s p) := by
    unfold R R'; fun_prop
  have hder (s : ℝ) : HasDerivAt (fun s => ∫ p, f p.1 * h (R s p) ∂P)
      (∫ p, f p.1 * fderiv ℝ h (R s p) (R' s p) ∂P) s := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := univ)
      (F := fun s p => f p.1 * h (R s p)) (F' := fun s p => f p.1 * fderiv ℝ h (R s p) (R' s p))
      (bound := fun p : E × E => M * (L * (‖p.1‖ + ‖p.2‖))) univ_mem
      (.of_forall fun s => (hFc s).aestronglyMeasurable) ?_
      (hFc' s).aestronglyMeasurable
      (ae_of_all _ fun p s _ => ?_) ((integrable_norm_prod.const_mul L).const_mul M)
      (ae_of_all _ fun p s _ => ?_)).2
    · refine Integrable.mono' (g := fun p : E × E => M * (|h 0| + L * (‖p.1‖ + ‖p.2‖)))
        (((integrable_const _).add (integrable_norm_prod.const_mul L)).const_mul M)
        (hFc s).aestronglyMeasurable (ae_of_all _ fun p => ?_)
      rw [norm_mul]
      refine mul_le_mul (hM _) ?_ (norm_nonneg _) hM0
      exact (growth_of_fderiv hh hL _).trans
        (add_le_add_right (mul_le_mul_of_nonneg_left (hR s p) hL0) _)
    · rw [norm_mul]
      refine mul_le_mul (hM _) ?_ (norm_nonneg _) hM0
      exact ((fderiv ℝ h _).le_of_opNorm_le (hL _) _).trans
        (mul_le_mul_of_nonneg_left (hR' s p) hL0)
    · have h1 : HasDerivAt (fun s => R s p) (R' s p) s :=
        ((hasDerivAt_cos s).smul_const p.1).add ((hasDerivAt_sin s).smul_const p.2)
      exact ((hh.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt s h1).const_mul _
  have hIe (s : ℝ) : ∫ p : E × E, ‖fderiv ℝ f (cos s • p.1 - sin s • p.2)‖ ∂P = I := by
    have h1 : ∫ p : E × E, ‖fderiv ℝ f p.1‖ ∂P = I := by
      simpa using integral_fun_fst (μ := γ) (ν := γ) (fun x : E => ‖fderiv ℝ f x‖)
    rw [← h1]
    conv_rhs => rw [← hPm (-s)]
    rw [integral_map (rot_map (-s)).measurable.aemeasurable
      (by fun_prop : Continuous _).aestronglyMeasurable]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    simp [sub_eq_add_neg]
  have hIi (s : ℝ) : Integrable
      (fun p : E × E => ‖fderiv ℝ f (cos s • p.1 - sin s • p.2)‖) P :=
    (integrable_const D).mono' (by fun_prop : Continuous _).aestronglyMeasurable
      (ae_of_all _ fun p => by rw [norm_norm]; exact hD _)
  have hb (s : ℝ) : |∫ p, f p.1 * fderiv ℝ h (R s p) (R' s p) ∂P| ≤ |sin s| * (L * I) := by
    let G (p : E × E) := f (cos s • p.1 - sin s • p.2) * fderiv ℝ h p.1 p.2
    have hGc : Continuous G := by unfold G; fun_prop
    have h1 : ∫ p, f p.1 * fderiv ℝ h (R s p) (R' s p) ∂P = ∫ p, G p ∂P := by
      conv_rhs => rw [← hPm s]
      rw [integral_map (rot_map s).measurable.aemeasurable
        hGc.aestronglyMeasurable]
      refine integral_congr_ae (ae_of_all _ fun p => ?_)
      have h2 : cos s • (cos s • p.1 + sin s • p.2) - sin s • (-sin s • p.1 + cos s • p.2) =
          p.1 := by
        have h3 := sin_sq_add_cos_sq s
        have h4 : p.1 = (sin s ^ 2 + cos s ^ 2) • p.1 := by rw [h3, one_smul]
        conv_rhs => rw [h4]
        module
      simp only [G, R, R', h2]
    have hGi : Integrable G P := by
      refine Integrable.mono' (g := fun p : E × E => M * (L * (‖p.1‖ + ‖p.2‖)))
        ((integrable_norm_prod.const_mul L).const_mul M) hGc.aestronglyMeasurable
        (ae_of_all _ fun p => ?_)
      rw [norm_mul]
      refine mul_le_mul (hM _) ?_ (norm_nonneg _) hM0
      refine ((fderiv ℝ h _).le_of_opNorm_le (hL _) _).trans (mul_le_mul_of_nonneg_left ?_ hL0)
      exact le_add_of_nonneg_left (norm_nonneg _)
    rw [h1, integral_prod _ hGi, ← hIe s, integral_prod _ (hIi s), ← integral_const_mul,
      ← integral_const_mul, ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le (((hIi s).integral_prod_left.const_mul L).const_mul _)
      (ae_of_all _ fun u => ?_)
    have h3 (v : E) : HasFDerivAt (fun v => f (cos s • u - sin s • v))
        (-sin s • fderiv ℝ f (cos s • u - sin s • v)) v := by
      have h4 : HasFDerivAt (fun v : E => cos s • u - sin s • v)
          (-(sin s • ContinuousLinearMap.id ℝ E)) v :=
        ((hasFDerivAt_id v).const_smul (sin s)).const_sub _
      refine ((hf.differentiable one_ne_zero _).hasFDerivAt.comp v h4).congr_fderiv ?_
      ext w
      simp
    have h5 (v : E) : ‖fderiv ℝ (fun v => f (cos s • u - sin s • v)) v‖ =
        |sin s| * ‖fderiv ℝ f (cos s • u - sin s • v)‖ := by
      rw [(h3 v).fderiv, norm_smul, norm_neg, Real.norm_eq_abs]
    have h6 := stein_le (f := fun v => f (cos s • u - sin s • v))
      (hf.comp (by fun_prop)) (L := D) (fun v => by
        rw [h5]
        exact (mul_le_of_le_one_left (norm_nonneg _) (abs_sin_le_one _)).trans (hD _))
      (fderiv ℝ h u)
    simp only [h5, integral_const_mul] at h6
    have h7 : 0 ≤ ∫ v, ‖fderiv ℝ f (cos s • u - sin s • v)‖ ∂γ :=
      integral_nonneg fun _ => norm_nonneg _
    refine h6.trans ?_
    have := mul_le_mul_of_nonneg_right (hL u) (mul_nonneg (abs_nonneg (sin s)) h7)
    linarith
  have hd (s : ℝ) : HasDerivAt
      (fun s => -(∫ p, f p.1 * h (R s p) ∂P) - (1 - cos s) * (L * I))
      (-(∫ p, f p.1 * fderiv ℝ h (R s p) (R' s p) ∂P) - sin s * (L * I)) s :=
    ((hder s).neg.sub (((hasDerivAt_cos s).const_sub 1).mul_const (L * I))).congr_deriv
      (by ring)
  have hmono := antitoneOn_of_deriv_nonpos (convex_Icc 0 t)
    (fun s _ => (hd s).continuousAt.continuousWithinAt)
    (fun s _ => (hd s).differentiableAt.differentiableWithinAt)
    (fun s hs => by
      rw [interior_Icc] at hs
      rw [(hd s).deriv]
      have h1 := hb s
      have h2 : 0 ≤ sin s := sin_nonneg_of_nonneg_of_le_pi hs.1.le (by linarith [hs.2, pi_pos])
      rw [abs_of_nonneg h2] at h1
      linarith [neg_abs_le (∫ p, f p.1 * fderiv ℝ h (R s p) (R' s p) ∂P)])
  have h8 := hmono (left_mem_Icc.mpr ht0) (right_mem_Icc.mpr ht0) ht0
  simp only [R, cos_zero, sin_zero, one_smul, zero_smul, add_zero, sub_self, zero_mul,
    sub_zero] at h8
  change _ - ∫ p, f p.1 * h (cos t • p.1 + sin t • p.2) ∂P ≤ (1 - cos t) * (L * I)
  linarith

/-! ### Gaussian smoothing -/

/-- Gaussian smoothing of `h` with noise scale `σ` (standard deviation `|σ|`). -/
private noncomputable def gs (σ : ℝ) (h : E → ℝ) (u : E) : ℝ := ∫ z, h (u + σ • z) ∂γ

private lemma gs_hasFDerivAt {h : E → ℝ} (hh : ContDiff ℝ 1 h) {L : ℝ}
    (hL : ∀ x, ‖fderiv ℝ h x‖ ≤ L) (σ : ℝ) (u : E) :
    HasFDerivAt (gs σ h) (∫ z, fderiv ℝ h (u + σ • z) ∂γ) u := by
  have hc := hh.continuous
  have hc' : Continuous (fderiv ℝ h) := hh.continuous_fderiv one_ne_zero
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (s := univ) (bound := fun _ => L)
    (F := fun x z => h (x + σ • z)) (F' := fun x z => fderiv ℝ h (x + σ • z))
    univ_mem (.of_forall fun x => (by fun_prop : Continuous _).aestronglyMeasurable) ?_
    (by fun_prop : Continuous _).aestronglyMeasurable (ae_of_all _ fun z x _ => hL _)
    (integrable_const L) (ae_of_all _ fun z x _ => ?_)
  · have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL 0)
    refine integrable_growth (by fun_prop) (|h 0| + L * ‖u‖ + L * |σ|) fun z => ?_
    have h1 := growth_of_fderiv hh hL (u + σ • z)
    have h2 : ‖u + σ • z‖ ≤ ‖u‖ + |σ| * ‖z‖ := by
      simpa [norm_smul] using norm_add_le u (σ • z)
    have h3 := mul_le_mul_of_nonneg_left h2 hL0
    have h4 := norm_nonneg z
    have h5 : 0 ≤ (|h 0| + L * ‖u‖) * (2 * ‖z‖ + ‖z‖ ^ 2) + L * |σ| * (1 + ‖z‖ + ‖z‖ ^ 2) := by
      positivity
    rw [Real.norm_eq_abs]
    nlinarith
  · have h1 : HasFDerivAt (fun x : E => x + σ • z) (ContinuousLinearMap.id ℝ E) x :=
      (hasFDerivAt_id x).add_const _
    exact ((hh.differentiable one_ne_zero (x + σ • z)).hasFDerivAt.comp x h1).congr_fderiv
      (ContinuousLinearMap.comp_id _)

private lemma gs_contDiff {h : E → ℝ} (hh : ContDiff ℝ 1 h) {L : ℝ}
    (hL : ∀ x, ‖fderiv ℝ h x‖ ≤ L) (σ : ℝ) : ContDiff ℝ 1 (gs σ h) := by
  have hc' : Continuous (fderiv ℝ h) := hh.continuous_fderiv one_ne_zero
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun u => (gs_hasFDerivAt hh hL σ u).differentiableAt, ?_⟩
  rw [show fderiv ℝ (gs σ h) = fun u => ∫ z, fderiv ℝ h (u + σ • z) ∂γ from
    funext fun u => (gs_hasFDerivAt hh hL σ u).fderiv]
  exact continuous_of_dominated (bound := fun _ => L)
    (fun u => (by fun_prop : Continuous _).aestronglyMeasurable)
    (fun u => ae_of_all _ fun z => hL _) (integrable_const L)
    (ae_of_all _ fun z => by fun_prop)

/-! ### Sharp gradient decay along the chain -/

/-- The mean of `|b + Z|` for a centered Gaussian variable `Z` of variance `v`. -/
private noncomputable def absMean (v : ℝ≥0) (b : ℝ) : ℝ := ∫ r, |b + r| ∂gaussianReal 0 v

private lemma integrable_abs_add (v : ℝ≥0) (b : ℝ) :
    Integrable (fun r => |b + r|) (gaussianReal 0 v) := by
  have h : Integrable (fun r : ℝ => r) (gaussianReal 0 v) := IsGaussian.integrable_id
  exact ((integrable_const b).add h).abs

private lemma absMean_conv (v w : ℝ≥0) (b : ℝ) :
    ∫ r, absMean v (b + r) ∂gaussianReal 0 w = absMean (w + v) b := by
  have h : (gaussianReal 0 w) ∗ (gaussianReal 0 v) = gaussianReal 0 (w + v) := by
    simpa using gaussianReal_conv_gaussianReal (m₁ := 0) (m₂ := 0) (v₁ := w) (v₂ := v)
  unfold absMean
  rw [← h, integral_conv (by rw [h]; exact integrable_abs_add _ _)]
  simp only [add_assoc]

private lemma abs_le_absMean (v : ℝ≥0) (b : ℝ) : |b| ≤ absMean v b := by
  have h : Integrable (fun r : ℝ => r) (gaussianReal 0 v) := IsGaussian.integrable_id
  have h1 : ∫ r, (b + r) ∂gaussianReal 0 v = b := by
    rw [integral_add (integrable_const _) h]
    simp
  calc |b| = |∫ r, (b + r) ∂gaussianReal 0 v| := by rw [h1]
    _ ≤ _ := abs_integral_le_integral_abs

private lemma absMean_nonneg (v : ℝ≥0) (b : ℝ) : 0 ≤ absMean v b :=
  integral_nonneg fun _ => abs_nonneg _

private lemma absMean_le_add (v : ℝ≥0) (b r : ℝ) : absMean v (b + r) ≤ absMean v b + |r| := by
  unfold absMean
  have h : ∫ x, (|b + x| + |r|) ∂gaussianReal 0 v = (∫ x, |b + x| ∂gaussianReal 0 v) + |r| := by
    rw [integral_add (integrable_abs_add v b) (integrable_const _)]
    simp
  rw [← h]
  refine integral_mono (integrable_abs_add _ _) ((integrable_abs_add v b).add
    (integrable_const _)) fun x => ?_
  have : b + r + x = (b + x) + r := by ring
  simp only [this]
  exact abs_add_le _ _

private lemma absMean_continuous (v : ℝ≥0) : Continuous (absMean v) := by
  refine LipschitzWith.continuous (K := 1) (LipschitzWith.of_le_add fun x y => ?_)
  have := absMean_le_add v y (x - y)
  rwa [add_sub_cancel, ← Real.dist_eq] at this

private lemma integrable_absMean (v w : ℝ≥0) (b : ℝ) :
    Integrable (fun r => absMean v (b + r)) (gaussianReal 0 w) := by
  have h : Integrable (fun r : ℝ => absMean v b + |r|) (gaussianReal 0 w) :=
    (integrable_const _).add (by simpa using integrable_abs_add w 0)
  refine h.mono' ((absMean_continuous v).comp (by fun_prop)).aestronglyMeasurable
    (ae_of_all _ fun r => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (absMean_nonneg _ _)]
  exact absMean_le_add _ _ _

private lemma absMean_mono {v w : ℝ≥0} (h : v ≤ w) (b : ℝ) : absMean v b ≤ absMean w b := by
  obtain ⟨u, rfl⟩ := le_iff_exists_add.mp h
  rw [← absMean_conv]
  exact integral_mono (integrable_abs_add _ _) (integrable_absMean _ _ _)
    fun r => abs_le_absMean u _

private lemma map_inner (v : E) :
    (γ).map (fun z : E => ⟪z, v⟫) = gaussianReal 0 (‖v‖₊ ^ 2) := by
  have h : (fun z : E => ⟪z, v⟫) = innerSL ℝ v := by
    ext z
    simp [real_inner_comm]
  rw [h, IsGaussian.map_eq_gaussianReal, integral_strongDual_stdGaussian,
    variance_dual_stdGaussian]
  congr 1
  apply NNReal.eq
  simp

/-- One step of the chain: move by `T`, then add Gaussian noise. -/
private noncomputable def stp (σ : ℝ) (T : E → E) (h : E → ℝ) (y : E) : ℝ := gs σ h (T y)

private lemma stp_hasFDerivAt {σ : ℝ} {T : E → E} (hT : ContDiff ℝ 1 T) {h : E → ℝ}
    (hh : ContDiff ℝ 1 h) {L : ℝ} (hL : ∀ x, ‖fderiv ℝ h x‖ ≤ L) (y : E) :
    HasFDerivAt (stp σ T h) ((∫ z, fderiv ℝ h (T y + σ • z) ∂γ).comp (fderiv ℝ T y)) y :=
  (gs_hasFDerivAt hh hL σ (T y)).comp y (hT.differentiable one_ne_zero y).hasFDerivAt

private lemma stp_contDiff {σ : ℝ} {T : E → E} (hT : ContDiff ℝ 1 T) {h : E → ℝ}
    (hh : ContDiff ℝ 1 h) {L : ℝ} (hL : ∀ x, ‖fderiv ℝ h x‖ ≤ L) :
    ContDiff ℝ 1 (stp σ T h) := (gs_contDiff hh hL σ).comp hT

private lemma stp_fderiv_le {σ : ℝ} {T : E → E} (hT : ContDiff ℝ 1 T)
    (hT1 : ∀ y, ‖fderiv ℝ T y‖ ≤ 1) {h : E → ℝ}
    (hh : ContDiff ℝ 1 h) {L : ℝ} (hL : ∀ x, ‖fderiv ℝ h x‖ ≤ L) (y : E) :
    ‖fderiv ℝ (stp σ T h) y‖ ≤ L := by
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL 0)
  rw [(stp_hasFDerivAt hT hh hL y).fderiv]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  have h1 : ‖∫ z, fderiv ℝ h (T y + σ • z) ∂γ‖ ≤ L := by
    simpa using norm_integral_le_of_norm_le_const (μ := γ)
      (ae_of_all _ fun z => hL (T y + σ • z))
  exact (mul_le_mul h1 (hT1 y) (norm_nonneg _) hL0).trans_eq (mul_one L)

private lemma stp_abs_le {σ : ℝ} {T : E → E} {h : E → ℝ} {M : ℝ} (hM : ∀ x, |h x| ≤ M) (y : E) :
    |stp σ T h y| ≤ M := by
  have := norm_integral_le_of_norm_le_const (μ := γ) (f := fun z => h (T y + σ • z))
    (ae_of_all _ fun z => hM (T y + σ • z))
  simpa [stp, gs] using this

private lemma fderiv_shift {h : E → ℝ} (hh : ContDiff ℝ 1 h) (σ : ℝ) (u z : E) :
    fderiv ℝ (fun z => h (u + σ • z)) z = σ • fderiv ℝ h (u + σ • z) := by
  have h1 : HasFDerivAt (fun z : E => u + σ • z) (σ • ContinuousLinearMap.id ℝ E) z :=
    ((hasFDerivAt_id z).const_smul σ).const_add u
  have h2 : HasFDerivAt (fun z => h (u + σ • z))
      ((fderiv ℝ h (u + σ • z)).comp (σ • ContinuousLinearMap.id ℝ E)) z :=
    (hh.differentiable one_ne_zero _).hasFDerivAt.comp z h1
  rw [h2.fderiv]
  ext w
  simp

/-- The score form of the gradient of one step. -/
private lemma stp_score {σ : ℝ} {T : E → E} (hT : ContDiff ℝ 1 T) {h : E → ℝ}
    (hh : ContDiff ℝ 1 h) {L : ℝ} (hL : ∀ x, ‖fderiv ℝ h x‖ ≤ L) (y w : E) :
    σ * fderiv ℝ (stp σ T h) y w =
      ∫ z, h (T y + σ • z) * ⟪z, fderiv ℝ T y w⟫ ∂γ := by
  have hc' : Continuous (fderiv ℝ h) := hh.continuous_fderiv one_ne_zero
  rw [stein (f := fun z => h (T y + σ • z)) (hh.comp (by fun_prop)) (L := |σ| * L)
    (fun z => by
      rw [fderiv_shift hh, norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hL _) (abs_nonneg _)),
    (stp_hasFDerivAt hT hh hL y).fderiv, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.integral_apply]
  · rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp [fderiv_shift hh]
  · exact (integrable_const L).mono' (by fun_prop : Continuous _).aestronglyMeasurable
      (ae_of_all _ fun z => hL _)

private lemma stp_deriv_apply {σ : ℝ} {T : E → E} (hT : ContDiff ℝ 1 T) {h : E → ℝ}
    (hh : ContDiff ℝ 1 h) {L : ℝ} (hL : ∀ x, ‖fderiv ℝ h x‖ ≤ L) (y w : E) :
    fderiv ℝ (stp σ T h) y w = ∫ z, fderiv ℝ h (T y + σ • z) (fderiv ℝ T y w) ∂γ := by
  have hc' : Continuous (fderiv ℝ h) := hh.continuous_fderiv one_ne_zero
  rw [(stp_hasFDerivAt hT hh hL y).fderiv, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.integral_apply]
  exact (integrable_const L).mono' (by fun_prop : Continuous _).aestronglyMeasurable
    (ae_of_all _ fun z => hL _)

private lemma iter_props {σ : ℝ} {T : E → E} (hT : ContDiff ℝ 1 T)
    (hT1 : ∀ y, ‖fderiv ℝ T y‖ ≤ 1) {g : E → ℝ} (hg : ContDiff ℝ 1 g) {L : ℝ}
    (hL : ∀ x, ‖fderiv ℝ g x‖ ≤ L) (hg1 : ∀ x, |g x| ≤ 1) (k : ℕ) :
    ContDiff ℝ 1 ((stp σ T)^[k] g) ∧ (∀ x, ‖fderiv ℝ ((stp σ T)^[k] g) x‖ ≤ L) ∧
      ∀ x, |(stp σ T)^[k] g x| ≤ 1 := by
  induction k with
  | zero => exact ⟨hg, hL, hg1⟩
  | succ k ih =>
    simp only [Function.iterate_succ_apply']
    exact ⟨stp_contDiff hT ih.1 ih.2.1, stp_fderiv_le hT hT1 ih.1 ih.2.1, stp_abs_le ih.2.2⟩

private lemma bismut {σ : ℝ} {T : E → E} (hT : ContDiff ℝ 1 T)
    (hT1 : ∀ y, ‖fderiv ℝ T y‖ ≤ 1) {g : E → ℝ} (hg : ContDiff ℝ 1 g) {L : ℝ}
    (hL : ∀ x, ‖fderiv ℝ g x‖ ≤ L) (hg1 : ∀ x, |g x| ≤ 1) (k : ℕ) :
    ∀ (b : ℝ) (y w : E), ‖w‖ ≤ 1 → |b * (stp σ T)^[k] g y +
      k * σ * fderiv ℝ ((stp σ T)^[k] g) y w| ≤ absMean k b := by
  induction k with
  | zero =>
    intro b y w _
    refine le_trans ?_ (abs_le_absMean _ _)
    simp only [Function.iterate_zero, id, Nat.cast_zero, zero_mul, add_zero, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (hg1 y)
  | succ k ih =>
    intro b y w hw
    obtain ⟨h1, h2, h3⟩ := iter_props (σ := σ) hT hT1 hg hL hg1 k
    simp only [Function.iterate_succ_apply']
    set h := (stp σ T)^[k] g with hh
    set w' := fderiv ℝ T y w with hw'
    have hw1 : ‖w'‖ ≤ 1 := ((fderiv ℝ T y).le_of_opNorm_le (hT1 y) w).trans (by simpa using hw)
    have hc := h1.continuous
    have hc' : Continuous (fderiv ℝ h) := h1.continuous_fderiv one_ne_zero
    have hi1 : Integrable (fun z => h (T y + σ • z)) γ :=
      (integrable_const (1 : ℝ)).mono' (by fun_prop : Continuous _).aestronglyMeasurable
        (ae_of_all _ fun z => h3 _)
    have hi3 : Integrable (fun z => fderiv ℝ h (T y + σ • z) w') γ :=
      (integrable_const L).mono' (by fun_prop : Continuous _).aestronglyMeasurable
        (ae_of_all _ fun z => ((fderiv ℝ h _).le_of_opNorm_le (h2 _) w').trans
          (mul_le_of_le_one_right ((norm_nonneg _).trans (h2 0)) hw1))
    have hi2 : Integrable (fun z => h (T y + σ • z) * ⟪z, w'⟫) γ := by
      refine integrable_growth (by fun_prop) 1 fun z => ?_
      rw [norm_mul, one_mul]
      have h4 : ‖⟪z, w'⟫‖ ≤ ‖z‖ := (norm_inner_le_norm z w').trans
        (mul_le_of_le_one_right (norm_nonneg _) hw1)
      have h5 : ‖h (T y + σ • z)‖ ≤ 1 := h3 _
      have := norm_nonneg z
      have := norm_nonneg ⟪z, w'⟫
      nlinarith [norm_nonneg (h (T y + σ • z))]
    have he : b * stp σ T h y + ((k + 1 : ℕ) : ℝ) * σ * fderiv ℝ (stp σ T h) y w =
        ∫ z, ((b + ⟪z, w'⟫) * h (T y + σ • z) + k * σ * fderiv ℝ h (T y + σ • z) w') ∂γ := by
      have h4 := stp_score (σ := σ) hT h1 h2 y w
      have h5 := stp_deriv_apply (σ := σ) hT h1 h2 y w
      have h6 : (fun z => (b + ⟪z, w'⟫) * h (T y + σ • z) +
          k * σ * fderiv ℝ h (T y + σ • z) w') = fun z => b * h (T y + σ • z) +
          h (T y + σ • z) * ⟪z, w'⟫ + k * σ * fderiv ℝ h (T y + σ • z) w' := by
        funext z; ring
      have h7 : Integrable (fun z => b * h (T y + σ • z) + h (T y + σ • z) * ⟪z, w'⟫) γ :=
        (hi1.const_mul b).add hi2
      rw [h6, integral_add h7 (hi3.const_mul _),
        integral_add (hi1.const_mul b) hi2, integral_const_mul, integral_const_mul, ← h4, ← h5]
      simp only [stp, gs]
      push_cast
      ring
    rw [he, ← Real.norm_eq_abs]
    have hmap := map_inner w'
    have hms : AEMeasurable (fun z : E => ⟪z, w'⟫) γ := by fun_prop
    have hJ : ∫ z, absMean k (b + ⟪z, w'⟫) ∂γ = absMean (‖w'‖₊ ^ 2 + k) b := by
      rw [← absMean_conv, ← hmap, integral_map hms]
      exact ((absMean_continuous _).comp (by fun_prop)).aestronglyMeasurable
    have hJi : Integrable (fun z : E => absMean k (b + ⟪z, w'⟫)) γ := by
      have := integrable_absMean k (‖w'‖₊ ^ 2) b
      rw [← hmap] at this
      exact this.comp_aemeasurable hms
    refine (norm_integral_le_of_norm_le hJi (ae_of_all _ fun z => ih _ _ _ hw1)).trans ?_
    rw [hJ]
    refine absMean_mono ?_ b
    push_cast
    rw [add_comm]
    refine add_le_add_right ?_ _
    exact pow_le_one₀ zero_le (by exact_mod_cast hw1)

/-- The gradient after one step is controlled by the conditional variance. -/
private lemma stp_bessel {σ : ℝ} {T : E → E} (hT : ContDiff ℝ 1 T)
    (hT1 : ∀ y, ‖fderiv ℝ T y‖ ≤ 1) {h : E → ℝ}
    (hh : ContDiff ℝ 1 h) {L : ℝ} (hL : ∀ x, ‖fderiv ℝ h x‖ ≤ L) (hM : ∀ x, |h x| ≤ 1) (y : E) :
    σ ^ 2 * ‖fderiv ℝ (stp σ T h) y‖ ^ 2 ≤ stp σ T (fun x => h x ^ 2) y - stp σ T h y ^ 2 := by
  have hc := hh.continuous
  set V := stp σ T (fun x => h x ^ 2) y - stp σ T h y ^ 2 with hV
  have hi1 : Integrable (fun z => h (T y + σ • z)) γ :=
    (integrable_const (1 : ℝ)).mono' (by fun_prop : Continuous _).aestronglyMeasurable
      (ae_of_all _ fun z => hM _)
  have hi2 : Integrable (fun z => h (T y + σ • z) ^ 2) γ :=
    (integrable_const (1 : ℝ)).mono' (by fun_prop : Continuous _).aestronglyMeasurable
      (ae_of_all _ fun z => by
        rw [norm_pow]
        exact pow_le_one₀ (norm_nonneg _) (hM _))
  have hin (v : E) : Integrable (fun z : E => ⟪z, v⟫) γ := by
    refine integrable_growth (by fun_prop) ‖v‖ fun z => ?_
    have := norm_inner_le_norm (𝕜 := ℝ) z v
    have := norm_nonneg z
    have := norm_nonneg v
    nlinarith [mul_nonneg ‹0 ≤ ‖v‖› (by positivity : 0 ≤ 1 + ‖z‖ + ‖z‖ ^ 2)]
  have hin2 (v : E) : Integrable (fun z : E => ⟪z, v⟫ ^ 2) γ := by
    refine integrable_growth (by fun_prop) (‖v‖ ^ 2) fun z => ?_
    rw [norm_pow]
    have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm (𝕜 := ℝ) z v) 2
    have h2 := norm_nonneg z
    have : ‖z‖ ^ 2 ≤ (1 + ‖z‖) ^ 2 := pow_le_pow_left₀ h2 (by linarith) 2
    nlinarith [mul_le_mul_of_nonneg_left this (sq_nonneg ‖v‖)]
  have hiM (v : E) : Integrable (fun z => h (T y + σ • z) * ⟪z, v⟫) γ :=
    (hin v).norm.mono' (by fun_prop : Continuous _).aestronglyMeasurable
      (ae_of_all _ fun z => by
        rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (hM _))
  have hm0 (v : E) : ∫ z : E, ⟪z, v⟫ ∂γ = 0 := by
    have h1 := stein (n := n) (f := fun _ => (1 : ℝ)) contDiff_const (L := 0) (by simp) v
    simpa using h1
  have hm2 (v : E) : ∫ z : E, ⟪z, v⟫ ^ 2 ∂γ = ‖v‖ ^ 2 := by
    have hfd (z : E) : fderiv ℝ (fun z : E => ⟪z, v⟫) z = innerSL ℝ v := by
      have : (fun z : E => ⟪z, v⟫) = innerSL ℝ v := by ext z; simp [real_inner_comm]
      rw [this, ContinuousLinearMap.fderiv]
    have h1 := stein (n := n) (f := fun z => ⟪z, v⟫) (contDiff_id.inner ℝ contDiff_const) (L := ‖v‖)
      (fun z => by rw [hfd]; simp) v
    simp only [hfd] at h1
    simpa [sq] using h1
  have key (w : E) (hw : ‖w‖ ≤ 1) : (σ * fderiv ℝ (stp σ T h) y w) ^ 2 ≤ V := by
    rw [stp_score hT hh hL]
    set w' := fderiv ℝ T y w with hw'
    have hw1 : ‖w'‖ ≤ 1 := ((fderiv ℝ T y).le_of_opNorm_le (hT1 y) w).trans (by simpa using hw)
    set A := ∫ z, h (T y + σ • z) * ⟪z, w'⟫ ∂γ with hA
    set e := stp σ T h y with he
    have h1 : 0 ≤ ∫ z, (h (T y + σ • z) - e - A * ⟪z, w'⟫) ^ 2 ∂γ :=
      integral_nonneg fun _ => sq_nonneg _
    have h2 : (fun z => (h (T y + σ • z) - e - A * ⟪z, w'⟫) ^ 2) = fun z =>
        h (T y + σ • z) ^ 2 - 2 * e * h (T y + σ • z) + e ^ 2 -
        2 * A * (h (T y + σ • z) * ⟪z, w'⟫) + 2 * e * A * ⟪z, w'⟫ + A ^ 2 * ⟪z, w'⟫ ^ 2 := by
      funext z; ring
    have i1 := hi1.const_mul (2 * e)
    have i0 : Integrable (fun z => h (T y + σ • z) ^ 2 - 2 * e * h (T y + σ • z)) γ := hi2.sub i1
    have i2 : Integrable (fun z => h (T y + σ • z) ^ 2 - 2 * e * h (T y + σ • z) + e ^ 2) γ :=
      i0.add (integrable_const (e ^ 2))
    have i3 : Integrable (fun z => h (T y + σ • z) ^ 2 - 2 * e * h (T y + σ • z) + e ^ 2 -
        2 * A * (h (T y + σ • z) * ⟪z, w'⟫)) γ := i2.sub ((hiM w').const_mul (2 * A))
    have i4 : Integrable (fun z => h (T y + σ • z) ^ 2 - 2 * e * h (T y + σ • z) + e ^ 2 -
        2 * A * (h (T y + σ • z) * ⟪z, w'⟫) + 2 * e * A * ⟪z, w'⟫) γ :=
      i3.add ((hin w').const_mul (2 * e * A))
    have h3 : ∫ z, (h (T y + σ • z) - e - A * ⟪z, w'⟫) ^ 2 ∂γ =
        V - 2 * A ^ 2 + A ^ 2 * ‖w'‖ ^ 2 := by
      rw [h2, integral_add i4 ((hin2 w').const_mul _), integral_add i3 ((hin w').const_mul _),
        integral_sub i2 ((hiM w').const_mul _), integral_add i0 (integrable_const _),
        integral_sub hi2 i1]
      simp only [integral_const_mul, hm0, hm2, integral_const, probReal_univ, one_smul]
      rw [← hA, show ∫ z, h (T y + σ • z) ∂γ = e from rfl,
        show ∫ z, h (T y + σ • z) ^ 2 ∂γ = stp σ T (fun x => h x ^ 2) y from rfl, hV]
      ring
    rw [h3] at h1
    have h4 : ‖w'‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hw1
    nlinarith [mul_le_mul_of_nonneg_left h4 (sq_nonneg A)]
  have hV0 : 0 ≤ V := (sq_nonneg _).trans (key 0 (by simp))
  have h5 : ‖σ • fderiv ℝ (stp σ T h) y‖ ≤ √V := by
    refine ContinuousLinearMap.opNorm_le_of_unit_norm (sqrt_nonneg _) fun w hw => ?_
    refine abs_le_sqrt ?_
    simpa using key w hw.le
  have h6 := pow_le_pow_left₀ (norm_nonneg _) h5 2
  rwa [sq_sqrt hV0, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] at h6

private lemma absMean_zero (k : ℕ) : absMean k 0 = √k * √(2 / π) := by
  have h : (gaussianReal 0 1).map (√k * ·) = gaussianReal 0 k := by
    rw [gaussianReal_map_const_mul]
    congr 1
    · simp
    · apply NNReal.eq
      simp
  unfold absMean
  rw [← h, integral_map (by fun_prop) (by fun_prop)]
  simp only [zero_add, abs_mul, integral_const_mul, Martingale.integral_abs_gaussianReal,
    abs_of_nonneg (sqrt_nonneg _)]

private lemma iter_decay {σ : ℝ} (hσ : 0 < σ) {T : E → E} (hT : ContDiff ℝ 1 T)
    (hT1 : ∀ y, ‖fderiv ℝ T y‖ ≤ 1) {g : E → ℝ} (hg : ContDiff ℝ 1 g) {L : ℝ}
    (hL : ∀ x, ‖fderiv ℝ g x‖ ≤ L) (hg1 : ∀ x, |g x| ≤ 1) {k : ℕ} (hk : 0 < k) (y : E) :
    ‖fderiv ℝ ((stp σ T)^[k] g) y‖ ≤ √(2 / π) / σ / √k := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  refine ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity) fun w hw => ?_
  have h1 := bismut (σ := σ) hT hT1 hg hL hg1 k 0 y w hw.le
  rw [zero_mul, zero_add, absMean_zero, abs_mul, abs_of_pos (by positivity)] at h1
  rw [Real.norm_eq_abs, div_div, le_div_iff₀ (by positivity)]
  have h2 : √(k : ℝ) * √k = k := mul_self_sqrt hk'.le
  have h3 : 0 < √(k : ℝ) := by positivity
  refine le_of_mul_le_mul_left ?_ h3
  calc √k * (|fderiv ℝ ((stp σ T)^[k] g) y w| * (σ * √k)) =
        (√k * √k) * σ * |fderiv ℝ ((stp σ T)^[k] g) y w| := by ring
    _ ≤ _ := by rw [h2]; exact h1

private lemma sum_inv_sqrt (N : ℕ) : ∑ k ∈ Finset.range N, 1 / √((k + 1 : ℕ) : ℝ) ≤ 2 * √N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ]
    have h1 : 0 < √((N + 1 : ℕ) : ℝ) := by positivity
    have h2 : √((N + 1 : ℕ) : ℝ) ^ 2 = N + 1 := by rw [sq_sqrt (by positivity)]; push_cast; ring
    have h3 : √(N : ℝ) ^ 2 = N := sq_sqrt (by positivity)
    have h4 : 1 / √((N + 1 : ℕ) : ℝ) ≤ 2 * √((N + 1 : ℕ) : ℝ) - 2 * √(N : ℝ) := by
      rw [div_le_iff₀ h1]
      nlinarith [sq_nonneg (√((N + 1 : ℕ) : ℝ) - √(N : ℝ))]
    linarith

/-- Second moment minus squared first moment under `ν` (equals variance when `ν` is a probability
measure and `h` is square-integrable). -/
private noncomputable def vr (ν : Measure E) (h : E → ℝ) : ℝ :=
  (∫ x, h x ^ 2 ∂ν) - (∫ x, h x ∂ν) ^ 2

private lemma integrable_bdd {ν : Measure E} [IsProbabilityMeasure ν] {h : E → ℝ} {M : ℝ}
    (hc : Continuous h) (hM : ∀ x, |h x| ≤ M) : Integrable h ν :=
  (integrable_const M).mono' hc.aestronglyMeasurable (ae_of_all _ hM)

private lemma vr_eq {ν : Measure E} [IsProbabilityMeasure ν] {h : E → ℝ}
    (hc : Continuous h) (hM : ∀ x, |h x| ≤ 1) :
    ∫ x, (h x - ∫ y, h y ∂ν) ^ 2 ∂ν = vr ν h := by
  set m := ∫ y, h y ∂ν with hm
  have i1 := integrable_bdd (ν := ν) hc hM
  have i2 : Integrable (fun x => h x ^ 2) ν := integrable_bdd (M := 1) (by fun_prop) fun x => by
    rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (hM x)
  have i3 : Integrable (fun x => h x ^ 2 - 2 * m * h x) ν := i2.sub (i1.const_mul _)
  have : (fun x => (h x - m) ^ 2) = fun x => h x ^ 2 - 2 * m * h x + m ^ 2 := by
    funext x; ring
  rw [this, integral_add i3 (integrable_const _), integral_sub i2 (i1.const_mul _),
    integral_const_mul, vr, ← hm]
  simp
  ring

private lemma vr_nonneg {ν : Measure E} [IsProbabilityMeasure ν] {h : E → ℝ} {M : ℝ}
    (hc : Continuous h) (hM : ∀ x, |h x| ≤ M) : 0 ≤ vr ν h := by
  have i1 := integrable_bdd (ν := ν) hc hM
  have h1 := ConvexOn.map_integral_le (μ := ν) (g := fun x : ℝ => x ^ 2) (s := univ)
    (Even.convexOn_pow even_two) (by fun_prop) isClosed_univ (ae_of_all _ fun x => mem_univ (h x))
    i1 (integrable_bdd (M := M ^ 2) (by fun_prop) fun x => by
      simp only [Function.comp_apply, abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hM x) 2)
  exact sub_nonneg.mpr h1

/-- Covariance is controlled by the two variances. -/
private lemma cov_sq_le {ν : Measure E} [IsProbabilityMeasure ν] {g h : E → ℝ}
    (hg : Continuous g) (hg1 : ∀ x, |g x| ≤ 1) (hh : Continuous h) (hh1 : ∀ x, |h x| ≤ 1) :
    ((∫ x, g x * h x ∂ν) - (∫ x, g x ∂ν) * ∫ x, h x ∂ν) ^ 2 ≤ vr ν g * vr ν h := by
  have i1 := integrable_bdd (ν := ν) hg hg1
  have i2 := integrable_bdd (ν := ν) hh hh1
  have i11 : Integrable (fun x => g x ^ 2) ν := integrable_bdd (M := 1) (by fun_prop) fun x => by
    rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (hg1 x)
  have i22 : Integrable (fun x => h x ^ 2) ν := integrable_bdd (M := 1) (by fun_prop) fun x => by
    rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (hh1 x)
  have i12 : Integrable (fun x => g x * h x) ν := integrable_bdd (M := 1) (by fun_prop) fun x => by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hg1 x)).trans (hh1 x)
  set a := ∫ x, g x ∂ν with ha
  set b := ∫ x, h x ∂ν with hb
  set c := (∫ x, g x * h x ∂ν) - a * b with hc
  have key (r : ℝ) : 0 ≤ vr ν g * (r * r) + (-2 * c) * r + vr ν h := by
    have h1 : 0 ≤ ∫ x, (r * (g x - a) - (h x - b)) ^ 2 ∂ν := integral_nonneg fun _ => sq_nonneg _
    have e1 : (fun x => (r * (g x - a) - (h x - b)) ^ 2) = fun x => r ^ 2 * g x ^ 2 + h x ^ 2 -
        2 * r * (g x * h x) + (-2 * r * (r * a - b)) * g x + 2 * (r * a - b) * h x +
        (r * a - b) ^ 2 := by funext x; ring
    have j1 : Integrable (fun x => r ^ 2 * g x ^ 2 + h x ^ 2) ν := (i11.const_mul _).add i22
    have j2 : Integrable (fun x => r ^ 2 * g x ^ 2 + h x ^ 2 - 2 * r * (g x * h x)) ν :=
      j1.sub (i12.const_mul _)
    have j3 : Integrable (fun x => r ^ 2 * g x ^ 2 + h x ^ 2 - 2 * r * (g x * h x) +
        (-2 * r * (r * a - b)) * g x) ν := j2.add (i1.const_mul _)
    have j4 : Integrable (fun x => r ^ 2 * g x ^ 2 + h x ^ 2 - 2 * r * (g x * h x) +
        (-2 * r * (r * a - b)) * g x + 2 * (r * a - b) * h x) ν := j3.add (i2.const_mul _)
    rw [e1, integral_add j4 (integrable_const _), integral_add j3 (i2.const_mul _),
      integral_add j2 (i1.const_mul _), integral_sub j1 (i12.const_mul _),
      integral_add (i11.const_mul _) i22] at h1
    simp only [integral_const_mul, integral_const, probReal_univ, one_smul, ← ha, ← hb] at h1
    simp only [vr, ← ha, ← hb, hc]
    linarith
  have h2 := discrim_le_zero key
  unfold discrim at h2
  nlinarith

/-- Abstract form of the chain argument. -/
private lemma chain_bound {ν : Measure E} [IsProbabilityMeasure ν] {σ a δ C e e' L : ℝ}
    (hσ : 0 < σ) (ha : 0 ≤ a) (hδ : 0 ≤ δ) (hC : 0 < C) (he : 0 ≤ e) (he' : 0 ≤ e')
    {T : E → E} (hT : ContDiff ℝ 1 T) (hT1 : ∀ y, ‖fderiv ℝ T y‖ ≤ 1)
    (hR : ∀ f h : E → ℝ, ContDiff ℝ 1 f → ContDiff ℝ 1 h → (∀ x, |f x| ≤ 1) → (∀ x, |h x| ≤ 1) →
      (∀ x, ‖fderiv ℝ f x‖ ≤ 2 * L) → (∀ x, ‖fderiv ℝ h x‖ ≤ 2 * L) → ∀ l : ℝ,
      (∀ x, ‖fderiv ℝ h x‖ ≤ l) → (∫ x, f x * h x ∂ν) - ∫ x, f x * stp σ T h x ∂ν ≤
        a * δ * l * (∫ x, ‖fderiv ℝ f x‖ ∂ν) + e)
    (hP : ∀ h : E → ℝ, ContDiff ℝ 1 h → (∀ x, |h x| ≤ 1) → (∀ x, ‖fderiv ℝ h x‖ ≤ L) →
      vr ν h ≤ C * (∫ x, ‖fderiv ℝ h x‖ ^ 2 ∂ν) + e')
    {g : E → ℝ} (hg : ContDiff ℝ 1 g) (hL : ∀ x, ‖fderiv ℝ g x‖ ≤ L) (hg1 : ∀ x, |g x| ≤ 1)
    (N : ℕ) :
    vr ν g - √(vr ν g * ((C / (C + σ ^ 2)) ^ N * vr ν g + 3 * e * N + e')) ≤
      a * δ * (L + √(2 / π) / σ * (2 * √N)) * (∫ x, ‖fderiv ℝ g x‖ ∂ν) + 2 * N * e := by
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL 0)
  let h (k : ℕ) := (stp σ T)^[k] g
  have hs (k : ℕ) : h (k + 1) = stp σ T (h k) := Function.iterate_succ_apply' _ _ _
  have hp (k : ℕ) := iter_props (σ := σ) hT hT1 hg hL hg1 k
  have hcst (c : ℝ) (hc : |c| ≤ 1) (u : E → ℝ) (hu : ContDiff ℝ 1 u) (hu1 : ∀ x, |u x| ≤ 1)
      (hu2 : ∀ x, ‖fderiv ℝ u x‖ ≤ 2 * L) : c * (∫ x, u x ∂ν) - c * ∫ x, stp σ T u x ∂ν ≤ e := by
    have := hR (fun _ => c) u contDiff_const hu (fun _ => hc) hu1 (by simp [hL0]) hu2 _ hu2
    simpa [integral_const_mul] using this
  have hmean (k : ℕ) : |(∫ x, h (k + 1) x ∂ν) - ∫ x, h k x ∂ν| ≤ e := by
    have h1 := hcst 1 (by simp) (h k) (hp k).1 (hp k).2.2
      fun x => ((hp k).2.1 x).trans (by linarith)
    have h2 := hcst (-1) (by simp) (h k) (hp k).1 (hp k).2.2
      fun x => ((hp k).2.1 x).trans (by linarith)
    rw [hs, abs_le]
    constructor <;> linarith
  have hm1 (k : ℕ) : |∫ x, h k x ∂ν| ≤ 1 := by
    have h1 : ∀ x, ‖h k x‖ ≤ 1 := (hp k).2.2
    simpa using norm_integral_le_of_norm_le_const (μ := ν) (ae_of_all _ h1)
  have hstep (k : ℕ) : vr ν (h (k + 1)) ≤
      C / (C + σ ^ 2) * (vr ν (h k) + 3 * e) + (1 - C / (C + σ ^ 2)) * e' := by
    have hc := (hp k).1.continuous
    have hsq : ContDiff ℝ 1 (fun x => h k x ^ 2) := (hp k).1.pow 2
    have hsq1 (x : E) : |h k x ^ 2| ≤ 1 := by
      rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) ((hp k).2.2 x)
    have hsqd (x : E) : ‖fderiv ℝ (fun x => h k x ^ 2) x‖ ≤ 2 * L := by
      rw [(((hp k).1.differentiable one_ne_zero x).hasFDerivAt.pow 2).fderiv]
      simp only [Nat.add_one_sub_one, pow_one, norm_smul, Real.norm_eq_abs]
      have h1 := (hp k).2.2 x
      have h2 := (hp k).2.1 x
      rw [nsmul_eq_mul, abs_mul]
      norm_num
      change 2 * |h k x| * ‖fderiv ℝ (h k) x‖ ≤ 2 * L
      nlinarith [norm_nonneg (fderiv ℝ (h k) x), abs_nonneg (h k x)]
    have h1 := hcst (-1) (by simp) _ hsq hsq1 hsqd
    have h2 := hP (h (k + 1)) (hp (k + 1)).1 (hp (k + 1)).2.2 (hp (k + 1)).2.1
    have hcs : Continuous (stp σ T fun x => h k x ^ 2) := (stp_contDiff hT hsq hsqd).continuous
    have hcs' := (hp (k + 1)).1.continuous
    have i1 : Integrable (stp σ T fun x => h k x ^ 2) ν := integrable_bdd hcs (stp_abs_le hsq1)
    have i2 : Integrable (fun x => h (k + 1) x ^ 2) ν :=
      integrable_bdd (M := 1) (by fun_prop) fun x => by
        rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) ((hp (k + 1)).2.2 x)
    have hcd : Continuous (fderiv ℝ (h (k + 1))) := (hp (k + 1)).1.continuous_fderiv one_ne_zero
    have i3 : Integrable (fun x => ‖fderiv ℝ (h (k + 1)) x‖ ^ 2) ν :=
      integrable_bdd (M := L ^ 2) (by fun_prop) fun x => by
        rw [abs_pow, abs_norm]
        exact pow_le_pow_left₀ (norm_nonneg _) ((hp (k + 1)).2.1 x) 2
    have h3 : σ ^ 2 * ∫ x, ‖fderiv ℝ (h (k + 1)) x‖ ^ 2 ∂ν ≤
        (∫ x, stp σ T (fun x => h k x ^ 2) x ∂ν) - ∫ x, h (k + 1) x ^ 2 ∂ν := by
      rw [← integral_const_mul, ← integral_sub i1 i2]
      refine integral_mono (i3.const_mul _) (i1.sub i2) fun x => ?_
      have := stp_bessel (σ := σ) hT hT1 (hp k).1 (hp k).2.1 (hp k).2.2 x
      rw [← hs] at this
      exact this
    have h4 := hmean k
    have h5 := hm1 k
    have h6 := hm1 (k + 1)
    have h7 : (∫ x, h k x ∂ν) ^ 2 - (∫ x, h (k + 1) x ∂ν) ^ 2 ≤ 2 * e := by
      rw [abs_le] at h4 h5 h6
      nlinarith
    have h8 : σ ^ 2 * ∫ x, ‖fderiv ℝ (h (k + 1)) x‖ ^ 2 ∂ν ≤
        vr ν (h k) - vr ν (h (k + 1)) + 3 * e := by
      unfold vr
      linarith
    have h9 : 0 < C + σ ^ 2 := by positivity
    have h10 : (C + σ ^ 2) * vr ν (h (k + 1)) ≤ C * (vr ν (h k) + 3 * e) + σ ^ 2 * e' := by
      have := mul_le_mul_of_nonneg_left h2 (sq_nonneg σ)
      have := mul_le_mul_of_nonneg_left h8 hC.le
      nlinarith
    have h11 : C / (C + σ ^ 2) * (vr ν (h k) + 3 * e) + (1 - C / (C + σ ^ 2)) * e' =
        (C * (vr ν (h k) + 3 * e) + σ ^ 2 * e') / (C + σ ^ 2) := by
      field_simp
      ring
    rw [h11, le_div_iff₀ h9]
    linarith
  set ρ := C / (C + σ ^ 2) with hρ
  have hρ0 : 0 ≤ ρ := by positivity
  have hρ1 : ρ ≤ 1 := by rw [hρ, div_le_one (by positivity)]; nlinarith [sq_nonneg σ]
  have hvar (k : ℕ) : vr ν (h k) ≤ ρ ^ k * vr ν g + 3 * e * k + e' := by
    induction k with
    | zero => simp [h, he']
    | succ k ih =>
      refine (hstep k).trans ?_
      have h1 := mul_le_mul_of_nonneg_left ih hρ0
      have h2 : ρ * (3 * e * k + 3 * e) ≤ 1 * (3 * e * k + 3 * e) :=
        mul_le_mul_of_nonneg_right hρ1 (by positivity)
      rw [pow_succ]
      push_cast
      nlinarith
  set I := ∫ x, ‖fderiv ℝ g x‖ ∂ν with hI
  have hI0 : 0 ≤ I := integral_nonneg fun _ => norm_nonneg _
  have hL2 (x : E) : ‖fderiv ℝ g x‖ ≤ 2 * L := (hL x).trans (by linarith)
  have hstep2 (k : ℕ) (l : ℝ) (hl : ∀ x, ‖fderiv ℝ (h k) x‖ ≤ l) :
      (∫ x, g x * h k x ∂ν) - ∫ x, g x * h (k + 1) x ∂ν ≤ a * δ * l * I + e := by
    rw [hs]
    exact hR g (h k) hg (hp k).1 hg1 (hp k).2.2 hL2
      (fun x => ((hp k).2.1 x).trans (by linarith)) l hl
  have htel (M : ℕ) : (∫ x, g x * h 0 x ∂ν) - ∫ x, g x * h (M + 1) x ∂ν ≤
      a * δ * (L + √(2 / π) / σ * ∑ k ∈ Finset.range M, 1 / √((k + 1 : ℕ) : ℝ)) * I +
        (M + 1) * e := by
    induction M with
    | zero => simpa using hstep2 0 L hL
    | succ M ih =>
      have h1 := hstep2 (M + 1) _ (iter_decay hσ hT hT1 hg hL hg1 M.succ_pos)
      rw [Finset.sum_range_succ]
      push_cast at h1 ih ⊢
      have h2 : a * δ * (√(2 / π) / σ / √(M + 1)) * I =
          a * δ * (√(2 / π) / σ * (1 / √(M + 1))) * I := by ring
      rw [h2] at h1
      linarith
  have htel' : (∫ x, g x * h 0 x ∂ν) - ∫ x, g x * h N x ∂ν ≤
      a * δ * (L + √(2 / π) / σ * (2 * √N)) * I + N * e := by
    rcases N with _ | M
    · simp only [sub_self, Nat.cast_zero, zero_mul, add_zero]
      positivity
    · refine (htel M).trans ?_
      have h1 : ∑ k ∈ Finset.range M, 1 / √((k + 1 : ℕ) : ℝ) ≤ 2 * √((M + 1 : ℕ) : ℝ) :=
        (sum_inv_sqrt M).trans (mul_le_mul_of_nonneg_left (sqrt_le_sqrt (by simp)) (by norm_num))
      push_cast at h1 ⊢
      gcongr
  have hmN (k : ℕ) : |(∫ x, h k x ∂ν) - ∫ x, g x ∂ν| ≤ k * e := by
    induction k with
    | zero => simp [h]
    | succ k ih =>
      have := hmean k
      rw [abs_le] at *
      push_cast
      constructor <;> linarith
  have h1 := cov_sq_le (ν := ν) hg.continuous hg1 (hp N).1.continuous (hp N).2.2
  have h2 := abs_le_sqrt (h1.trans (mul_le_mul_of_nonneg_left (hvar N)
    (vr_nonneg hg.continuous hg1)))
  have h3 := hmN N
  have h4 := hm1 0
  change |∫ x, g x ∂ν| ≤ 1 at h4
  have h5 : (∫ x, g x * h 0 x ∂ν) = ∫ x, g x ^ 2 ∂ν := by
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    change g x * g x = _
    ring
  rw [h5] at htel'
  have h6 : (∫ x, g x ∂ν) * (∫ x, h N x ∂ν) - (∫ x, g x ∂ν) ^ 2 ≤ N * e := by
    have h7 : (∫ x, g x ∂ν) * (∫ x, h N x ∂ν) - (∫ x, g x ∂ν) ^ 2 =
        (∫ x, g x ∂ν) * ((∫ x, h N x ∂ν) - ∫ x, g x ∂ν) := by ring
    rw [h7]
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    calc _ ≤ 1 * (N * e) := mul_le_mul h4 h3 (abs_nonneg _) zero_le_one
      _ = _ := one_mul _
  have h8 := le_abs_self ((∫ x, g x * h N x ∂ν) - (∫ x, g x ∂ν) * ∫ x, h N x ∂ν)
  have h9 : vr ν g = (∫ x, g x ^ 2 ∂ν) - (∫ x, g x ∂ν) ^ 2 := rfl
  linarith

/-! ### Averages over small balls -/

/-- A smooth probability density supported in the ball of radius `r`. -/
private def IsKernel (φ : E → ℝ) (r : ℝ) : Prop :=
  ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ (∀ y, 0 ≤ φ y) ∧ (∫ y, φ y) = 1 ∧
    ∀ y, r ≤ ‖y‖ → φ y = 0

private lemma exists_kernel {r : ℝ} (hr : 0 < r) : ∃ φ : E → ℝ, IsKernel φ r := by
  let b : ContDiffBump (0 : E) := ⟨r / 2, r, by positivity, by linarith⟩
  refine ⟨b.normed volume, b.contDiff_normed, b.hasCompactSupport_normed, b.nonneg_normed,
    b.integral_normed, fun y hy => ?_⟩
  have h : y ∉ Function.support (b.normed (volume : Measure E)) := by
    rw [b.support_normed_eq]
    simpa [b] using hy
  simpa using h

/-- The average of `F` near `x` with weight `φ`. -/
private noncomputable def mol {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (φ : E → ℝ) (F : E → G) (x : E) : G := ∫ y, φ y • F (x - y)

private lemma mol_contDiff {φ F : E → ℝ} {r : ℝ} (hφ : IsKernel φ r) (hF : Continuous F) :
    ContDiff ℝ ∞ (mol φ F) := by
  have h := hφ.2.1.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ) hφ.1
    (hF.locallyIntegrable (μ := (volume : Measure E)))
  exact h

private lemma mol_integrable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {φ : E → ℝ} {r : ℝ} (hφ : IsKernel φ r) {F : E → G} (hF : Continuous F) (x : E) :
    Integrable (fun y => φ y • F (x - y)) := by
  have hc := hφ.1.continuous
  exact Continuous.integrable_of_hasCompactSupport (by fun_prop) hφ.2.1.smul_right

/-- An average is as close to `c` as the averaged values are. -/
private lemma mol_close {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    {φ : E → ℝ} {r : ℝ} (hφ : IsKernel φ r) {F : E → G} (hF : Continuous F) {x : E} {c : G}
    {η : ℝ} (h : ∀ y, ‖y‖ < r → ‖F (x - y) - c‖ ≤ η) : ‖mol φ F x - c‖ ≤ η := by
  have hi : Integrable φ := hφ.1.continuous.integrable_of_hasCompactSupport hφ.2.1
  have h1 : mol φ F x - c = ∫ y, φ y • (F (x - y) - c) := by
    simp only [smul_sub]
    rw [integral_sub (mol_integrable hφ hF x) (hi.smul_const c), integral_smul_const, hφ.2.2.2.1,
      one_smul, mol]
  rw [h1]
  refine (norm_integral_le_of_norm_le (hi.mul_const η) (ae_of_all _ fun y => ?_)).trans_eq ?_
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hφ.2.2.1 y)]
    rcases lt_or_ge ‖y‖ r with hy | hy
    · exact mul_le_mul_of_nonneg_left (h y hy) (hφ.2.2.1 y)
    · simp [hφ.2.2.2.2 y hy]
  · rw [integral_mul_const, hφ.2.2.2.1, one_mul]

private lemma mol_hasFDerivAt {φ : E → ℝ} {r : ℝ} (hφ : IsKernel φ r) {h : E → ℝ}
    (hh : ContDiff ℝ 1 h) {L : ℝ} (hL : ∀ x, ‖fderiv ℝ h x‖ ≤ L) (x : E) :
    HasFDerivAt (mol φ h) (mol φ (fderiv ℝ h) x) x := by
  have hc := hh.continuous
  have hφc := hφ.1.continuous
  have hc' : Continuous (fderiv ℝ h) := hh.continuous_fderiv one_ne_zero
  have hi : Integrable φ := hφc.integrable_of_hasCompactSupport hφ.2.1
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (s := univ) (bound := fun y => φ y * L)
    (F := fun x y => φ y • h (x - y)) (F' := fun x y => φ y • fderiv ℝ h (x - y))
    univ_mem (.of_forall fun x => (by fun_prop : Continuous _).aestronglyMeasurable)
    (mol_integrable hφ hc x) (by fun_prop : Continuous _).aestronglyMeasurable
    (ae_of_all _ fun y x _ => ?_) (hi.mul_const L) (ae_of_all _ fun y x _ => ?_)
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hφ.2.2.1 y)]
    exact mul_le_mul_of_nonneg_left (hL _) (hφ.2.2.1 y)
  · have h1 : HasFDerivAt (fun x : E => x - y) (ContinuousLinearMap.id ℝ E) x :=
      (hasFDerivAt_id x).sub_const _
    exact (((hh.differentiable one_ne_zero (x - y)).hasFDerivAt.comp x h1).congr_fderiv
      (ContinuousLinearMap.comp_id _)).const_smul (φ y)

private lemma mol_lipschitz {φ : E → ℝ} {r : ℝ} (hφ : IsKernel φ r) {F : E → ℝ} {K : ℝ≥0}
    (hF : LipschitzWith K F) : LipschitzWith K (mol φ F) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  have hc := hF.continuous
  have h1 : mol φ F x - mol φ F y = mol φ (fun z => F z - F (z + (y - x))) x := by
    unfold mol
    rw [← integral_sub (mol_integrable hφ hc x) (mol_integrable hφ hc y)]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    have h2 : x - z + (y - x) = y - z := by abel
    simp only [h2, smul_sub]
  have h2 := mol_close hφ (F := fun z => F z - F (z + (y - x))) (x := x) (c := 0)
    (η := K * dist x y) (by fun_prop) fun z _ => by
      have h3 := hF.dist_le_mul (x - z) (x - z + (y - x))
      rw [sub_zero, ← dist_eq_norm]
      simpa [dist_eq_norm, norm_sub_rev] using h3
  rw [sub_zero, ← h1] at h2
  rwa [dist_eq_norm]

/-- The smooth Poincare inequality extends to bounded Lipschitz functions of class `C¹`. -/
private lemma poincare_extend {μ : Measure E} [IsProbabilityMeasure μ] {C : ℝ} (hC : 0 ≤ C)
    (hP : IsSmoothPoincareBound μ (ENNReal.ofReal C)) {h : E → ℝ} (hh : ContDiff ℝ 1 h)
    (h1 : ∀ x, |h x| ≤ 1) {L : ℝ} (hL : ∀ x, ‖fderiv ℝ h x‖ ≤ L) :
    vr μ h ≤ C * ∫ x, ‖fderiv ℝ h x‖ ^ 2 ∂μ := by
  have hc := hh.continuous
  have hc' : Continuous (fderiv ℝ h) := hh.continuous_fderiv one_ne_zero
  choose φ hφ using fun m : ℕ => exists_kernel (n := n) (r := 1 / ((m : ℝ) + 1)) (by positivity)
  have hs (m : ℕ) : ContDiff ℝ ∞ (mol (φ m) h) := mol_contDiff (hφ m) hc
  have hsc (m : ℕ) : Continuous (mol (φ m) h) := (hs m).continuous
  have hd (m : ℕ) (x : E) : fderiv ℝ (mol (φ m) h) x = mol (φ m) (fderiv ℝ h) x :=
    (mol_hasFDerivAt (hφ m) hh hL x).fderiv
  have hsd (m : ℕ) : Continuous (fderiv ℝ (mol (φ m) h)) := (hs m).continuous_fderiv (by simp)
  have b1 (m : ℕ) (x : E) : |mol (φ m) h x| ≤ 1 := by
    simpa using mol_close (hφ m) hc (x := x) (c := 0) (η := 1) fun y _ => by simpa using h1 _
  have b2 (m : ℕ) (x : E) : ‖fderiv ℝ (mol (φ m) h) x‖ ≤ L := by
    rw [hd]
    simpa using mol_close (hφ m) hc' (x := x) (c := 0) (η := L) fun y _ => by simpa using hL _
  have conv {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G] {F : E → G}
      (hF : Continuous F) (x : E) : Tendsto (fun m => mol (φ m) F x) atTop (𝓝 (F x)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨δ, hδ, h2⟩ := Metric.continuous_iff.mp hF x (ε / 2) (by positivity)
    obtain ⟨M, hM⟩ := exists_nat_one_div_lt hδ
    refine ⟨M, fun m hm => ?_⟩
    have h3 := mol_close (hφ m) hF (x := x) (c := F x) (η := ε / 2) fun y hy => by
      rw [← dist_eq_norm]
      refine (h2 _ ?_).le
      rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]
      exact hy.trans ((one_div_le_one_div_of_le (by positivity) (by gcongr)).trans_lt hM)
    rw [dist_eq_norm]
    linarith
  have key (m : ℕ) : vr μ (mol (φ m) h) ≤ C * ∫ x, ‖fderiv ℝ (mol (φ m) h) x‖ ^ 2 ∂μ := by
    have hcm := hsc m
    have hdm := hsd m
    have i1 : Integrable (mol (φ m) h) μ := integrable_bdd hcm (b1 m)
    have i2 : Integrable (fun x => mol (φ m) h x ^ 2) μ :=
      integrable_bdd (M := 1) (by fun_prop) fun x => by
        rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (b1 m x)
    have i3 : Integrable (fun x => ‖fderiv ℝ (mol (φ m) h) x‖ ^ 2) μ :=
      integrable_bdd (M := L ^ 2) (by fun_prop) fun x => by
        rw [abs_pow, abs_norm]; exact pow_le_pow_left₀ (norm_nonneg _) (b2 m x) 2
    have i4 : Integrable (fun x => (mol (φ m) h x - ∫ y, mol (φ m) h y ∂μ) ^ 2) μ :=
      integrable_bdd (M := (1 + |∫ y, mol (φ m) h y ∂μ|) ^ 2) (by fun_prop) fun x => by
        rw [abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _)
          ((abs_sub _ _).trans (add_le_add_left (b1 m x) _)) 2
    have h2 := hP _ (hs m) i1 i2 i3
    rw [← ofReal_integral_eq_lintegral_ofReal i4 (ae_of_all _ fun _ => sq_nonneg _),
      ← ofReal_integral_eq_lintegral_ofReal i3 (ae_of_all _ fun _ => sq_nonneg _),
      ← ENNReal.ofReal_mul hC, vr_eq hcm (b1 m), ENNReal.ofReal_le_ofReal_iff
        (mul_nonneg hC (integral_nonneg fun _ => sq_nonneg _))] at h2
    exact h2
  have t1 : Tendsto (fun m => ∫ x, mol (φ m) h x ∂μ) atTop (𝓝 (∫ x, h x ∂μ)) :=
    tendsto_integral_of_dominated_convergence (fun _ => 1)
      (fun m => (hsc m).aestronglyMeasurable) (integrable_const _)
      (fun m => ae_of_all _ (b1 m)) (ae_of_all _ (conv hc))
  have t2 : Tendsto (fun m => ∫ x, mol (φ m) h x ^ 2 ∂μ) atTop (𝓝 (∫ x, h x ^ 2 ∂μ)) :=
    tendsto_integral_of_dominated_convergence (fun _ => 1)
      (fun m => ((hsc m).pow 2).aestronglyMeasurable) (integrable_const _)
      (fun m => ae_of_all _ fun x => by
        rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (b1 m x))
      (ae_of_all _ fun x => (conv hc x).pow 2)
  have t3 : Tendsto (fun m => ∫ x, ‖fderiv ℝ (mol (φ m) h) x‖ ^ 2 ∂μ) atTop
      (𝓝 (∫ x, ‖fderiv ℝ h x‖ ^ 2 ∂μ)) :=
    tendsto_integral_of_dominated_convergence (fun _ => L ^ 2)
      (fun m => ((hsd m).norm.pow 2).aestronglyMeasurable) (integrable_const _)
      (fun m => ae_of_all _ fun x => by
        rw [norm_pow, norm_norm]; exact pow_le_pow_left₀ (norm_nonneg _) (b2 m x) 2)
      (ae_of_all _ fun x => by simpa only [hd] using ((conv hc' x).norm.pow 2))
  exact le_of_tendsto_of_tendsto' (t2.sub (t1.pow 2)) (t3.const_mul C) key

/-! ### From functions to sets -/

/-- A smooth cutoff between a set and its enlargement. -/
private lemma exists_cutoff {A : Set E} (hA : A.Nonempty) {ε r : ℝ} (hr : 0 < r)
    (hrε : 2 * r < ε) : ∃ f : E → ℝ, ContDiff ℝ 1 f ∧ (∀ x, 0 ≤ f x) ∧ (∀ x, f x ≤ 1) ∧
      (∀ x ∈ A, f x = 1) ∧ (∀ x ∉ Metric.cthickening ε A, f x = 0) ∧
      ∀ x, ‖fderiv ℝ f x‖ ≤ (ε - 2 * r)⁻¹ := by
  obtain ⟨φ, hφ⟩ := exists_kernel (n := n) hr
  have hw : 0 < ε - 2 * r := by linarith
  let K : ℝ≥0 := ⟨(ε - 2 * r)⁻¹, by positivity⟩
  let F (x : E) : ℝ := max 0 (min 1 ((ε - 2 * r)⁻¹ * (ε - r - Metric.infDist x A)))
  have hF : LipschitzWith K F := by
    have h1 : LipschitzWith K fun x : E => (ε - 2 * r)⁻¹ * (ε - r - Metric.infDist x A) := by
      refine LipschitzWith.of_dist_le_mul fun x y => ?_
      have h2 := (Metric.lipschitz_infDist_pt A).dist_le_mul y x
      rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_comm] at h2
      rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hw)]
      refine mul_le_mul_of_nonneg_left ?_ (inv_pos.mpr hw).le
      convert h2 using 2
      ring
    exact (h1.const_min 1).const_max 0
  have hc := hF.continuous
  have hF0 (x : E) : 0 ≤ F x := le_max_left _ _
  have hF1 (x : E) : F x ≤ 1 := max_le zero_le_one (min_le_left _ _)
  have h01 (x : E) : |mol φ F x - 1 / 2| ≤ 1 / 2 :=
    mol_close hφ hc fun y _ => by
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith [hF0 (x - y), hF1 (x - y)]
  have hd (x y : E) (hy : ‖y‖ < r) : |Metric.infDist (x - y) A - Metric.infDist x A| < r := by
    have h2 := (Metric.lipschitz_infDist_pt A).dist_le_mul (x - y) x
    rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm, sub_sub_cancel_left, norm_neg] at h2
    exact h2.trans_lt hy
  refine ⟨mol φ F, (mol_contDiff hφ hc).of_le (by simp), fun x => ?_, fun x => ?_, fun x hx => ?_,
    fun x hx => ?_, fun x => ?_⟩
  · linarith [neg_le_of_abs_le (h01 x)]
  · linarith [le_of_abs_le (h01 x)]
  · have h2 := mol_close hφ hc (x := x) (c := 1) (η := 0) fun y hy => by
      have h3 := hd x y hy
      rw [Metric.infDist_zero_of_mem hx, sub_zero] at h3
      have h4 : 1 ≤ (ε - 2 * r)⁻¹ * (ε - r - Metric.infDist (x - y) A) := by
        rw [inv_mul_eq_div, le_div_iff₀ hw]
        linarith [le_of_abs_le h3.le]
      simp [F, min_eq_left h4]
    exact sub_eq_zero.mp (norm_le_zero_iff.mp h2)
  · have h2 := mol_close hφ hc (x := x) (c := 0) (η := 0) fun y hy => by
      have h3 := hd x y hy
      have h5 : ε < Metric.infDist x A := by
        by_contra! h6
        refine hx ?_
        rw [Metric.mem_cthickening_iff, ← ENNReal.ofReal_toReal (Metric.infEDist_ne_top hA)]
        exact ENNReal.ofReal_le_ofReal h6
      have h4 : (ε - 2 * r)⁻¹ * (ε - r - Metric.infDist (x - y) A) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (inv_pos.mpr hw).le
          (by linarith [neg_lt_of_abs_lt h3])
      simp [F, h4]
    simpa using h2
  · exact norm_fderiv_le_of_lipschitz ℝ (mol_lipschitz hφ hF)

/-- An `L¹` gradient bound for the variance gives an estimate for enlargements. -/
private lemma layer {μ : Measure E} [IsProbabilityMeasure μ] {D : ℝ} (hD : 0 ≤ D)
    (hV : ∀ f : E → ℝ, ContDiff ℝ 1 f → (∀ x, 0 ≤ f x) → (∀ x, f x ≤ 1) → ∀ L : ℝ,
      (∀ x, ‖fderiv ℝ f x‖ ≤ L) → vr μ f ≤ D * ∫ x, ‖fderiv ℝ f x‖ ∂μ)
    {A : Set E} (hA : MeasurableSet A) (hne : A.Nonempty) {ε : ℝ} (hε : 0 < ε) :
    ε * (μ.real A - μ.real (Metric.cthickening ε A) ^ 2) ≤
      D * (μ.real (Metric.cthickening ε A) - μ.real A) := by
  set B := Metric.cthickening ε A with hB
  have hBm : MeasurableSet B := Metric.isClosed_cthickening.measurableSet
  have hAB : A ⊆ B := Metric.self_subset_cthickening A
  have hdiff : μ.real (B \ A) = μ.real B - μ.real A := measureReal_sdiff hAB hA
  have key (r : ℝ) (hr : 0 < r) (hrε : 2 * r < ε) :
      (ε - 2 * r) * (μ.real A - μ.real B ^ 2) ≤ D * (μ.real B - μ.real A) := by
    have hw : 0 < ε - 2 * r := by linarith
    obtain ⟨f, hf, f0, f1, fA, fB, fL⟩ := exists_cutoff hne hr hrε
    have hc := hf.continuous
    have hf1 (x : E) : |f x| ≤ 1 := abs_le.mpr ⟨by linarith [f0 x], f1 x⟩
    have i1 : Integrable f μ := integrable_bdd hc hf1
    have i2 : Integrable (fun x => f x ^ 2) μ := integrable_bdd (M := 1) (by fun_prop) fun x => by
      rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (hf1 x)
    have h1 := hV f hf f0 f1 _ fL
    have h2 : μ.real A ≤ ∫ x, f x ^ 2 ∂μ := by
      rw [← integral_indicator_one hA]
      refine integral_mono ((integrable_const (1 : ℝ)).indicator hA) i2 fun x => ?_
      by_cases hx : x ∈ A
      · simp [hx, fA x hx]
      · simpa [hx] using sq_nonneg (f x)
    have h3 : ∫ x, f x ∂μ ≤ μ.real B := by
      rw [← integral_indicator_one hBm]
      refine integral_mono i1 ((integrable_const (1 : ℝ)).indicator hBm) fun x => ?_
      by_cases hx : x ∈ B
      · simpa [hx] using f1 x
      · simp [hx, fB x hx]
    have h4 : 0 ≤ ∫ x, f x ∂μ := integral_nonneg f0
    have h5 : ∫ x, ‖fderiv ℝ f x‖ ∂μ ≤ (ε - 2 * r)⁻¹ * (μ.real B - μ.real A) := by
      rw [← hdiff, ← integral_indicator_one (hBm.diff hA), ← integral_const_mul]
      refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
        (((integrable_const (1 : ℝ)).indicator (hBm.diff hA)).const_mul _)
        (ae_of_all _ fun x => ?_)
      by_cases hx : x ∈ B \ A
      · simpa [hx] using fL x
      · have h6 : fderiv ℝ f x = 0 := by
          by_cases hxA : x ∈ A
          · exact IsLocalMax.fderiv_eq_zero (.of_forall fun y => by rw [fA x hxA]; exact f1 y)
          · have hxB : x ∉ B := fun h => hx ⟨h, hxA⟩
            exact IsLocalMin.fderiv_eq_zero (.of_forall fun y => by rw [fB x hxB]; exact f0 y)
        simp [hx, h6]
    have h6 : (∫ x, f x ∂μ) ^ 2 ≤ μ.real B ^ 2 := pow_le_pow_left₀ h4 h3 2
    have h7 : μ.real A - μ.real B ^ 2 ≤ D * ((ε - 2 * r)⁻¹ * (μ.real B - μ.real A)) := by
      have := mul_le_mul_of_nonneg_left h5 hD
      unfold vr at h1
      linarith
    have h8 := mul_le_mul_of_nonneg_left h7 hw.le
    refine h8.trans_eq ?_
    field_simp
  have hlim : Tendsto (fun r : ℝ => (ε - 2 * r) * (μ.real A - μ.real B ^ 2)) (𝓝[>] 0)
      (𝓝 ((ε - 2 * 0) * (μ.real A - μ.real B ^ 2))) :=
    (Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds
  rw [mul_zero, sub_zero] at hlim
  refine le_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsGT (half_pos hε)] with r hr
  exact key r hr.1 (by linarith [hr.2])

private lemma boundary_ge {μ : Measure E} [IsProbabilityMeasure μ] {D : ℝ} (hD : 0 < D)
    (hV : ∀ f : E → ℝ, ContDiff ℝ 1 f → (∀ x, 0 ≤ f x) → (∀ x, f x ≤ 1) → ∀ L : ℝ,
      (∀ x, ‖fderiv ℝ f x‖ ≤ L) → vr μ f ≤ D * ∫ x, ‖fderiv ℝ f x‖ ∂μ)
    {A : Set E} (hA : MeasurableSet A) (hpos : 0 < μ A) :
    ENNReal.ofReal (μ.real A * (1 - μ.real A) / D) ≤ outerMinkowskiBoundary μ A := by
  set p := μ.real A with hp
  have hp0 : 0 ≤ p := measureReal_nonneg
  have hp1 : p ≤ 1 := measureReal_le_one
  have hne : A.Nonempty := nonempty_of_measure_ne_zero hpos.ne'
  have hlim : Tendsto (fun ε : ℝ => ENNReal.ofReal (p * (1 - p) / (D + 2 * ε))) (𝓝[>] 0)
      (𝓝 (ENNReal.ofReal (p * (1 - p) / D))) := by
    refine ENNReal.tendsto_ofReal ?_
    have h1 : Tendsto (fun ε : ℝ => D + 2 * ε) (𝓝[>] 0) (𝓝 (D + 2 * 0)) :=
      (Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds
    rw [mul_zero, add_zero] at h1
    exact tendsto_const_nhds.div h1 hD.ne'
  rw [← hlim.liminf_eq, outerMinkowskiBoundary]
  refine liminf_le_liminf ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε' : 0 < ε := hε
  set q := μ.real (Metric.cthickening ε A) with hq
  have hq1 : q ≤ 1 := measureReal_le_one
  have hpq : p ≤ q := measureReal_mono (Metric.self_subset_cthickening A)
  have h1 := layer hD.le hV hA hne hε'
  rw [← hp, ← hq] at h1
  have h2 : μ (Metric.cthickening ε A) - μ A = ENNReal.ofReal (q - p) := by
    rw [ENNReal.ofReal_sub _ hp0, hq, hp, ofReal_measureReal, ofReal_measureReal]
  rw [h2, ← ENNReal.ofReal_div_of_pos hε']
  refine ENNReal.ofReal_le_ofReal ?_
  rw [div_le_div_iff₀ (by positivity) hε']
  nlinarith [mul_nonneg hε'.le (mul_nonneg (sub_nonneg.mpr hpq) (sub_nonneg.mpr hq1)),
    mul_nonneg hε'.le (mul_nonneg (sub_nonneg.mpr hpq) (sub_nonneg.mpr hp1))]

end Gauss

section Tilt

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "γ" => stdGaussian (EuclideanSpace ℝ (Fin n))

private lemma two_add_sq_le (d : ℝ) : 2 + d ^ 2 ≤ exp d + exp (-d) := by
  have h1 : exp d + exp (-d) = 2 * cosh (2 * |d / 2|) := by
    rw [show 2 * |d / 2| = |d| by rw [abs_div, abs_two]; ring, cosh_abs, cosh_eq]
    ring
  have h2 : |d / 2| ≤ sinh |d / 2| := Real.self_le_sinh_iff.mpr (abs_nonneg (d / 2))
  have h3 := pow_le_pow_left₀ (abs_nonneg _) h2 2
  rw [sq_abs] at h3
  rw [h1, cosh_two_mul, cosh_sq]
  linarith

/-- Sharp variance bound for linear functions from the midpoint inequality. -/
private lemma var_linear {ν : Measure E} [IsProbabilityMeasure ν] {t : ℝ} (ht : 0 < t)
    (hν : MidpointBound ν t) (hi : ∀ c : E, Integrable (fun x => exp ⟪c, x⟫) ν) (v : E)
    (h1 : Integrable (fun x => ⟪v, x⟫) ν) (h2 : Integrable (fun x => ⟪v, x⟫ ^ 2) ν) :
    t * ((∫ x, ⟪v, x⟫ ^ 2 ∂ν) - (∫ x, ⟪v, x⟫ ∂ν) ^ 2) ≤ ‖v‖ ^ 2 := by
  set V := (∫ x, ⟪v, x⟫ ^ 2 ∂ν) - (∫ x, ⟪v, x⟫ ∂ν) ^ 2 with hV
  have key (e : ℝ) : 1 + e ^ 2 * V ≤ exp (e ^ 2 * (‖v‖ ^ 2 / t)) := by
    have hp : Integrable (fun x => exp (e * ⟪v, x⟫)) ν := by
      simpa only [real_inner_smul_left] using hi (e • v)
    have hm : Integrable (fun x => exp (-(e * ⟪v, x⟫))) ν := by
      simpa only [real_inner_smul_left, neg_mul] using hi ((-e) • v)
    have h3 := hν (fun x => exp (e * ⟪v, x⟫)) (fun x => exp (-(e * ⟪v, x⟫)))
      (fun _ => exp (e ^ 2 * (‖v‖ ^ 2 / t) / 2)) (by fun_prop) (by fun_prop) continuous_const
      (fun _ => (exp_pos _).le) (fun _ => (exp_pos _).le) (fun _ => (exp_pos _).le) hp hm
      (integrable_const _) fun x y => by
        rw [← exp_add, ← exp_nat_mul, ← exp_add, exp_le_exp]
        have h4 : e * ⟪v, x⟫ + -(e * ⟪v, y⟫) = e * ⟪v, x - y⟫ := by rw [inner_sub_right]; ring
        rw [h4]
        have h5 : e * ⟪v, x - y⟫ ≤ |e| * (‖v‖ * ‖x - y‖) := by
          refine (le_abs_self _).trans ?_
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (abs_nonneg _)
        refine h5.trans ?_
        have h6 : e ^ 2 * (‖v‖ ^ 2 / t) + t * ‖x - y‖ ^ 2 / 4 - |e| * (‖v‖ * ‖x - y‖) =
            t * (|e| * ‖v‖ / t - ‖x - y‖ / 2) ^ 2 := by
          rw [← sq_abs e]
          field_simp
          ring
        have h7 : 0 ≤ t * (|e| * ‖v‖ / t - ‖x - y‖ / 2) ^ 2 := by positivity
        push_cast
        linarith
    rw [integral_const, probReal_univ, one_smul, ← exp_nat_mul] at h3
    have h8 : exp (((2 : ℕ) : ℝ) * (e ^ 2 * (‖v‖ ^ 2 / t) / 2)) = exp (e ^ 2 * (‖v‖ ^ 2 / t)) := by
      congr 1; push_cast; ring
    rw [h8] at h3
    refine le_trans ?_ h3
    set l : E → ℝ := fun x => ⟪v, x⟫ with hl
    set S1 := ∫ x, ⟪v, x⟫ ∂ν with hS1
    set S2 := ∫ x, ⟪v, x⟫ ^ 2 ∂ν with hS2
    set A := ∫ x, exp (e * ⟪v, x⟫) ∂ν with hA
    set B := ∫ x, exp (-(e * ⟪v, x⟫)) ∂ν with hB
    have h9 (y : E) : 2 + e ^ 2 * (S2 - 2 * S1 * ⟪v, y⟫ + ⟪v, y⟫ ^ 2) ≤
        A * exp (-(e * ⟪v, y⟫)) + B * exp (e * ⟪v, y⟫) := by
      have i1 := h1.const_mul (2 * ⟪v, y⟫)
      have i3 : Integrable (fun x => ⟪v, x⟫ ^ 2 - 2 * ⟪v, y⟫ * ⟪v, x⟫) ν := h2.sub i1
      have i4 : Integrable (fun x => ⟪v, x⟫ ^ 2 - 2 * ⟪v, y⟫ * ⟪v, x⟫ + ⟪v, y⟫ ^ 2) ν :=
        i3.add (integrable_const _)
      have h10 : ∫ x, (2 + e ^ 2 * (⟪v, x⟫ ^ 2 - 2 * ⟪v, y⟫ * ⟪v, x⟫ + ⟪v, y⟫ ^ 2)) ∂ν ≤
          ∫ x, (exp (e * ⟪v, x⟫) * exp (-(e * ⟪v, y⟫)) +
            exp (-(e * ⟪v, x⟫)) * exp (e * ⟪v, y⟫)) ∂ν := by
        refine integral_mono ((integrable_const _).add (i4.const_mul _))
          ((hp.mul_const _).add (hm.mul_const _)) fun x => ?_
        have h11 := two_add_sq_le (e * (⟪v, x⟫ - ⟪v, y⟫))
        simp only [← exp_add]
        have e1 : e * ⟪v, x⟫ + -(e * ⟪v, y⟫) = e * (⟪v, x⟫ - ⟪v, y⟫) := by ring
        have e2 : -(e * ⟪v, x⟫) + e * ⟪v, y⟫ = -(e * (⟪v, x⟫ - ⟪v, y⟫)) := by ring
        rw [e1, e2]
        refine le_trans (le_of_eq ?_) h11
        ring
      rw [integral_add (hp.mul_const _) (hm.mul_const _), integral_mul_const, integral_mul_const,
        integral_add (integrable_const _) (i4.const_mul _),
        integral_const_mul, integral_add i3 (integrable_const _), integral_sub h2 i1,
        integral_const_mul] at h10
      simp only [integral_const, probReal_univ, one_smul] at h10
      linarith
    have i2 := h1.const_mul (2 * S1)
    have i5 : Integrable (fun y => S2 - 2 * S1 * ⟪v, y⟫) ν := (integrable_const _).sub i2
    have i6 : Integrable (fun y => S2 - 2 * S1 * ⟪v, y⟫ + ⟪v, y⟫ ^ 2) ν := i5.add h2
    have h12 : ∫ y, (2 + e ^ 2 * (S2 - 2 * S1 * ⟪v, y⟫ + ⟪v, y⟫ ^ 2)) ∂ν ≤
        ∫ y, (A * exp (-(e * ⟪v, y⟫)) + B * exp (e * ⟪v, y⟫)) ∂ν :=
      integral_mono ((integrable_const _).add (i6.const_mul _))
        ((hm.const_mul _).add (hp.const_mul _)) h9
    rw [integral_add (hm.const_mul _) (hp.const_mul _), integral_const_mul, integral_const_mul,
      integral_add (integrable_const _) (i6.const_mul _),
      integral_const_mul, integral_add i5 h2,
      integral_sub (integrable_const _) i2, integral_const_mul] at h12
    simp only [integral_const, probReal_univ, one_smul] at h12
    rw [hV]
    linarith
  by_contra! h
  set c := ‖v‖ ^ 2 / t with hc
  have hc0 : 0 ≤ c := by positivity
  have hcV : c < V := by rw [hc, div_lt_iff₀ ht]; linarith
  have hlim : Tendsto (fun r : ℝ => (exp (r * c) - 1) / r) (𝓝[>] 0) (𝓝 c) := by
    have h1 : HasDerivAt (fun r : ℝ => exp (r * c)) c 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const c).exp
    have h2 := h1.tendsto_slope_zero_right
    refine h2.congr fun r => ?_
    simp [div_eq_inv_mul]
  have hge : V ≤ c := by
    refine ge_of_tendsto hlim ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hr' : 0 < r := hr
    rw [le_div_iff₀ hr']
    have := key (√r)
    rw [sq_sqrt hr'.le] at this
    linarith
  exact absurd hcV (not_lt.mpr hge)

/-! ### The mean of a Gaussian tilt -/

private lemma tilt_bound (c x : E) {s R : ℝ} (hs : 0 < s) (hc : ‖c‖ ≤ R) :
    exp (shellTilt c s x) * (1 + ‖x‖) ^ 2 ≤ 2 * exp (1 + (R + 1) ^ 2 / (2 * s)) := by
  have hx := norm_nonneg x
  have h1 : (1 + ‖x‖) ^ 2 ≤ 2 * exp (1 + ‖x‖) := by
    have := quadratic_le_exp_of_nonneg (by positivity : 0 ≤ 1 + ‖x‖)
    linarith
  have h2 : shellTilt c s x + (1 + ‖x‖) ≤ 1 + (R + 1) ^ 2 / (2 * s) := by
    unfold shellTilt
    have h3 : ⟪c, x⟫ ≤ R * ‖x‖ :=
      (real_inner_le_norm c x).trans (mul_le_mul_of_nonneg_right hc hx)
    have h4 : (R + 1) ^ 2 / (2 * s) + s * ‖x‖ ^ 2 / 2 - (R + 1) * ‖x‖ =
        s / 2 * (‖x‖ - (R + 1) / s) ^ 2 := by
      field_simp
      ring
    have h5 : 0 ≤ s / 2 * (‖x‖ - (R + 1) / s) ^ 2 := by positivity
    linarith
  calc exp (shellTilt c s x) * (1 + ‖x‖) ^ 2 ≤ exp (shellTilt c s x) * (2 * exp (1 + ‖x‖)) :=
        mul_le_mul_of_nonneg_left h1 (exp_pos _).le
    _ = 2 * exp (shellTilt c s x + (1 + ‖x‖)) := by rw [exp_add (shellTilt c s x)]; ring
    _ ≤ _ := by gcongr

variable {μ : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure μ]

private lemma continuous_shell (c : E) (s : ℝ) : Continuous (shellTilt c s) := by
  unfold shellTilt; fun_prop

private lemma integrable_shell {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (c : E) {s : ℝ} (hs : 0 < s) {f : E → F} (hf : Continuous f)
    (h : ∀ x, ‖f x‖ ≤ (1 + ‖x‖) ^ 2) : Integrable (fun x => exp (shellTilt c s x) • f x) μ := by
  have := continuous_shell c s
  have hc : Continuous fun x => exp (shellTilt c s x) • f x := by fun_prop
  refine (integrable_const (2 * exp (1 + (‖c‖ + 1) ^ 2 / (2 * s)))).mono'
    hc.aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (exp_pos _)]
  exact (mul_le_mul_of_nonneg_left (h x) (exp_pos _).le).trans (tilt_bound c x hs le_rfl)

private lemma shell_hasFDerivAt {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] (c : E) {s : ℝ} (hs : 0 < s) {f : E → F} (hf : Continuous f)
    (h : ∀ x, ‖f x‖ ≤ 1 + ‖x‖) :
    HasFDerivAt (fun c : E => ∫ x, exp (shellTilt c s x) • f x ∂μ)
      (∫ x, exp (shellTilt c s x) • (innerSL ℝ x).smulRight (f x) ∂μ) c := by
  have hcs (c : E) := continuous_shell c s
  have hg : Continuous fun x : E => (innerSL ℝ x).smulRight (f x) :=
    ((ContinuousLinearMap.smulRightL ℝ E F).continuous₂).comp
      ((innerSL ℝ).continuous.prodMk hf)
  have hF1 (c : E) : Continuous fun x => exp (shellTilt c s x) • f x := by
    have := hcs c; fun_prop
  have hF2 (c : E) : Continuous fun x => exp (shellTilt c s x) • (innerSL ℝ x).smulRight (f x) := by
    have := hcs c; fun_prop
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (s := Metric.ball c 1)
    (bound := fun _ => 2 * exp (1 + (‖c‖ + 1 + 1) ^ 2 / (2 * s)))
    (F := fun c x => exp (shellTilt c s x) • f x)
    (F' := fun c x => exp (shellTilt c s x) • (innerSL ℝ x).smulRight (f x))
    (Metric.ball_mem_nhds _ one_pos)
    (.of_forall fun c => (hF1 c).aestronglyMeasurable)
    (integrable_shell c hs hf fun x => (h x).trans ?_)
    (hF2 c).aestronglyMeasurable
    (ae_of_all _ fun x c' hc' => ?_) (integrable_const _) (ae_of_all _ fun x c' _ => ?_)
  · exact le_self_pow₀ (by linarith [norm_nonneg x]) two_ne_zero
  · have h1 : ‖c'‖ ≤ ‖c‖ + 1 := by
      have := norm_sub_norm_le c' c
      rw [Metric.mem_ball, dist_eq_norm] at hc'
      linarith
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (exp_pos _)]
    refine (mul_le_mul_of_nonneg_left ?_ (exp_pos _).le).trans (tilt_bound c' x hs h1)
    rw [ContinuousLinearMap.norm_smulRight_apply, innerSL_apply_norm]
    have := norm_nonneg x
    nlinarith [mul_le_mul_of_nonneg_left (h x) this]
  · have h1 : HasFDerivAt (fun c : E => shellTilt c s x) (innerSL ℝ x) c' := by
      have : (fun c : E => shellTilt c s x) = fun c => innerSL ℝ x c - s * ‖x‖ ^ 2 / 2 := by
        funext c; simp [shellTilt, real_inner_comm]
      rw [this]
      exact (innerSL ℝ x).hasFDerivAt.sub_const _
    refine (h1.exp.smul_const (f x)).congr_fderiv ?_
    ext w
    simp [mul_smul]

private lemma shell_continuous {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {s : ℝ} (hs : 0 < s) {f : E → F} (hf : Continuous f)
    (h : ∀ x, ‖f x‖ ≤ (1 + ‖x‖) ^ 2) :
    Continuous (fun c : E => ∫ x, exp (shellTilt c s x) • f x ∂μ) := by
  rw [continuous_iff_continuousAt]
  intro c
  refine continuousAt_of_dominated (bound := fun _ => 2 * exp (1 + (‖c‖ + 1 + 1) ^ 2 / (2 * s)))
    (.of_forall fun c => ?_) ?_ (integrable_const _) (ae_of_all _ fun x => ?_)
  · have := continuous_shell c s
    have hc : Continuous fun x => exp (shellTilt c s x) • f x := by fun_prop
    exact hc.aestronglyMeasurable
  · filter_upwards [Metric.ball_mem_nhds c one_pos] with c' hc'
    refine ae_of_all _ fun x => ?_
    have h1 : ‖c'‖ ≤ ‖c‖ + 1 := by
      have := norm_sub_norm_le c' c
      rw [Metric.mem_ball, dist_eq_norm] at hc'
      linarith
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (exp_pos _)]
    exact (mul_le_mul_of_nonneg_left (h x) (exp_pos _).le).trans (tilt_bound c' x hs h1)
  · have hc : Continuous fun c : E => exp (shellTilt c s x) • f x := by
      unfold shellTilt; fun_prop
    exact hc.continuousAt

/-- The mean of the Gaussian tilt of `μ`. -/
private noncomputable def mn (μ : Measure E) (s : ℝ) (c : E) : E :=
  ∫ x, x ∂μ.tilted (shellTilt c s)

/-- The unnormalized integral of `f` against a Gaussian tilt of `μ`. -/
private noncomputable def wt {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (μ : Measure E)
    (s : ℝ) (f : E → F) (c : E) : F := ∫ x, exp (shellTilt c s x) • f x ∂μ

omit [IsProbabilityMeasure μ] in
private lemma tilt_eq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (s : ℝ) (f : E → F)
    (c : E) : ∫ x, f x ∂μ.tilted (shellTilt c s) =
      (wt μ s (fun _ => (1 : ℝ)) c)⁻¹ • wt μ s f c := by
  rw [integral_tilted, wt, wt, ← integral_smul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp [smul_smul, div_eq_inv_mul]

private lemma mean_props {p : E → ℝ} (hp : IsLogConcaveDensity p)
    (hd : μ = volume.withDensity (fun x => ENNReal.ofReal (p x))) {s : ℝ} (hs : 0 < s) :
    ContDiff ℝ 1 (mn μ s) ∧ ∀ c, ‖fderiv ℝ (mn μ s) c‖ ≤ s⁻¹ := by
  have hb1 (x : E) : ‖(1 : ℝ)‖ ≤ 1 + ‖x‖ := by simp
  have hbx (x : E) : ‖x‖ ≤ 1 + ‖x‖ := by linarith
  have hb2 (x : E) : 1 + ‖x‖ ≤ (1 + ‖x‖) ^ 2 :=
    le_self_pow₀ (by linarith [norm_nonneg x]) two_ne_zero
  have he (c : E) : Integrable (fun x => exp (shellTilt c s x)) μ := by
    simpa using integrable_shell (μ := μ) c hs (f := fun _ => (1 : ℝ)) continuous_const
      fun x => (hb1 x).trans (hb2 x)
  have hZ (c : E) : 0 < wt μ s (fun _ => (1 : ℝ)) c := by
    simpa [wt] using integral_exp_pos (he c)
  have dZ (c : E) := shell_hasFDerivAt (μ := μ) c hs (f := fun _ => (1 : ℝ)) continuous_const hb1
  have dN (c : E) := shell_hasFDerivAt (μ := μ) c hs (f := fun x : E => x) continuous_id hbx
  have hm : mn μ s = fun c => (wt μ s (fun _ => (1 : ℝ)) c)⁻¹ • wt μ s (fun x : E => x) c :=
    funext fun c => tilt_eq s _ c
  have g1 : Continuous fun x : E => (innerSL ℝ x).smulRight (1 : ℝ) :=
    ((ContinuousLinearMap.smulRightL ℝ E ℝ).continuous₂).comp
      ((innerSL ℝ).continuous.prodMk continuous_const)
  have g2 : Continuous fun x : E => (innerSL ℝ x).smulRight x :=
    ((ContinuousLinearMap.smulRightL ℝ E E).continuous₂).comp
      ((innerSL ℝ).continuous.prodMk continuous_id)
  have b1 (x : E) : ‖(innerSL ℝ x).smulRight (1 : ℝ)‖ ≤ (1 + ‖x‖) ^ 2 := by
    rw [ContinuousLinearMap.norm_smulRight_apply, innerSL_apply_norm]
    simpa using (hbx x).trans (hb2 x)
  have b2 (x : E) : ‖(innerSL ℝ x).smulRight x‖ ≤ (1 + ‖x‖) ^ 2 := by
    rw [ContinuousLinearMap.norm_smulRight_apply, innerSL_apply_norm]
    nlinarith [norm_nonneg x]
  have cd {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {f : E → F}
      (h1 : ∀ c, HasFDerivAt (wt μ s f) (wt μ s (fun x => (innerSL ℝ x).smulRight (f x)) c) c)
      (h2 : Continuous (wt μ s (fun x => (innerSL ℝ x).smulRight (f x)))) :
      ContDiff ℝ 1 (wt μ s f) := by
    rw [contDiff_one_iff_fderiv]
    refine ⟨fun c => (h1 c).differentiableAt, ?_⟩
    rwa [show fderiv ℝ (wt μ s f) = _ from funext fun c => (h1 c).fderiv]
  have cZ : ContDiff ℝ 1 (wt μ s (fun _ => (1 : ℝ))) := cd dZ (shell_continuous hs g1 b1)
  have cN : ContDiff ℝ 1 (wt μ s (fun x : E => x)) := cd dN (shell_continuous hs g2 b2)
  have hmC : ContDiff ℝ 1 (mn μ s) := by rw [hm]; exact (cZ.inv fun c => (hZ c).ne').smul cN
  refine ⟨hmC, fun c => ?_⟩
  set ν := μ.tilted (shellTilt c s) with hν
  have : IsProbabilityMeasure ν := isProbabilityMeasure_tilted (he c)
  set z := wt μ s (fun _ => (1 : ℝ)) c with hz
  have hit {f : E → ℝ} (hf : Continuous f) (h : ∀ x, ‖f x‖ ≤ (1 + ‖x‖) ^ 2) :
      Integrable (fun x => exp (shellTilt c s x) • f x) μ := integrable_shell c hs hf h
  have hiN : Integrable (fun x => exp (shellTilt c s x) • x) μ :=
    integrable_shell c hs continuous_id fun x => (hbx x).trans (hb2 x)
  have hiν {f : E → ℝ} (hf : Integrable (fun x => exp (shellTilt c s x) • f x) μ) :
      Integrable f ν := (integrable_tilted_iff (he c) f).mpr hf
  have hexp (c' : E) : Integrable (fun x => exp ⟪c', x⟫) ν := by
    refine hiν ((he (c + c')).congr (ae_of_all _ fun x => ?_))
    simp only [smul_eq_mul, ← exp_add, shellTilt, inner_add_left]
    congr 1
    ring
  have bl (v x : E) : |⟪v, x⟫| ≤ ‖v‖ * ‖x‖ := abs_real_inner_le_norm v x
  have hl (v : E) : Integrable (fun x => ⟪v, x⟫) ν := by
    have h1 := (hiν (f := fun x => ‖x‖) (hit continuous_norm fun x => by
      rw [norm_norm]; exact (hbx x).trans (hb2 x)))
    refine (h1.const_mul ‖v‖).mono' (by fun_prop : Continuous _).aestronglyMeasurable
      (ae_of_all _ fun x => bl v x)
  have hn2 : Integrable (fun x => ‖x‖ ^ 2) ν := hiν (hit (by fun_prop) fun x => by
    rw [norm_pow, norm_norm]
    exact pow_le_pow_left₀ (norm_nonneg _) (hbx x) 2)
  have hl2 (v w : E) : Integrable (fun x => ⟪v, x⟫ * ⟪w, x⟫) ν := by
    refine (hn2.const_mul (‖v‖ * ‖w‖)).mono' (by fun_prop : Continuous _).aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    rw [norm_mul]
    exact (mul_le_mul (bl v x) (bl w x) (abs_nonneg _) (by positivity)).trans_eq (by ring)
  let C (v w : E) := (∫ x, ⟪v, x⟫ * ⟪w, x⟫ ∂ν) - (∫ x, ⟪v, x⟫ ∂ν) * ∫ x, ⟪w, x⟫ ∂ν
  have hvar (v : E) : s * C v v ≤ ‖v‖ ^ 2 := by
    have h1 := var_linear hs (hp.midpointBound_tilted hd c s) hexp v (hl v)
      (by simpa only [sq] using hl2 v v)
    simpa only [C, sq] using h1
  have hmd : HasFDerivAt (mn μ s) (fderiv ℝ (mn μ s) c) c :=
    (hmC.differentiable one_ne_zero c).hasFDerivAt
  have hcov (v w : E) : ⟪fderiv ℝ (mn μ s) c v, w⟫ = C v w := by
    have n1 : ⟪wt μ s (fun x => (innerSL ℝ x).smulRight x) c v, w⟫ =
        wt μ s (fun x => ⟪v, x⟫ * ⟪w, x⟫) c := by
      let l : (E →L[ℝ] E) →L[ℝ] ℝ := (innerSL ℝ w).comp (ContinuousLinearMap.apply ℝ E v)
      have h1 := l.integral_comp_comm (integrable_shell (μ := μ) c hs g2 b2)
      have h2 : ⟪wt μ s (fun x => (innerSL ℝ x).smulRight x) c v, w⟫ =
          l (wt μ s (fun x => (innerSL ℝ x).smulRight x) c) := by
        simp [l, real_inner_comm]
      rw [h2, wt, ← h1, wt]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp [l, real_inner_comm]
    have n2 : wt μ s (fun x => (innerSL ℝ x).smulRight (1 : ℝ)) c v =
        wt μ s (fun x => ⟪v, x⟫) c := by
      let l : (E →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ v
      have h1 := l.integral_comp_comm (integrable_shell (μ := μ) c hs g1 b1)
      change l (wt μ s (fun x => (innerSL ℝ x).smulRight (1 : ℝ)) c) = _
      rw [wt, ← h1, wt]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp [l, real_inner_comm]
    have n3 : ⟪mn μ s c, w⟫ = ∫ x, ⟪w, x⟫ ∂ν := by
      have h1 := (innerSL ℝ w).integral_comp_comm ((integrable_tilted_iff (he c) _).mpr hiN)
      rw [real_inner_comm, mn, ← innerSL_apply_apply ℝ, ← h1]
      rfl
    have n4 : wt μ s (fun x => (innerSL ℝ x).smulRight x) c v =
        z • fderiv ℝ (mn μ s) c v + wt μ s (fun x => (innerSL ℝ x).smulRight (1 : ℝ)) c v •
          mn μ s c := by
      have h1 := (dZ c).smul hmd
      have h2 : (fun c => (∫ x, exp (shellTilt c s x) • (1 : ℝ) ∂μ) • mn μ s c) =
          fun c => ∫ x, exp (shellTilt c s x) • x ∂μ := by
        funext c'
        rw [hm]
        change wt μ s (fun _ => (1 : ℝ)) c' • _ = wt μ s (fun x : E => x) c'
        simp only [smul_smul, mul_inv_cancel₀ (hZ c').ne', one_smul]
      have h3 := h1.congr_of_eventuallyEq (.of_forall fun c' => (congrFun h2 c').symm)
      have h4 := congrArg (fun A : E →L[ℝ] E => A v) ((dN c).unique h3)
      simpa [wt, hz] using h4
    have h1 := congrArg (fun u => ⟪u, w⟫) n4
    simp only [inner_add_left, real_inner_smul_left, n1, n2, n3] at h1
    have h2 : C v w = z⁻¹ * wt μ s (fun x => ⟪v, x⟫ * ⟪w, x⟫) c -
        (z⁻¹ * wt μ s (fun x => ⟪v, x⟫) c) * ∫ x, ⟪w, x⟫ ∂ν := by
      simp only [C, hν, tilt_eq, smul_eq_mul, hz]
    rw [h2, h1]
    have := (hZ c).ne'
    rw [← hz] at this
    field_simp
    ring
  have hq (v w : E) (r : ℝ) :
      C (r • v - w) (r • v - w) = r ^ 2 * C v v - 2 * r * C v w + C w w := by
    have e1 : (fun x => ⟪r • v - w, x⟫ * ⟪r • v - w, x⟫) = fun x => r ^ 2 * (⟪v, x⟫ * ⟪v, x⟫) -
        2 * r * (⟪v, x⟫ * ⟪w, x⟫) + ⟪w, x⟫ * ⟪w, x⟫ := by
      funext x
      rw [inner_sub_left, real_inner_smul_left]
      ring
    have e2 : (fun x => ⟪r • v - w, x⟫) = fun x => r * ⟪v, x⟫ - ⟪w, x⟫ := by
      funext x
      rw [inner_sub_left, real_inner_smul_left]
    have j1 : Integrable (fun x => r ^ 2 * (⟪v, x⟫ * ⟪v, x⟫) - 2 * r * (⟪v, x⟫ * ⟪w, x⟫)) ν :=
      ((hl2 v v).const_mul _).sub ((hl2 v w).const_mul _)
    simp only [C]
    rw [e1, e2, integral_add j1 (hl2 w w), integral_sub ((hl2 v v).const_mul _)
      ((hl2 v w).const_mul _), integral_sub ((hl v).const_mul _) (hl w)]
    simp only [integral_const_mul]
    ring
  have hpos (v : E) : 0 ≤ C v v := by
    set e := ∫ x, ⟪v, x⟫ ∂ν with hee
    have h1 : 0 ≤ ∫ x, (⟪v, x⟫ - e) ^ 2 ∂ν := integral_nonneg fun _ => sq_nonneg _
    have e1 : (fun x => (⟪v, x⟫ - e) ^ 2) = fun x => ⟪v, x⟫ * ⟪v, x⟫ - 2 * e * ⟪v, x⟫ + e ^ 2 := by
      funext x; ring
    have j1 : Integrable (fun x => ⟪v, x⟫ * ⟪v, x⟫ - 2 * e * ⟪v, x⟫) ν :=
      (hl2 v v).sub ((hl v).const_mul _)
    rw [e1, integral_add j1 (integrable_const _), integral_sub (hl2 v v) ((hl v).const_mul _),
      integral_const_mul, ← hee] at h1
    simp only [integral_const, probReal_univ, one_smul] at h1
    simp only [C, ← hee]
    linarith
  refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hs.le) fun v => ?_
  set w := fderiv ℝ (mn μ s) c v with hw
  have h1 : ‖w‖ ^ 2 = C v w := by rw [← hcov, ← hw, real_inner_self_eq_norm_sq]
  have h2 : C v w ^ 2 ≤ C v v * C w w := by
    rcases (hpos v).eq_or_lt with h0 | h0
    · have h3 := hpos (((C w w + 1) / (2 * C v w)) • v - w)
      rw [hq, ← h0] at h3
      by_cases h4 : C v w = 0
      · rw [h4, ← h0]; simp
      · have h5 : 2 * ((C w w + 1) / (2 * C v w)) * C v w = C w w + 1 := by field_simp
        linarith
    · have h3 := hpos ((C v w / C v v) • v - w)
      rw [hq] at h3
      field_simp at h3
      nlinarith
  rw [← h1] at h2
  have h3 := hvar v
  have h4 := hvar w
  have h5 : (s * ‖w‖ ^ 2) ^ 2 ≤ ‖v‖ ^ 2 * ‖w‖ ^ 2 := by
    calc (s * ‖w‖ ^ 2) ^ 2 ≤ (s * C v v) * (s * C w w) := by nlinarith [sq_nonneg s]
      _ ≤ _ := mul_le_mul h3 h4 (mul_nonneg hs.le (hpos w)) (sq_nonneg _)
  rcases (norm_nonneg w).eq_or_lt with h0 | h0
  · rw [← h0]; positivity
  · have h6 : (s * ‖w‖) ^ 2 ≤ ‖v‖ ^ 2 := by
      have : 0 < ‖w‖ ^ 2 := by positivity
      nlinarith
    have h7 := (sq_le_sq₀ (by positivity) (norm_nonneg v)).mp h6
    rw [inv_mul_eq_div, le_div_iff₀ hs]
    linarith

/-! ### The Gaussian convolution and its conditional mean -/

/-- For `κ > 0`, the conditional mean of `X` given `X + κ W = y`. -/
private noncomputable def cm (μ : Measure E) (κ : ℝ) (y : E) : E :=
  mn μ (κ ^ 2)⁻¹ ((κ ^ 2)⁻¹ • y)

private lemma pdf_eq (κ : ℝ) (x y : E) :
    MetaMathlibExt.stdGaussianPDFReal (κ⁻¹ • (y - x)) =
      ((√(2 * π)) ^ Fintype.card (Fin n))⁻¹ * exp (-((κ ^ 2)⁻¹ * ‖y‖ ^ 2 / 2)) *
        exp (shellTilt ((κ ^ 2)⁻¹ • y) (κ ^ 2)⁻¹ x) := by
  unfold MetaMathlibExt.stdGaussianPDFReal shellTilt
  rw [mul_assoc, ← exp_add]
  congr 2
  rw [norm_smul, mul_pow, norm_sub_sq_real, real_inner_smul_left, Real.norm_eq_abs, sq_abs, inv_pow]
  ring

private lemma cm_props {p : E → ℝ} (hp : IsLogConcaveDensity p)
    (hd : μ = volume.withDensity (fun x => ENNReal.ofReal (p x))) {κ : ℝ} (hκ : 0 < κ) :
    ContDiff ℝ 1 (cm μ κ) ∧ ∀ y, ‖fderiv ℝ (cm μ κ) y‖ ≤ 1 := by
  have hs : 0 < (κ ^ 2)⁻¹ := by positivity
  obtain ⟨h1, h2⟩ := mean_props hp hd hs
  have h0 (y : E) : HasFDerivAt (fun y : E => (κ ^ 2)⁻¹ • y)
      ((κ ^ 2)⁻¹ • ContinuousLinearMap.id ℝ E) y :=
    ((κ ^ 2)⁻¹ • ContinuousLinearMap.id ℝ E).hasFDerivAt
  have h3 (y : E) : HasFDerivAt (cm μ κ) ((fderiv ℝ (mn μ (κ ^ 2)⁻¹) ((κ ^ 2)⁻¹ • y)).comp
      ((κ ^ 2)⁻¹ • ContinuousLinearMap.id ℝ E)) y :=
    (h1.differentiable one_ne_zero _).hasFDerivAt.comp y (h0 y)
  refine ⟨h1.comp (by fun_prop), fun y => ?_⟩
  rw [(h3 y).fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
  have h4 := (fderiv ℝ (mn μ (κ ^ 2)⁻¹) ((κ ^ 2)⁻¹ • y)).le_of_opNorm_le (h2 _) ((κ ^ 2)⁻¹ • v)
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs, ← mul_assoc, inv_mul_cancel₀ hs.ne'] at h4
  simpa using h4

private lemma cm_lip {p : E → ℝ} (hp : IsLogConcaveDensity p)
    (hd : μ = volume.withDensity (fun x => ENNReal.ofReal (p x))) {κ : ℝ} (hκ : 0 < κ) (x y : E) :
    ‖cm μ κ x - cm μ κ y‖ ≤ ‖x - y‖ := by
  obtain ⟨h1, h2⟩ := cm_props hp hd hκ
  simpa using (convex_univ : Convex ℝ (univ : Set E)).norm_image_sub_le_of_norm_fderiv_le
    (𝕜 := ℝ) (f := cm μ κ) (fun y _ => h1.differentiable one_ne_zero y) (fun y _ => h2 y)
    (mem_univ y) (mem_univ x)

/-- `X - E[X | Y]` is orthogonal to functions of `Y = X + κ W`. -/
private lemma centered {p : E → ℝ} (hp : IsLogConcaveDensity p)
    (hd : μ = volume.withDensity (fun x => ENNReal.ofReal (p x)))
    (h1 : Integrable (fun x => ‖x‖) μ) {κ : ℝ} (hκ : 0 < κ) {Φ : E → E →L[ℝ] ℝ} {M : ℝ}
    (hΦ : Continuous Φ) (hM : ∀ y, ‖Φ y‖ ≤ M) :
    ∫ q : E × E, Φ (q.1 + κ • q.2) (q.1 - cm μ κ (q.1 + κ • q.2)) ∂(μ.prod γ) = 0 := by
  obtain ⟨c1, c2⟩ := cm_props hp hd hκ
  have hlip := cm_lip hp hd hκ
  have hcc := c1.continuous
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hbd (x z : E) : ‖Φ (x + z) (x - cm μ κ (x + z))‖ ≤ M * (‖cm μ κ 0‖ + 2 * ‖x‖ + ‖z‖) := by
    refine ((Φ _).le_of_opNorm_le (hM _) _).trans (mul_le_mul_of_nonneg_left ?_ hM0)
    have h2 := hlip (x + z) 0
    rw [sub_zero] at h2
    have h3 : ‖cm μ κ (x + z)‖ ≤ ‖cm μ κ 0‖ + ‖x + z‖ := by
      linarith [norm_sub_norm_le (cm μ κ (x + z)) (cm μ κ 0)]
    linarith [norm_sub_le x (cm μ κ (x + z)), norm_add_le x z]
  have g1 : Integrable (fun z : E => ‖z‖) γ := by simpa using integrable_norm_pow (n := n) 1
  have hpi : Continuous (MetaMathlibExt.stdGaussianPDFReal (ι := Fin n)) := by
    unfold MetaMathlibExt.stdGaussianPDFReal; fun_prop
  let G (x y : E) : ℝ := MetaMathlibExt.stdGaussianPDFReal (κ⁻¹ • (y - x)) * Φ y (x - cm μ κ y)
  have hGc : Continuous (Function.uncurry G) := by
    unfold G Function.uncurry
    fun_prop
  have hGi : Integrable (Function.uncurry G) (μ.prod volume) := by
    have hmp := measurePreserving_prod_add μ (volume : Measure E)
    rw [← hmp.integrable_comp hGc.aestronglyMeasurable]
    have k1 : Integrable (fun z : E => MetaMathlibExt.stdGaussianPDFReal (κ⁻¹ • z)) := by
      have := integrable_gauss (n := n) (integrable_const (1 : ℝ))
      simp only [mul_one] at this
      exact this.comp_smul (inv_ne_zero hκ.ne')
    have k2 : Integrable (fun z : E => MetaMathlibExt.stdGaussianPDFReal (κ⁻¹ • z) * ‖z‖) := by
      have h2 := ((integrable_gauss (n := n) g1).comp_smul (inv_ne_zero hκ.ne')).const_mul κ
      refine h2.congr (ae_of_all _ fun z => ?_)
      simp only [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hκ]
      field_simp
    have k3 := (((integrable_const ‖cm μ κ 0‖).add (h1.const_mul 2)).mul_prod k1).add
      ((integrable_const (1 : ℝ)).mul_prod (μ := μ) k2)
    refine (k3.const_mul M).mono' (hGc.comp (by fun_prop)).aestronglyMeasurable
      (ae_of_all _ fun q => ?_)
    simp only [Function.comp_apply, Function.uncurry, G, add_sub_cancel_left, Pi.add_apply]
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (MetaMathlibExt.stdGaussianPDFReal_nonneg _)]
    refine (mul_le_mul_of_nonneg_left (hbd q.1 q.2)
      (MetaMathlibExt.stdGaussianPDFReal_nonneg _)).trans (le_of_eq ?_)
    ring
  have hz (y : E) : ∫ x, G x y ∂μ = 0 := by
    have hs : 0 < (κ ^ 2)⁻¹ := by positivity
    have hb2 (x : E) : 1 + ‖x‖ ≤ (1 + ‖x‖) ^ 2 :=
      le_self_pow₀ (by linarith [norm_nonneg x]) two_ne_zero
    set c := (κ ^ 2)⁻¹ • y with hc
    have i0 := integrable_shell (μ := μ) c hs (f := fun _ => (1 : ℝ)) continuous_const
      fun x => (by simp : ‖(1 : ℝ)‖ ≤ 1 + ‖x‖).trans (hb2 x)
    have i1 := integrable_shell (μ := μ) c hs (f := fun x : E => x) continuous_id
      fun x => (by linarith : ‖x‖ ≤ 1 + ‖x‖).trans (hb2 x)
    have hZ : wt μ (κ ^ 2)⁻¹ (fun _ => (1 : ℝ)) c ≠ 0 := by
      have := integral_exp_pos (μ := μ) (f := shellTilt c (κ ^ 2)⁻¹) (by simpa using i0)
      simpa [wt] using this.ne'
    have h2 : (fun x => G x y) = fun x => (((√(2 * π)) ^ Fintype.card (Fin n))⁻¹ *
        exp (-((κ ^ 2)⁻¹ * ‖y‖ ^ 2 / 2))) * Φ y (exp (shellTilt c (κ ^ 2)⁻¹ x) • x -
          (exp (shellTilt c (κ ^ 2)⁻¹ x) • (1 : ℝ)) • cm μ κ y) := by
      funext x
      simp only [G, pdf_eq κ, map_sub, map_smul, smul_eq_mul, mul_one, hc]
      ring
    have h3 := (Φ y).integral_comp_comm (i1.sub (i0.smul_const (cm μ κ y)))
    simp only [Pi.sub_apply] at h3
    rw [h2, integral_const_mul, h3, integral_sub i1 (i0.smul_const _), integral_smul_const]
    have h4 : (∫ x, exp (shellTilt c (κ ^ 2)⁻¹ x) • (1 : ℝ) ∂μ) • cm μ κ y =
        ∫ x, exp (shellTilt c (κ ^ 2)⁻¹ x) • x ∂μ := by
      change wt μ (κ ^ 2)⁻¹ (fun _ => (1 : ℝ)) c • mn μ (κ ^ 2)⁻¹ c = wt μ (κ ^ 2)⁻¹ (fun x => x) c
      rw [mn, tilt_eq, smul_smul, mul_inv_cancel₀ hZ, one_smul]
    rw [h4, sub_self, map_zero, mul_zero]
  have hψ : Integrable (fun q : E × E => Φ (q.1 + κ • q.2) (q.1 - cm μ κ (q.1 + κ • q.2)))
      (μ.prod γ) := by
    have k1 := ((((integrable_const ‖cm μ κ 0‖).add (h1.const_mul 2)).comp_fst γ).add
      ((g1.const_mul κ).comp_snd μ)).const_mul M
    refine k1.mono' (by fun_prop : Continuous _).aestronglyMeasurable (ae_of_all _ fun q => ?_)
    refine (hbd q.1 (κ • q.2)).trans (le_of_eq ?_)
    simp [norm_smul, abs_of_pos hκ]
  have hin (x : E) : ∫ w, Φ (x + κ • w) (x - cm μ κ (x + κ • w)) ∂γ =
      |(κ ^ Module.finrank ℝ E)⁻¹| * ∫ y, G x y := by
    rw [integral_gauss, ← integral_add_left_eq_self (fun y => G x y) x, ← smul_eq_mul,
      ← Measure.integral_comp_smul]
    refine integral_congr_ae (ae_of_all _ fun w => ?_)
    simp only [G, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hκ.ne', one_smul]
  rw [integral_prod _ hψ]
  simp only [hin]
  rw [integral_const_mul, integral_integral_swap hGi]
  simp [hz]

/-! ### The chain attached to a Gaussian convolution -/

/-- The law of `X + κ W`, where `X` has law `μ` and `W` is standard Gaussian. -/
private noncomputable def conv (μ : Measure E) (κ : ℝ) : Measure E :=
  (μ.prod γ).map fun q => q.1 + κ • q.2

private lemma conv_prob (κ : ℝ) : IsProbabilityMeasure (conv μ κ) :=
  (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance

private lemma integral_conv' {κ : ℝ} {f : E → ℝ} {M : ℝ} (hf : Continuous f)
    (hM : ∀ x, |f x| ≤ M) : ∫ y, f y ∂conv μ κ = ∫ x, ∫ w, f (x + κ • w) ∂γ ∂μ := by
  rw [conv, integral_map (by fun_prop) hf.aestronglyMeasurable, integral_prod]
  exact (integrable_const M).mono' (by fun_prop : Continuous _).aestronglyMeasurable
    (ae_of_all _ fun q => hM _)

private lemma sq_integral_le {ν : Measure E} [IsProbabilityMeasure ν] {u : E → ℝ} {M : ℝ}
    (hc : Continuous u) (hM : ∀ x, |u x| ≤ M) (c : ℝ) :
    (∫ x, u x ^ 2 ∂ν) - (∫ x, u x ∂ν) ^ 2 ≤ ∫ x, (u x - c) ^ 2 ∂ν := by
  have i1 := integrable_bdd (ν := ν) hc hM
  have i2 : Integrable (fun x => u x ^ 2) ν := integrable_bdd (M := M ^ 2) (by fun_prop) fun x => by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hM x) 2
  have i3 : Integrable (fun x => u x ^ 2 - 2 * c * u x) ν := i2.sub (i1.const_mul _)
  have e1 : (fun x => (u x - c) ^ 2) = fun x => u x ^ 2 - 2 * c * u x + c ^ 2 := by
    funext x; ring
  rw [e1, integral_add i3 (integrable_const _), integral_sub i2 (i1.const_mul _),
    integral_const_mul]
  simp only [integral_const, probReal_univ, one_smul]
  nlinarith [sq_nonneg ((∫ x, u x ∂ν) - c)]

private lemma gs_fderiv_apply {σ : ℝ} (hσ : 0 < σ) {h : E → ℝ} (hh : ContDiff ℝ 1 h) {L : ℝ}
    (hL : ∀ x, ‖fderiv ℝ h x‖ ≤ L) (u w : E) :
    fderiv ℝ (gs σ h) u w = σ⁻¹ * ∫ z, h (u + σ • z) * ⟪z, w⟫ ∂γ := by
  have h1 := stp_score (σ := σ) (T := fun x : E => x) contDiff_id hh hL u w
  have h2 : fderiv ℝ (fun x : E => x) u w = w := by simp
  rw [h2] at h1
  rw [← h1]
  have h3 : stp σ (fun x : E => x) h = gs σ h := rfl
  rw [h3]
  field_simp

/-- Second-order Taylor estimate for a Gaussian smoothing. -/
private lemma gs_taylor {σ : ℝ} (hσ : 0 < σ) {h : E → ℝ} (hh : ContDiff ℝ 1 h) {L : ℝ}
    (hL : ∀ x, ‖fderiv ℝ h x‖ ≤ L) (h1 : ∀ x, |h x| ≤ 1) (u v : E) :
    |gs σ h (u + v) - gs σ h u - fderiv ℝ (gs σ h) u v| ≤
      (∫ z : E, ‖z‖ ∂γ) * L / σ * ‖v‖ ^ 2 := by
  have hc := hh.continuous
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL 0)
  have g1 : Integrable (fun z : E => ‖z‖) γ := by simpa using integrable_norm_pow (n := n) 1
  set c := ∫ z : E, ‖z‖ ∂γ with hcdef
  have hc0 : 0 ≤ c := integral_nonneg fun _ => norm_nonneg _
  have hlip (x y : E) : |h x - h y| ≤ L * ‖x - y‖ :=
    (convex_univ : Convex ℝ (univ : Set E)).norm_image_sub_le_of_norm_fderiv_le
      (𝕜 := ℝ) (f := h) (fun y _ => hh.differentiable one_ne_zero y) (fun y _ => hL y)
      (mem_univ y) (mem_univ x)
  have hi (x w : E) : Integrable (fun z => h (x + σ • z) * ⟪z, w⟫) γ := by
    refine (g1.mul_const ‖w‖).mono' (by fun_prop : Continuous _).aestronglyMeasurable
      (ae_of_all _ fun z => ?_)
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (h1 _)).trans (norm_inner_le_norm z w)
  have hd (x : E) : ‖fderiv ℝ (gs σ h) x - fderiv ℝ (gs σ h) u‖ ≤ c * L / σ * ‖x - u‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
    rw [sub_apply, gs_fderiv_apply hσ hh hL, gs_fderiv_apply hσ hh hL,
      ← mul_sub, ← integral_sub (hi x w) (hi u w), norm_mul, Real.norm_eq_abs, abs_inv,
      abs_of_pos hσ]
    have h2 : ‖∫ z, (h (x + σ • z) * ⟪z, w⟫ - h (u + σ • z) * ⟪z, w⟫) ∂γ‖ ≤
        ∫ z : E, L * ‖x - u‖ * ‖w‖ * ‖z‖ ∂γ := by
      refine norm_integral_le_of_norm_le (g1.const_mul _) (ae_of_all _ fun z => ?_)
      rw [← sub_mul, norm_mul]
      have h3 := hlip (x + σ • z) (u + σ • z)
      rw [add_sub_add_right_eq_sub] at h3
      calc _ ≤ (L * ‖x - u‖) * (‖z‖ * ‖w‖) :=
            mul_le_mul h3 (norm_inner_le_norm z w) (norm_nonneg _) (by positivity)
        _ = _ := by ring
    rw [integral_const_mul] at h2
    calc σ⁻¹ * _ ≤ σ⁻¹ * (L * ‖x - u‖ * ‖w‖ * c) :=
          mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hσ.le)
      _ = _ := by ring
  have h2 := (convex_closedBall u ‖v‖).norm_image_sub_le_of_norm_fderiv_le' (𝕜 := ℝ)
    (f := gs σ h) (φ := fderiv ℝ (gs σ h) u) (C := c * L / σ * ‖v‖) (x := u) (y := u + v)
    (fun y _ => (gs_contDiff hh hL σ).differentiable one_ne_zero y)
    (fun y hy => (hd y).trans (mul_le_mul_of_nonneg_left (by simpa [dist_eq_norm] using hy)
      (by positivity))) (by simp) (by simp)
  rw [add_sub_cancel_left, Real.norm_eq_abs] at h2
  exact h2.trans (le_of_eq (by ring))

/-- The drift of the chain. -/
private noncomputable def dr (μ : Measure E) (κ t : ℝ) (y : E) : E :=
  cos t • y + (1 - cos t) • cm μ κ y

private lemma dr_props {p : E → ℝ} (hp : IsLogConcaveDensity p)
    (hd : μ = volume.withDensity (fun x => ENNReal.ofReal (p x))) {κ : ℝ} (hκ : 0 < κ) {t : ℝ}
    (ht : 0 ≤ cos t) : ContDiff ℝ 1 (dr μ κ t) ∧ ∀ y, ‖fderiv ℝ (dr μ κ t) y‖ ≤ 1 := by
  obtain ⟨h1, h2⟩ := cm_props hp hd hκ
  have h3 (y : E) : HasFDerivAt (dr μ κ t) (cos t • ContinuousLinearMap.id ℝ E +
      (1 - cos t) • fderiv ℝ (cm μ κ) y) y :=
    (cos t • ContinuousLinearMap.id ℝ E).hasFDerivAt.add
      ((h1.differentiable one_ne_zero y).hasFDerivAt.const_smul (1 - cos t))
  refine ⟨(contDiff_id.const_smul _).add (h1.const_smul _), fun y => ?_⟩
  rw [(h3 y).fderiv]
  refine (norm_add_le _ _).trans ?_
  have h4 : 0 ≤ 1 - cos t := by linarith [cos_le_one t]
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ht, abs_of_nonneg h4]
  have h5 := mul_le_mul_of_nonneg_left
    (ContinuousLinearMap.norm_id_le : ‖ContinuousLinearMap.id ℝ E‖ ≤ 1) ht
  have h6 := mul_le_mul_of_nonneg_left (h2 y) h4
  linarith

private lemma norm_fderiv_id_le (y : E) : ‖fderiv ℝ (fun x : E => x) y‖ ≤ 1 := by
  rw [fderiv_fun_id]
  exact ContinuousLinearMap.norm_id_le

private lemma scaled_fderiv {f : E → ℝ} (hf : ContDiff ℝ 1 f) {κ : ℝ} (hκ : 0 < κ) (x w : E) :
    ‖fderiv ℝ (fun w => f (x + κ • w)) w‖ = κ * ‖fderiv ℝ f (x + κ • w)‖ := by
  rw [fderiv_shift hf, norm_smul, Real.norm_eq_abs, abs_of_pos hκ]

/-- The cost of one step, for a frozen base point. -/
private lemma step_cost {f h : E → ℝ} (hf : ContDiff ℝ 1 f) (hh : ContDiff ℝ 1 h) {D l κ t : ℝ}
    (hκ : 0 < κ) (hf1 : ∀ x, |f x| ≤ 1) (hh1 : ∀ x, |h x| ≤ 1) (hD : ∀ x, ‖fderiv ℝ f x‖ ≤ D)
    (hl : ∀ x, ‖fderiv ℝ h x‖ ≤ l) (ht0 : 0 ≤ t) (ht : t ≤ π / 2) (x : E) :
    (∫ w, f (x + κ • w) * h (x + κ • w) ∂γ) -
      ∫ w, f (x + κ • w) * gs (κ * sin t) h (x + (κ * cos t) • w) ∂γ ≤
      (1 - cos t) * κ ^ 2 * l * ∫ w, ‖fderiv ℝ f (x + κ • w)‖ ∂γ := by
  have hcf := hf.continuous
  have hch := hh.continuous
  have h1 := rotation_le (f := fun w => f (x + κ • w)) (h := fun w => h (x + κ • w))
    (hf.comp (by fun_prop)) (hh.comp (by fun_prop)) (M := 1) (D := κ * D) (L := κ * l)
    (fun w => hf1 _)
    (fun w => by rw [scaled_fderiv hf hκ]; exact mul_le_mul_of_nonneg_left (hD _) hκ.le)
    (fun w => by rw [scaled_fderiv hh hκ]; exact mul_le_mul_of_nonneg_left (hl _) hκ.le) ht0 ht
  simp only [scaled_fderiv hf hκ, integral_const_mul] at h1
  have h2 : ∫ q : E × E, f (x + κ • q.1) * h (x + κ • q.1) ∂(Measure.prod γ γ) =
      ∫ w, f (x + κ • w) * h (x + κ • w) ∂γ := by
    simpa using integral_fun_fst (μ := γ) (ν := γ) (fun w : E => f (x + κ • w) * h (x + κ • w))
  have h3 : ∫ q : E × E, f (x + κ • q.1) * h (x + κ • (cos t • q.1 + sin t • q.2))
      ∂(Measure.prod γ γ) = ∫ w, f (x + κ • w) * gs (κ * sin t) h (x + (κ * cos t) • w) ∂γ := by
    rw [integral_prod]
    · refine integral_congr_ae (ae_of_all _ fun w => ?_)
      simp only [gs]
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      simp only [smul_add, smul_smul, add_assoc]
    · refine (integrable_const (1 : ℝ)).mono' (by fun_prop : Continuous _).aestronglyMeasurable
        (ae_of_all _ fun q => ?_)
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hf1 _)).trans (hh1 _)
  rw [h2, h3] at h1
  linarith

/-- For `κ > 0`, the mean squared distance between `X` and its conditional mean `cm μ κ` given
`X + κ W`. -/
private noncomputable def dev (μ : Measure E) (κ : ℝ) : ℝ :=
  ∫ q : E × E, ‖q.1 - cm μ κ (q.1 + κ • q.2)‖ ^ 2 ∂(μ.prod γ)

private lemma conv_step {p : E → ℝ} (hp : IsLogConcaveDensity p)
    (hd : μ = volume.withDensity (fun x => ENNReal.ofReal (p x)))
    (hm1 : Integrable (fun x => ‖x‖) μ) (hm2 : Integrable (fun x => ‖x‖ ^ 2) μ)
    {κ t L : ℝ} (hκ : 0 < κ) (ht0 : 0 < t) (ht : t ≤ π / 2) {f h : E → ℝ}
    (hf : ContDiff ℝ 1 f) (hh : ContDiff ℝ 1 h) (hf1 : ∀ x, |f x| ≤ 1) (hh1 : ∀ x, |h x| ≤ 1)
    (hD : ∀ x, ‖fderiv ℝ f x‖ ≤ 2 * L) (hL : ∀ x, ‖fderiv ℝ h x‖ ≤ 2 * L) (l : ℝ)
    (hl : ∀ x, ‖fderiv ℝ h x‖ ≤ l) :
    (∫ x, f x * h x ∂conv μ κ) - ∫ x, f x * stp (κ * sin t) (dr μ κ t) h x ∂conv μ κ ≤
      (1 - cos t) * κ ^ 2 * l * (∫ x, ‖fderiv ℝ f x‖ ∂conv μ κ) +
        (∫ z : E, ‖z‖ ∂γ) * (2 * L) / (κ * sin t) * (1 - cos t) ^ 2 * dev μ κ := by
  have hcf := hf.continuous
  have hch := hh.continuous
  have hcf' : Continuous (fderiv ℝ f) := hf.continuous_fderiv one_ne_zero
  have hs : 0 < sin t := sin_pos_of_pos_of_lt_pi ht0 (by linarith [pi_pos])
  have hσ : 0 < κ * sin t := by positivity
  have hcos : 0 ≤ cos t := cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [pi_pos]) ht
  have hcos1 : 0 ≤ 1 - cos t := by linarith [cos_le_one t]
  have hL0 : 0 ≤ 2 * L := (norm_nonneg _).trans (hL 0)
  obtain ⟨hT, hT1⟩ := dr_props hp hd hκ hcos
  obtain ⟨c1, c2⟩ := cm_props hp hd hκ
  have hcc := c1.continuous
  have hcT := hT.continuous
  set σ := κ * sin t with hσd
  set G := gs σ h with hG
  have hGd := gs_contDiff hh hL σ
  have hGc := hGd.continuous
  have hGc' : Continuous (fderiv ℝ G) := hGd.continuous_fderiv one_ne_zero
  have hG1 (x : E) : |G x| ≤ 1 := stp_abs_le (T := fun x : E => x) hh1 x
  have hGL (x : E) : ‖fderiv ℝ G x‖ ≤ 2 * L :=
    stp_fderiv_le (T := fun x : E => x) contDiff_id norm_fderiv_id_le hh hL x
  have b1 (x y : E) : |f x * h y| ≤ 1 := by
    rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) (hf1 x)).trans (hh1 y)
  have b2 (x y : E) : |f x * G y| ≤ 1 := by
    rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) (hf1 x)).trans (hG1 y)
  let P := μ.prod γ
  have bp {u : E × E → ℝ} {M : ℝ} (hu : Continuous u) (hM : ∀ q, |u q| ≤ M) : Integrable u P :=
    (integrable_const M).mono' hu.aestronglyMeasurable (ae_of_all _ hM)
  have j1 : Integrable (fun q : E × E => f (q.1 + κ • q.2) * h (q.1 + κ • q.2)) P :=
    bp (by fun_prop) fun q => b1 _ _
  have j2 : Integrable (fun q : E × E => f (q.1 + κ • q.2) * G (q.1 + (κ * cos t) • q.2)) P :=
    bp (by fun_prop) fun q => b2 _ _
  have j3 : Integrable (fun q : E × E => ‖fderiv ℝ f (q.1 + κ • q.2)‖) P :=
    bp (by fun_prop) fun q => by rw [abs_norm]; exact hD _
  have hA : (∫ x, f x * h x ∂conv μ κ) -
      ∫ q : E × E, f (q.1 + κ • q.2) * G (q.1 + (κ * cos t) • q.2) ∂P ≤
      (1 - cos t) * κ ^ 2 * l * ∫ x, ‖fderiv ℝ f x‖ ∂conv μ κ := by
    rw [integral_conv' (by fun_prop) (fun x => b1 x x), integral_prod _ j2,
      integral_conv' (M := 2 * L) (by fun_prop) (fun x => by rw [abs_norm]; exact hD x),
      ← integral_const_mul, ← integral_sub j1.integral_prod_left j2.integral_prod_left]
    exact integral_mono (j1.integral_prod_left.sub j2.integral_prod_left)
      (j3.integral_prod_left.const_mul _) fun x => step_cost hf hh hκ hf1 hh1 hD hl ht0.le ht x
  let Φ (y : E) : E →L[ℝ] ℝ := ((1 - cos t) * f y) • fderiv ℝ G (dr μ κ t y)
  have hΦc : Continuous Φ := by unfold Φ; fun_prop
  have hΦb (y : E) : ‖Φ y‖ ≤ (1 - cos t) * (2 * L) := by
    simp only [Φ]
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hcos1, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hcos1
    exact (mul_le_of_le_one_left (norm_nonneg _) (hf1 y)).trans (hGL _)
  have hcen := centered hp hd hm1 hκ hΦc hΦb
  have g1 : Integrable (fun z : E => ‖z‖) γ := by simpa using integrable_norm_pow (n := n) 1
  have g2 : Integrable (fun z : E => ‖z‖ ^ 2) γ := integrable_norm_pow (n := n) 2
  have hdevb (q : E × E) : ‖q.1 - cm μ κ (q.1 + κ • q.2)‖ ≤
      ‖cm μ κ 0‖ + 2 * ‖q.1‖ + κ * ‖q.2‖ := by
    have h2 := cm_lip hp hd hκ (q.1 + κ • q.2) 0
    rw [sub_zero] at h2
    have h4 := norm_add_le q.1 (κ • q.2)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hκ] at h4
    linarith [norm_sub_le q.1 (cm μ κ (q.1 + κ • q.2)),
      norm_sub_norm_le (cm μ κ (q.1 + κ • q.2)) (cm μ κ 0)]
  have j5 : Integrable (fun q : E × E => ‖q.1 - cm μ κ (q.1 + κ • q.2)‖ ^ 2) P := by
    have k1 : Integrable (fun q : E × E => 3 * (‖cm μ κ 0‖ ^ 2 + 4 * ‖q.1‖ ^ 2 +
        κ ^ 2 * ‖q.2‖ ^ 2)) P :=
      (((integrable_const _).add ((hm2.comp_fst γ).const_mul 4)).add
        ((g2.comp_snd μ).const_mul (κ ^ 2))).const_mul 3
    refine k1.mono' (by fun_prop : Continuous _).aestronglyMeasurable (ae_of_all _ fun q => ?_)
    rw [norm_pow, norm_norm]
    refine (pow_le_pow_left₀ (norm_nonneg _) (hdevb q) 2).trans ?_
    nlinarith [sq_nonneg (‖cm μ κ 0‖ - 2 * ‖q.1‖), sq_nonneg (‖cm μ κ 0‖ - κ * ‖q.2‖),
      sq_nonneg (2 * ‖q.1‖ - κ * ‖q.2‖)]
  have j4 : Integrable (fun q : E × E => Φ (q.1 + κ • q.2) (q.1 - cm μ κ (q.1 + κ • q.2))) P := by
    have k1 : Integrable (fun q : E × E => (1 - cos t) * (2 * L) *
        (1 + ‖q.1 - cm μ κ (q.1 + κ • q.2)‖ ^ 2)) P :=
      ((integrable_const (1 : ℝ)).add j5).const_mul _
    refine k1.mono' (by fun_prop : Continuous _).aestronglyMeasurable (ae_of_all _ fun q => ?_)
    refine ((Φ _).le_of_opNorm_le (hΦb _) _).trans
      (mul_le_mul_of_nonneg_left ?_ (by positivity))
    nlinarith [sq_nonneg (‖q.1 - cm μ κ (q.1 + κ • q.2)‖ - 1)]
  have j6 : Integrable (fun q : E × E => f (q.1 + κ • q.2) * G (dr μ κ t (q.1 + κ • q.2))) P :=
    bp (by fun_prop) fun q => b2 _ _
  set c := (∫ z : E, ‖z‖ ∂γ) * (2 * L) / σ with hc
  have hc0 : 0 ≤ c := by
    have : 0 ≤ ∫ z : E, ‖z‖ ∂γ := integral_nonneg fun _ => norm_nonneg _
    positivity
  have hB : ∫ q : E × E, f (q.1 + κ • q.2) * G (q.1 + (κ * cos t) • q.2) ∂P ≤
      (∫ x, f x * stp σ (dr μ κ t) h x ∂conv μ κ) + c * (1 - cos t) ^ 2 * dev μ κ := by
    have e1 : ∫ x, f x * stp σ (dr μ κ t) h x ∂conv μ κ =
        ∫ q : E × E, f (q.1 + κ • q.2) * G (dr μ κ t (q.1 + κ • q.2)) ∂P := by
      rw [conv, integral_map (by fun_prop)]
      · rfl
      · exact (hcf.mul (hGc.comp hcT)).aestronglyMeasurable
    have e2 : ∫ q : E × E, (f (q.1 + κ • q.2) * G (dr μ κ t (q.1 + κ • q.2)) +
        Φ (q.1 + κ • q.2) (q.1 - cm μ κ (q.1 + κ • q.2)) +
        c * (1 - cos t) ^ 2 * ‖q.1 - cm μ κ (q.1 + κ • q.2)‖ ^ 2) ∂P =
        (∫ x, f x * stp σ (dr μ κ t) h x ∂conv μ κ) + c * (1 - cos t) ^ 2 * dev μ κ := by
      have k1 : Integrable (fun q : E × E => f (q.1 + κ • q.2) * G (dr μ κ t (q.1 + κ • q.2)) +
        Φ (q.1 + κ • q.2) (q.1 - cm μ κ (q.1 + κ • q.2))) P := j6.add j4
      rw [integral_add k1 (j5.const_mul _), integral_add j6 j4, hcen, integral_const_mul, e1,
        add_zero]
      rfl
    rw [← e2]
    refine integral_mono j2 ((j6.add j4).add (j5.const_mul _)) fun q => ?_
    set y := q.1 + κ • q.2 with hy
    set v := (1 - cos t) • (q.1 - cm μ κ y) with hv
    have e3 : q.1 + (κ * cos t) • q.2 = dr μ κ t y + v := by
      rw [hv, dr, hy]
      module
    have h2 := gs_taylor hσ hh hL hh1 (dr μ κ t y) v
    rw [← hG, ← hc, ← e3] at h2
    have h3 : ‖v‖ ^ 2 = (1 - cos t) ^ 2 * ‖q.1 - cm μ κ y‖ ^ 2 := by
      rw [hv, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    rw [h3] at h2
    have h4 : Φ y (q.1 - cm μ κ y) = f y * fderiv ℝ G (dr μ κ t y) v := by
      simp only [Φ, hv, smul_apply, map_smul, smul_eq_mul]
      ring
    simp only [h4]
    set A := G (q.1 + (κ * cos t) • q.2) - G (dr μ κ t y) - fderiv ℝ G (dr μ κ t y) v with hAd
    have h5 : f y * A ≤ c * ((1 - cos t) ^ 2 * ‖q.1 - cm μ κ y‖ ^ 2) := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hf1 y)).trans h2
    have h6 : f y * A = f y * G (q.1 + (κ * cos t) • q.2) - f y * G (dr μ κ t y) -
        f y * fderiv ℝ G (dr μ κ t y) v := by rw [hAd]; ring
    linarith
  linarith

/-- The Poincare inequality passes to the Gaussian convolution up to a small error. -/
private lemma conv_poincare {C L κ : ℝ} (hC : 0 ≤ C) (hκ : 0 < κ)
    (hP : ∀ h : E → ℝ, ContDiff ℝ 1 h → (∀ x, |h x| ≤ 1) → (∀ x, ‖fderiv ℝ h x‖ ≤ L) →
      vr μ h ≤ C * ∫ x, ‖fderiv ℝ h x‖ ^ 2 ∂μ)
    {h : E → ℝ} (hh : ContDiff ℝ 1 h) (hh1 : ∀ x, |h x| ≤ 1) (hL : ∀ x, ‖fderiv ℝ h x‖ ≤ L) :
    vr (conv μ κ) h ≤ C * (∫ x, ‖fderiv ℝ h x‖ ^ 2 ∂conv μ κ) +
      L ^ 2 * κ ^ 2 * ∫ z : E, ‖z‖ ^ 2 ∂γ := by
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL 0)
  have hc := hh.continuous
  have hc' : Continuous (fderiv ℝ h) := hh.continuous_fderiv one_ne_zero
  have g2 : Integrable (fun z : E => ‖z‖ ^ 2) γ := integrable_norm_pow (n := n) 2
  set G := gs κ h with hG
  have hGd := gs_contDiff hh hL κ
  have hGc := hGd.continuous
  have hGc' : Continuous (fderiv ℝ G) := hGd.continuous_fderiv one_ne_zero
  have hG1 (x : E) : |G x| ≤ 1 := stp_abs_le (T := fun x : E => x) hh1 x
  have hGL (x : E) : ‖fderiv ℝ G x‖ ≤ L :=
    stp_fderiv_le (T := fun x : E => x) contDiff_id norm_fderiv_id_le hh hL x
  have hlip (x y : E) : |h x - h y| ≤ L * ‖x - y‖ :=
    (convex_univ : Convex ℝ (univ : Set E)).norm_image_sub_le_of_norm_fderiv_le
      (𝕜 := ℝ) (f := h) (fun y _ => hh.differentiable one_ne_zero y) (fun y _ => hL y)
      (mem_univ y) (mem_univ x)
  have sq1 (u : E → ℝ) (hu : ∀ x, |u x| ≤ 1) (x : E) : |u x ^ 2| ≤ 1 := by
    rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (hu x)
  have sqL (x : E) : |‖fderiv ℝ h x‖ ^ 2| ≤ L ^ 2 := by
    rw [abs_pow, abs_norm]; exact pow_le_pow_left₀ (norm_nonneg _) (hL x) 2
  set c := ∫ z : E, ‖z‖ ^ 2 ∂γ with hcd
  have h1 (x : E) : ∫ w, h (x + κ • w) ^ 2 ∂γ ≤ G x ^ 2 + L ^ 2 * κ ^ 2 * c := by
    have h2 := sq_integral_le (ν := γ) (u := fun w => h (x + κ • w)) (by fun_prop)
      (fun w => hh1 _) (h x)
    have h3 : ∫ w, (h (x + κ • w) - h x) ^ 2 ∂γ ≤ ∫ w : E, L ^ 2 * κ ^ 2 * ‖w‖ ^ 2 ∂γ := by
      refine integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) (g2.const_mul _)
        (ae_of_all _ fun w => ?_)
      have h4 := hlip (x + κ • w) x
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hκ] at h4
      have h5 := pow_le_pow_left₀ (abs_nonneg _) h4 2
      rw [sq_abs] at h5
      exact h5.trans (le_of_eq (by ring))
    rw [integral_const_mul] at h3
    change _ - G x ^ 2 ≤ _ at h2
    linarith
  have h2 (x : E) : ‖fderiv ℝ G x‖ ^ 2 ≤ ∫ w, ‖fderiv ℝ h (x + κ • w)‖ ^ 2 ∂γ := by
    have h3 := sq_integral_le (ν := γ) (u := fun w => ‖fderiv ℝ h (x + κ • w)‖) (M := L)
      (by fun_prop) (fun w => by rw [abs_norm]; exact hL _)
      (∫ w, ‖fderiv ℝ h (x + κ • w)‖ ∂γ)
    have h4 : (∫ w, ‖fderiv ℝ h (x + κ • w)‖ ∂γ) ^ 2 ≤ ∫ w, ‖fderiv ℝ h (x + κ • w)‖ ^ 2 ∂γ := by
      have := vr_nonneg (ν := γ) (h := fun w => ‖fderiv ℝ h (x + κ • w)‖) (M := L)
        (by fun_prop) (fun w => by rw [abs_norm]; exact hL _)
      unfold vr at this
      linarith
    refine le_trans (pow_le_pow_left₀ (norm_nonneg _) ?_ 2) h4
    rw [hG, (gs_hasFDerivAt hh hL κ x).fderiv]
    exact norm_integral_le_integral_norm _
  let P := μ.prod γ
  have bp {u : E × E → ℝ} {M : ℝ} (hu : Continuous u) (hM : ∀ q, |u q| ≤ M) : Integrable u P :=
    (integrable_const M).mono' hu.aestronglyMeasurable (ae_of_all _ hM)
  have j1 : Integrable (fun q : E × E => h (q.1 + κ • q.2) ^ 2) P :=
    bp (by fun_prop) fun q => sq1 h hh1 _
  have j2 : Integrable (fun q : E × E => ‖fderiv ℝ h (q.1 + κ • q.2)‖ ^ 2) P :=
    bp (by fun_prop) fun q => sqL _
  have iG : Integrable (fun x => G x ^ 2) μ := integrable_bdd (by fun_prop) (sq1 G hG1)
  have h3 : vr (conv μ κ) h ≤ vr μ G + L ^ 2 * κ ^ 2 * c := by
    unfold vr
    rw [integral_conv' (by fun_prop) (sq1 h hh1), integral_conv' hc hh1]
    have h4 : ∫ x, ∫ w, h (x + κ • w) ^ 2 ∂γ ∂μ ≤ ∫ x, (G x ^ 2 + L ^ 2 * κ ^ 2 * c) ∂μ :=
      integral_mono j1.integral_prod_left (iG.add (integrable_const _)) h1
    rw [integral_add iG (integrable_const _)] at h4
    simp only [integral_const, probReal_univ, one_smul] at h4
    change _ - (∫ x, G x ∂μ) ^ 2 ≤ _
    linarith
  have h4 := hP G hGd hG1 hGL
  have h5 : ∫ x, ‖fderiv ℝ G x‖ ^ 2 ∂μ ≤ ∫ x, ‖fderiv ℝ h x‖ ^ 2 ∂conv μ κ := by
    rw [integral_conv' (by fun_prop) sqL]
    refine integral_mono (integrable_bdd (M := L ^ 2) (by fun_prop) fun x => ?_)
      j2.integral_prod_left h2
    rw [abs_pow, abs_norm]
    exact pow_le_pow_left₀ (norm_nonneg _) (hGL x) 2
  have h6 := mul_le_mul_of_nonneg_left h5 hC
  linarith

/-! ### Passage to the limit -/

/-- The limit of the chain estimate as the number of steps grows. -/
private lemma chain_limit {V I C s κ L B e' : ℝ} (hC : 0 < C) (hs : 0 < s) (hκ : 0 < κ)
    (h : ∀ᶠ N : ℕ in atTop, ∀ a, a = 1 - √(1 - s / (κ ^ 2 * N)) →
      V - √(V * ((C / (C + √(s / N) ^ 2)) ^ N * V + 3 * (B / √(s / N) * a ^ 2) * N + e')) ≤
        a * κ ^ 2 * (L + √(2 / π) / √(s / N) * (2 * √N)) * I +
          2 * N * (B / √(s / N) * a ^ 2)) :
    V - √(V * (exp (-(s / C)) * V + e')) ≤ √(2 / π) * √s * I := by
  let a (N : ℕ) := 1 - √(1 - s / (κ ^ 2 * N))
  let w (N : ℕ) := (N : ℝ) * a N
  have hsq : 0 < √s := sqrt_pos.mpr hs
  have hss : √s * √s = s := mul_self_sqrt hs.le
  have ti : Tendsto (fun N : ℕ => (N : ℝ)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_nhds_zero_nat
  have tx : Tendsto (fun N : ℕ => s / (κ ^ 2 * N)) atTop (𝓝 0) := by
    refine (by simpa using ti.const_mul (s / κ ^ 2) :
      Tendsto (fun N : ℕ => s / κ ^ 2 * (N : ℝ)⁻¹) atTop (𝓝 0)).congr fun N => ?_
    rw [div_mul_eq_div_div, div_eq_mul_inv (s / κ ^ 2)]
  have tw : Tendsto w atTop (𝓝 (s / (2 * κ ^ 2))) := by
    have h1 : Tendsto (fun N : ℕ => s / κ ^ 2 / (1 + √(1 - s / (κ ^ 2 * N)))) atTop
        (𝓝 (s / κ ^ 2 / (1 + √(1 - 0)))) :=
      tendsto_const_nhds.div (tendsto_const_nhds.add (tendsto_const_nhds.sub tx).sqrt)
        (by positivity)
    rw [sub_zero, sqrt_one, div_div, show κ ^ 2 * (1 + 1) = 2 * κ ^ 2 by ring] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 0, tx.eventually_le_const zero_lt_one] with N hN hx
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    have h2 := sq_sqrt (sub_nonneg.mpr hx)
    have h3 := sqrt_nonneg (1 - s / (κ ^ 2 * N))
    rw [div_eq_iff (by positivity)]
    simp only [w, a]
    have h4 : s / κ ^ 2 = N * (s / (κ ^ 2 * N)) := by field_simp
    rw [h4]
    linear_combination (N : ℝ) * h2
  have tq : Tendsto (fun N : ℕ => (√(N : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have te : Tendsto (fun N : ℕ => B / √s * (w N ^ 2 * (√(N : ℝ))⁻¹)) atTop (𝓝 0) := by
    simpa using ((tw.pow 2).mul tq).const_mul (B / √s)
  have tp : Tendsto (fun N : ℕ => ((1 + s / C / N) ^ N)⁻¹) atTop (𝓝 (exp (-(s / C)))) := by
    rw [exp_neg]
    exact (tendsto_one_add_div_pow_exp (s / C)).inv₀ (exp_pos _).ne'
  have l1 : Tendsto (fun N : ℕ => V - √(V * (((1 + s / C / N) ^ N)⁻¹ * V +
      3 * (B / √s * (w N ^ 2 * (√(N : ℝ))⁻¹)) + e'))) atTop
      (𝓝 (V - √(V * (exp (-(s / C)) * V + 3 * 0 + e')))) :=
    tendsto_const_nhds.sub
      ((((tp.mul_const V).add (te.const_mul 3)).add_const e').const_mul V).sqrt
  have l2 : Tendsto (fun N : ℕ => (κ ^ 2 * L * (w N * (N : ℝ)⁻¹) +
      κ ^ 2 * √(2 / π) * (2 / √s) * w N) * I + 2 * (B / √s * (w N ^ 2 * (√(N : ℝ))⁻¹))) atTop
      (𝓝 ((κ ^ 2 * L * (s / (2 * κ ^ 2) * 0) +
        κ ^ 2 * √(2 / π) * (2 / √s) * (s / (2 * κ ^ 2))) * I + 2 * 0)) :=
    ((((tw.mul ti).const_mul _).add (tw.const_mul _)).mul_const I).add (te.const_mul 2)
  have h1 := le_of_tendsto_of_tendsto l1 l2 ?_
  · have h2 : (κ ^ 2 * L * (s / (2 * κ ^ 2) * 0) +
        κ ^ 2 * √(2 / π) * (2 / √s) * (s / (2 * κ ^ 2))) * I + 2 * 0 = √(2 / π) * √s * I := by
      have h3 : s / √s = √s := by rw [div_eq_iff hsq.ne', hss]
      calc _ = √(2 / π) * (s / √s) * I := by field_simp; ring
        _ = _ := by rw [h3]
    rw [h2, mul_zero, add_zero] at h1
    exact h1
  · filter_upwards [h, eventually_gt_atTop 0] with N hN hN0
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN0
    have hr : 0 < √(N : ℝ) := sqrt_pos.mpr hN'
    have hrr : √(N : ℝ) ^ 2 = N := sq_sqrt hN'.le
    have h2 := hN (a N) rfl
    have e0 : √(s / N) = √s / √N := sqrt_div hs.le _
    have e1 : B / √(s / N) * a N ^ 2 * N = B / √s * (w N ^ 2 * (√(N : ℝ))⁻¹) := by
      rw [e0]
      simp only [w]
      generalize a N = y
      field_simp
      linear_combination (B * y ^ 2) * hrr
    have e2 : (C / (C + √(s / N) ^ 2)) ^ N = ((1 + s / C / N) ^ N)⁻¹ := by
      rw [sq_sqrt (by positivity), ← inv_pow]
      congr 1
      field_simp
    have e3 : a N * κ ^ 2 * (L + √(2 / π) / √(s / N) * (2 * √N)) =
        κ ^ 2 * L * (w N * (N : ℝ)⁻¹) + κ ^ 2 * √(2 / π) * (2 / √s) * w N := by
      rw [e0]
      simp only [w]
      generalize a N = y
      field_simp
      linear_combination (2 * y * √(2 / π)) * hrr
    rw [e2, e3, mul_assoc 3, e1, show 2 * (N : ℝ) * (B / √(s / N) * a N ^ 2) =
      2 * (B / √(s / N) * a N ^ 2 * N) by ring, e1] at h2
    exact h2

private lemma sqrt_five_le : √5 ≤ π * (1 - exp (-(5 / 4))) := by
  have h1 : (3.4892 : ℝ) ≤ exp (5 / 4) := by
    refine le_trans ?_ (sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 5 / 4) 8)
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have h2 : exp (-(5 / 4)) ≤ 0.2867 := by
    rw [exp_neg, inv_le_comm₀ (exp_pos _) (by norm_num)]
    exact le_trans (by norm_num) h1
  have h3 : √5 ≤ 2.2361 := sqrt_le_iff.mpr (by norm_num)
  have h4 := pi_gt_d2
  nlinarith

private lemma conv_bound {p : E → ℝ} (hp : IsLogConcaveDensity p)
    (hd : μ = volume.withDensity (fun x => ENNReal.ofReal (p x)))
    (hm1 : Integrable (fun x => ‖x‖) μ) (hm2 : Integrable (fun x => ‖x‖ ^ 2) μ)
    {C L κ s : ℝ} (hC : 0 < C) (hκ : 0 < κ) (hs : 0 < s)
    (hP : ∀ h : E → ℝ, ContDiff ℝ 1 h → (∀ x, |h x| ≤ 1) → (∀ x, ‖fderiv ℝ h x‖ ≤ L) →
      vr μ h ≤ C * ∫ x, ‖fderiv ℝ h x‖ ^ 2 ∂μ)
    {g : E → ℝ} (hg : ContDiff ℝ 1 g) (hL : ∀ x, ‖fderiv ℝ g x‖ ≤ L) (hg1 : ∀ x, |g x| ≤ 1) :
    vr (conv μ κ) g - √(vr (conv μ κ) g * (exp (-(s / C)) * vr (conv μ κ) g +
      L ^ 2 * κ ^ 2 * ∫ z : E, ‖z‖ ^ 2 ∂γ)) ≤
        √(2 / π) * √s * ∫ x, ‖fderiv ℝ g x‖ ∂conv μ κ := by
  have := conv_prob (μ := μ) κ
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL 0)
  have hc1 : 0 ≤ ∫ z : E, ‖z‖ ∂γ := integral_nonneg fun _ => norm_nonneg _
  have hc2 : 0 ≤ ∫ z : E, ‖z‖ ^ 2 ∂γ := integral_nonneg fun _ => sq_nonneg _
  have hdev : 0 ≤ dev μ κ := integral_nonneg fun _ => sq_nonneg _
  refine chain_limit (L := L) (B := (∫ z : E, ‖z‖ ∂γ) * (2 * L) * dev μ κ) hC hs hκ ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (s / κ ^ 2),
    eventually_gt_atTop 0] with N hN hN0 a ha
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN0
  have hσ0 : 0 < √(s / N) := sqrt_pos.mpr (by positivity)
  set u := √(s / N) / κ with hu
  have hu0 : 0 < u := by positivity
  have hu2 : u ^ 2 = s / (κ ^ 2 * N) := by
    rw [hu, div_pow, sq_sqrt (by positivity)]
    field_simp
  have hu1 : u ≤ 1 := by
    refine (sq_le_one_iff₀ hu0.le).mp ?_
    rw [hu2, div_le_one (by positivity)]
    rwa [div_le_iff₀ (by positivity), mul_comm] at hN
  have hσ : κ * sin (arcsin u) = √(s / N) := by
    rw [sin_arcsin (by linarith) hu1, hu]
    field_simp
  have ha' : a = 1 - cos (arcsin u) := by rw [ha, cos_arcsin, hu2]
  have ha0 : 0 ≤ a := by linarith [cos_le_one (arcsin u)]
  obtain ⟨hT, hT1⟩ := dr_props hp hd hκ (cos_arcsin_nonneg u)
  exact chain_bound hσ0 ha0 (sq_nonneg κ) hC (by positivity) (by positivity) hT hT1
    (fun f h hf hh hf1 hh1 hD hL' l hl => by
      have h1 := conv_step hp hd hm1 hm2 hκ (arcsin_pos.mpr hu0) (arcsin_le_pi_div_two u)
        hf hh hf1 hh1 hD hL' l hl
      rw [hσ, ← ha'] at h1
      exact h1.trans (le_of_eq (by ring)))
    (fun h hh hh1 hl => conv_poincare hC.le hκ hP hh hh1 hl) hg hL hg1 N

private lemma conv_tendsto {f : E → ℝ} {M : ℝ} (hf : Continuous f) (hM : ∀ x, |f x| ≤ M) :
    Tendsto (fun κ : ℝ => ∫ y, f y ∂conv μ κ) (𝓝[>] 0) (𝓝 (∫ y, f y ∂μ)) := by
  have h1 : Continuous fun κ : ℝ => ∫ q : E × E, f (q.1 + κ • q.2) ∂(μ.prod γ) :=
    continuous_of_dominated (bound := fun _ => M)
      (fun κ => (by fun_prop : Continuous _).aestronglyMeasurable)
      (fun κ => ae_of_all _ fun q => hM _) (integrable_const M)
      (ae_of_all _ fun q => by fun_prop)
  have h2 := h1.tendsto 0
  have h3 : ∫ q : E × E, f (q.1 + (0 : ℝ) • q.2) ∂(μ.prod γ) = ∫ y, f y ∂μ := by
    simpa using integral_fun_fst (μ := μ) (ν := γ) f
  rw [h3] at h2
  refine (h2.mono_left nhdsWithin_le_nhds).congr fun κ => ?_
  rw [conv, integral_map (by fun_prop) hf.aestronglyMeasurable]

private lemma limit_bound {p : E → ℝ} (hp : IsLogConcaveDensity p)
    (hd : μ = volume.withDensity (fun x => ENNReal.ofReal (p x)))
    (hm1 : Integrable (fun x => ‖x‖) μ) (hm2 : Integrable (fun x => ‖x‖ ^ 2) μ)
    {C L s : ℝ} (hC : 0 < C) (hs : 0 < s)
    (hP : ∀ h : E → ℝ, ContDiff ℝ 1 h → (∀ x, |h x| ≤ 1) → (∀ x, ‖fderiv ℝ h x‖ ≤ L) →
      vr μ h ≤ C * ∫ x, ‖fderiv ℝ h x‖ ^ 2 ∂μ)
    {g : E → ℝ} (hg : ContDiff ℝ 1 g) (hL : ∀ x, ‖fderiv ℝ g x‖ ≤ L) (hg1 : ∀ x, |g x| ≤ 1) :
    vr μ g * (1 - exp (-(s / (2 * C)))) ≤ √(2 / π) * √s * ∫ x, ‖fderiv ℝ g x‖ ∂μ := by
  have hc := hg.continuous
  have hc' : Continuous (fderiv ℝ g) := hg.continuous_fderiv one_ne_zero
  have tV : Tendsto (fun κ : ℝ => vr (conv μ κ) g) (𝓝[>] 0) (𝓝 (vr μ g)) :=
    (conv_tendsto (M := 1) (by fun_prop) fun x => by
      rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (hg1 x)).sub ((conv_tendsto hc hg1).pow 2)
  have tI : Tendsto (fun κ : ℝ => ∫ x, ‖fderiv ℝ g x‖ ∂conv μ κ) (𝓝[>] 0)
      (𝓝 (∫ x, ‖fderiv ℝ g x‖ ∂μ)) :=
    conv_tendsto (M := L) (by fun_prop) fun x => by rw [abs_norm]; exact hL x
  have te : Tendsto (fun κ : ℝ => L ^ 2 * κ ^ 2 * ∫ z : E, ‖z‖ ^ 2 ∂γ) (𝓝[>] 0)
      (𝓝 (L ^ 2 * 0 ^ 2 * ∫ z : E, ‖z‖ ^ 2 ∂γ)) :=
    (Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds
  have h1 := le_of_tendsto_of_tendsto
    (tV.sub (tV.mul ((tV.const_mul (exp (-(s / C)))).add te)).sqrt)
    (tI.const_mul (√(2 / π) * √s)) (by
      filter_upwards [self_mem_nhdsWithin] with κ hκ
      exact conv_bound hp hd hm1 hm2 hC hκ hs hP hg hL hg1)
  have hV := vr_nonneg (ν := μ) hc hg1
  have h2 : √(vr μ g * (exp (-(s / C)) * vr μ g + L ^ 2 * 0 ^ 2 * ∫ z : E, ‖z‖ ^ 2 ∂γ)) =
      vr μ g * exp (-(s / (2 * C))) := by
    have h3 : exp (-(s / C)) = exp (-(s / (2 * C))) ^ 2 := by
      rw [← exp_nat_mul]
      congr 1
      push_cast
      field_simp
    rw [h3, ← sqrt_sq (mul_nonneg hV (exp_pos (-(s / (2 * C)))).le)]
    congr 1
    ring
  rw [h2] at h1
  linarith

/-- The variance is controlled by the `L¹` norm of the gradient. -/
private lemma vr_le_l1 {p : E → ℝ} (hp : IsLogConcaveDensity p)
    (hd : μ = volume.withDensity (fun x => ENNReal.ofReal (p x)))
    (hm1 : Integrable (fun x => ‖x‖) μ) (hm2 : Integrable (fun x => ‖x‖ ^ 2) μ)
    {C : ℝ} (hC : 0 < C) (hP : IsSmoothPoincareBound μ (ENNReal.ofReal C))
    {f : E → ℝ} (hf : ContDiff ℝ 1 f) (f0 : ∀ x, 0 ≤ f x) (f1 : ∀ x, f x ≤ 1) {L : ℝ}
    (hL : ∀ x, ‖fderiv ℝ f x‖ ≤ L) :
    vr μ f ≤ √(π * C) / 2 * ∫ x, ‖fderiv ℝ f x‖ ∂μ := by
  have hc := hf.continuous
  have hfd (x : E) : fderiv ℝ (fun x => 2 * f x - 1) x = (2 : ℝ) • fderiv ℝ f x :=
    (((hf.differentiable one_ne_zero x).hasFDerivAt.const_mul 2).sub_const 1).fderiv
  have hfn (x : E) : ‖fderiv ℝ (fun x => 2 * f x - 1) x‖ = 2 * ‖fderiv ℝ f x‖ := by
    rw [hfd, norm_smul, Real.norm_eq_abs, abs_two]
  have h1 := limit_bound (L := 2 * L) (s := 5 * C / 2) hp hd hm1 hm2 hC (by positivity)
    (fun h hh h1 hl => poincare_extend hC.le hP hh h1 hl)
    (g := fun x => 2 * f x - 1) ((contDiff_const.mul hf).sub contDiff_const)
    (fun x => by rw [hfn]; linarith [hL x])
    (fun x => abs_le.mpr ⟨by linarith [f0 x], by linarith [f1 x]⟩)
  have hf1 (x : E) : |f x| ≤ 1 := abs_le.mpr ⟨by linarith [f0 x], f1 x⟩
  have i1 : Integrable f μ := integrable_bdd hc hf1
  have i2 : Integrable (fun x => f x ^ 2) μ := integrable_bdd (M := 1) (by fun_prop) fun x => by
    rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (hf1 x)
  have h2 : vr μ (fun x => 2 * f x - 1) = 4 * vr μ f := by
    have e1 : (fun x => (2 * f x - 1) ^ 2) = fun x => 4 * f x ^ 2 - 4 * f x + 1 := by
      funext x; ring
    have i3 : Integrable (fun x => 4 * f x ^ 2 - 4 * f x) μ := (i2.const_mul 4).sub (i1.const_mul 4)
    unfold vr
    rw [e1, integral_add i3 (integrable_const _), integral_sub (i2.const_mul 4) (i1.const_mul 4),
      integral_sub (i1.const_mul 2) (integrable_const _), integral_const_mul, integral_const_mul,
      integral_const_mul]
    simp only [integral_const, probReal_univ, one_smul]
    ring
  simp only [hfn, integral_const_mul] at h1
  rw [h2, show 5 * C / 2 / (2 * C) = 5 / 4 by field_simp; norm_num] at h1
  have hI : 0 ≤ ∫ x, ‖fderiv ℝ f x‖ ∂μ := integral_nonneg fun _ => norm_nonneg _
  have hm : 0 < 1 - exp (-(5 / 4)) := by
    rw [sub_pos, exp_lt_one_iff]
    norm_num
  have hπ : √π * √π = π := mul_self_sqrt pi_pos.le
  have hπ0 : 0 < √π := sqrt_pos.mpr pi_pos
  have h3 : √(2 / π) * √(5 * C / 2) ≤ (1 - exp (-(5 / 4))) * √(π * C) := by
    have e1 : √(2 / π) * √(5 * C / 2) = √5 * √C / √π := by
      rw [← sqrt_mul (by positivity), ← sqrt_mul (by norm_num), ← sqrt_div (by positivity)]
      congr 1
      field_simp
    rw [e1, sqrt_mul pi_pos.le, div_le_iff₀ hπ0]
    calc √5 * √C ≤ π * (1 - exp (-(5 / 4))) * √C :=
          mul_le_mul_of_nonneg_right sqrt_five_le (sqrt_nonneg _)
      _ = _ := by linear_combination (-(1 - exp (-(5 / 4))) * √C) * hπ
  have h4 := h1.trans (mul_le_mul_of_nonneg_right h3 (mul_nonneg zero_le_two hI))
  refine le_of_mul_le_mul_left ?_ hm
  linarith

end Tilt

/-- **Lower Poincaré–Cheeger comparison with coefficient 1/π.** Let $n \ge 1$ and let $\mu$ be an
isotropic log-concave probability measure on $\mathbb{R}^n$, with inverse Cheeger constant
$\psi(\mu) \in [0, \infty]$ and smooth Poincaré constant $C_P(\mu) \in [0, \infty]$. Then
$\frac{1}{\pi} \psi(\mu)^2 \le C_P(\mu)$.

Source: optimizationproblems `constants/20c.md`, Poincare comparison display.
Klartag arXiv:2303.14938v1 states the weaker lower coefficient `1/9`, not `1/pi`. -/
public theorem catalogue_poincare_lower_bound {n : ℕ} (hn : 0 < n)
    {μ : Measure (EuclideanSpace ℝ (Fin n))} (hμ : IsIsotropicLogConcave μ) :
    ENNReal.ofReal (1 / Real.pi) * inverseCheegerConstant μ ^ 2 ≤
      smoothPoincareConstant μ := by
  -- The positivity of the dimension is part of the statement but is not needed.
  have _ := hn
  have : IsProbabilityMeasure μ := hμ.1
  obtain ⟨p, hp, hd⟩ := hμ.2.1
  have hm2 : Integrable (fun x => ‖x‖ ^ 2) μ := by
    have h1 : Integrable (fun x : EuclideanSpace ℝ (Fin n) => ∑ i, x i * x i) μ :=
      integrable_finsetSum _ fun i _ => (hμ.2.2.2 i i).1
    refine h1.congr (ae_of_all _ fun x => ?_)
    change ∑ i, x i * x i = ‖x‖ ^ 2
    rw [EuclideanSpace.real_norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ => (sq (x i)).symm
  have hm1 : Integrable (fun x => ‖x‖) μ := by
    refine ((integrable_const (1 : ℝ)).add hm2).mono' continuous_norm.aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    rw [norm_norm, Pi.add_apply]
    nlinarith [sq_nonneg (‖x‖ - 1)]
  refine le_sInf fun c (hc : IsSmoothPoincareBound μ c) => ?_
  refine ENNReal.le_of_forall_pos_le_add fun η hη hct => ?_
  have hCt : c + η ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨hct.ne, ENNReal.coe_ne_top⟩
  have hC : 0 < (c + η).toReal :=
    ENNReal.toReal_pos ((ENNReal.coe_pos.mpr hη).trans_le le_add_self).ne' hCt
  have hCe : ENNReal.ofReal (c + η).toReal = c + η := ENNReal.ofReal_toReal hCt
  set C := (c + η).toReal
  have hP : IsSmoothPoincareBound μ (ENNReal.ofReal C) := by
    rw [hCe]
    exact hc.mono le_self_add
  have hq : 0 < √(Real.pi * C) := by positivity
  have hch : ENNReal.ofReal (√(Real.pi * C))⁻¹ ≤ cheegerCoefficient μ := by
    refine le_sInf ?_
    rintro v ⟨A, hA, h0, h1, rfl⟩
    have h2 := boundary_ge (D := √(Real.pi * C) / 2) (by positivity)
      (fun f hf f0 f1 L hL => vr_le_l1 hp hd hm1 hm2 hC hP hf f0 f1 hL) hA h0
    rw [ENNReal.le_div_iff_mul_le (.inl (lt_min h0 (tsub_pos_of_lt h1)).ne')
      (.inl (min_lt_of_left_lt (h1.trans ENNReal.one_lt_top)).ne)]
    refine le_trans ?_ h2
    have h3 : min (μ A) (1 - μ A) = ENNReal.ofReal (min (μ.real A) (1 - μ.real A)) := by
      rw [ENNReal.ofReal_min, ENNReal.ofReal_sub _ measureReal_nonneg, ENNReal.ofReal_one,
        ofReal_measureReal]
    rw [h3, ← ENNReal.ofReal_mul (inv_nonneg.mpr hq.le)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hp0 : 0 ≤ μ.real A := measureReal_nonneg
    have hp1 : μ.real A ≤ 1 := measureReal_le_one
    have h4 : min (μ.real A) (1 - μ.real A) ≤ 2 * (μ.real A * (1 - μ.real A)) := by
      rcases le_total (μ.real A) (1 - μ.real A) with h | h
      · rw [min_eq_left h]
        nlinarith
      · rw [min_eq_right h]
        nlinarith
    calc _ ≤ (√(Real.pi * C))⁻¹ * (2 * (μ.real A * (1 - μ.real A))) :=
          mul_le_mul_of_nonneg_left h4 (inv_nonneg.mpr hq.le)
      _ = _ := by field_simp
  have h5 : inverseCheegerConstant μ ≤ ENNReal.ofReal √(Real.pi * C) := by
    rw [inverseCheegerConstant, ENNReal.inv_le_iff_inv_le, ← ENNReal.ofReal_inv_of_pos hq]
    exact hch
  calc ENNReal.ofReal (1 / Real.pi) * inverseCheegerConstant μ ^ 2
      ≤ ENNReal.ofReal (1 / Real.pi) * ENNReal.ofReal √(Real.pi * C) ^ 2 := by gcongr
    _ = ENNReal.ofReal C := by
      rw [← ENNReal.ofReal_pow (sqrt_nonneg _), sq_sqrt (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      field_simp
    _ = c + η := hCe

end MathlibExt.Probability.KLS
