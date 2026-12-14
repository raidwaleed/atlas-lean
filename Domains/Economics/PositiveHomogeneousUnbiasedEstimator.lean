/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import MathlibExt.Probability.Distributions.CommonCovarianceLikelihood

/-!
# Positively homogeneous unbiased estimators in the normal shift model

Proves Hirano and Porter (*Econometrica* 2012, Proposition 1(a)): in the normal shift model
$Z \sim \mathcal{N}(h, J^{-1})$ with symmetric positive definite precision matrix $J$ and
independent randomization $U \sim \mathrm{Unif}([0, 1])$, any Borel measurable randomized
estimator $T(Z, U)$ that is integrable and unbiased at every shift $h \in \mathbb{R}^k$ for a
positively homogeneous estimand $\dot{\kappa}$ satisfies:

1. $T(Z, U) \cdot Z$ is integrable under $h = 0$, with moment $m = \mathbb{E}_0[T(Z, U) Z]$;
2. $\dot{\kappa}(h) = h^\top J m$ for every $h \in \mathbb{R}^k$ (so $\dot{\kappa}$ is linear).

## References

* K. Hirano and J. R. Porter, *Impossibility results for nondifferentiable functionals*,
  Econometrica 80(4), 1769–1790 (2012), §3.2, Proposition 1(a), and Appendix.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped Matrix unitInterval Topology

namespace WantedExt.Economics.PositiveHomogeneousUnbiasedEstimator

@[expose] public noncomputable def normalShiftLaw {k : ℕ} (J : Matrix (Fin k) (Fin k) ℝ)
    (h : EuclideanSpace ℝ (Fin k)) : Measure (EuclideanSpace ℝ (Fin k) × I) :=
  (multivariateGaussian h J⁻¹).prod volume

private lemma prod_withDensity_fst {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [SigmaFinite μ] [SigmaFinite ν]
    {f : α → ENNReal} (hf : Measurable f) [SigmaFinite (μ.withDensity f)] :
    (μ.withDensity f).prod ν = (μ.prod ν).withDensity (fun p => f p.1) := by
  refine Measure.prod_eq (μ := μ.withDensity f) (ν := ν) fun s t hs ht => ?_
  rw [withDensity_apply _ (hs.prod ht), ← Measure.prod_restrict,
    lintegral_prod (fun p : α × β => f p.1) (hf.comp measurable_fst).aemeasurable]
  simp only [lintegral_const, Measure.restrict_apply_univ,
    lintegral_mul_const _ hf, withDensity_apply _ hs]

open MathlibExt.Probability.Distributions.CommonCovarianceLikelihood in
private lemma normalShiftLaw_eq_withDensity {k : ℕ} {J : Matrix (Fin k) (Fin k) ℝ}
    (hJ : J.PosDef) (h : EuclideanSpace ℝ (Fin k)) :
    normalShiftLaw J h = (normalShiftLaw J 0).withDensity
      (fun x => ENNReal.ofReal
        (Real.exp (dotProduct h (J *ᵥ x.1) - (dotProduct h (J *ᵥ h)) / 2))) := by
  have hJinv : J⁻¹.PosDef := hJ.inv
  have hinv_inv : (J⁻¹)⁻¹ = J :=
    Matrix.nonsing_inv_nonsing_inv J hJ.det_pos.ne'.isUnit
  have hlog : ∀ y : EuclideanSpace ℝ (Fin k),
      commonCovarianceLogLR h 0 J⁻¹ y =
        dotProduct h (J *ᵥ y) - (dotProduct h (J *ᵥ h)) / 2 := fun y => by
    unfold commonCovarianceLogLR
    rw [hinv_inv, sub_zero]
    simp
  have hgauss : multivariateGaussian h J⁻¹ = (multivariateGaussian 0 J⁻¹).withDensity
      (fun y => ENNReal.ofReal
        (Real.exp (dotProduct h (J *ᵥ y) - (dotProduct h (J *ᵥ h)) / 2))) := by
    have hac :=
      multivariateGaussian_absolutelyContinuous_common_covariance h 0 J⁻¹ hJinv
    have hrn :=
      rnDeriv_multivariateGaussian_common_covariance_ae_reference h 0 J⁻¹ hJinv
    have : (multivariateGaussian h J⁻¹).HaveLebesgueDecomposition
        (multivariateGaussian 0 J⁻¹) :=
      Measure.haveLebesgueDecomposition_of_sigmaFinite _ _
    rw [← Measure.withDensity_rnDeriv_eq _ _ hac]
    refine withDensity_congr_ae ?_
    filter_upwards [hrn] with y hy
    rw [hy, hlog y]
  have hmeas : Measurable (fun y : EuclideanSpace ℝ (Fin k) =>
      ENNReal.ofReal (Real.exp (dotProduct h (J *ᵥ y) - (dotProduct h (J *ᵥ h)) / 2))) := by
    refine ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp ?_)
    refine (Continuous.sub ?_ continuous_const).measurable
    have : (fun y : EuclideanSpace ℝ (Fin k) => dotProduct h (J *ᵥ y)) =
        fun y => ∑ i : Fin k, h i * ∑ j : Fin k, J i j * y j := by
      ext y; simp [dotProduct, Matrix.mulVec]
    rw [this]
    fun_prop
  have : SigmaFinite ((multivariateGaussian 0 J⁻¹).withDensity
      (fun y => ENNReal.ofReal
        (Real.exp (dotProduct h (J *ᵥ y) - (dotProduct h (J *ᵥ h)) / 2)))) := by
    rw [← hgauss]
    infer_instance
  unfold normalShiftLaw
  rw [hgauss, prod_withDensity_fst _ _ hmeas]

private lemma abs_exp_sub_one_div_le {γ a : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    |(Real.exp (γ * a) - 1) / γ| ≤ Real.exp a + Real.exp (-a) := by
  by_cases ha : 0 ≤ a
  · have hge : 1 ≤ Real.exp (γ * a) := Real.one_le_exp (mul_nonneg hγ0.le ha)
    have hconv : Real.exp (γ * a) ≤ (1 - γ) * Real.exp 0 + γ * Real.exp a := by
      have h := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ a)
        (sub_nonneg.mpr hγ1) hγ0.le (by ring : (1 - γ) + γ = 1)
      simpa [smul_eq_mul] using h
    rw [Real.exp_zero, mul_one] at hconv
    have hnn : 0 ≤ (Real.exp (γ * a) - 1) / γ := div_nonneg (by linarith) hγ0.le
    rw [abs_of_nonneg hnn, div_le_iff₀ hγ0]
    have h1 : Real.exp (γ * a) - 1 ≤ γ * Real.exp a := by linarith
    have h2 : 0 ≤ γ * Real.exp (-a) := by positivity
    linarith
  · push Not at ha
    have hle : Real.exp (γ * a) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hγ0.le ha.le)
    have hnp : (Real.exp (γ * a) - 1) / γ ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) hγ0.le
    rw [abs_of_nonpos hnp, ← neg_div, neg_sub, div_le_iff₀ hγ0]
    have h1 : 1 + γ * a ≤ Real.exp (γ * a) := by linarith [Real.add_one_le_exp (γ * a)]
    have h2 : -a + 1 ≤ Real.exp (-a) := Real.add_one_le_exp (-a)
    have h3 : 0 ≤ Real.exp a := (Real.exp_pos a).le
    nlinarith

/-- In the normal shift model with symmetric positive definite precision matrix `J`, a
Borel measurable randomized estimator that is integrable and unbiased at every shift for
a positively homogeneous real estimand forces that estimand to be linear. The vector
moment `m = E₀[T(Z,U) • Z]` is integrable and the estimand equals `hᵀ J m` at every shift.
Here `I` is the closed unit interval, whose volume is its uniform probability measure;
`normalShiftLaw J h` gives independent observations with Gaussian covariance `J⁻¹`.

Source: K. Hirano and J. R. Porter, "Impossibility results for nondifferentiable
functionals", *Econometrica* 80(4), 1769–1790 (2012), §3.2, Proposition 1(a), and the
Appendix, proof of Proposition 1(a). https://doi.org/10.3982/ECTA8681 -/
public theorem homogeneousEstimand_eq_normalShiftMoment {k : ℕ}
    (J : Matrix (Fin k) (Fin k) ℝ) (hJ : J.PosDef)
    (κdot : EuclideanSpace ℝ (Fin k) → ℝ)
    (T : EuclideanSpace ℝ (Fin k) × I → ℝ) (hT : Measurable T)
    (hhom : ∀ (γ : ℝ), 0 ≤ γ → ∀ h : EuclideanSpace ℝ (Fin k),
      κdot (γ • h) = γ * κdot h)
    (hInt : ∀ h : EuclideanSpace ℝ (Fin k), Integrable T (normalShiftLaw J h))
    (hUnbiased : ∀ h : EuclideanSpace ℝ (Fin k),
      (∫ x, T x ∂normalShiftLaw J h) = κdot h) :
    let m := ∫ x, T x • x.1 ∂normalShiftLaw J 0
    Integrable (fun x => T x • x.1) (normalShiftLaw J 0) ∧
      ∀ h : EuclideanSpace ℝ (Fin k), κdot h = dotProduct h (J *ᵥ m) := by
  intro m
  set μ₀ := normalShiftLaw J 0
  have hmeas_L : ∀ h : EuclideanSpace ℝ (Fin k),
      Measurable (fun x : EuclideanSpace ℝ (Fin k) × I => dotProduct h (J *ᵥ x.1)) := by
    intro h
    have : (fun x : EuclideanSpace ℝ (Fin k) × I => dotProduct h (J *ᵥ x.1)) =
        fun x => ∑ i : Fin k, h i * ∑ j : Fin k, J i j * x.1 j := by
      ext x; simp [dotProduct, Matrix.mulVec]
    rw [this]
    fun_prop
  -- Step 1: Change of measure for integrability and expectation at any shift `h`
  have hexp_int : ∀ h : EuclideanSpace ℝ (Fin k),
      Integrable (fun x => Real.exp (dotProduct h (J *ᵥ x.1)) * T x) μ₀ := fun h => by
    have hi := hInt h
    rw [normalShiftLaw_eq_withDensity hJ h] at hi
    have hdens_enn : Measurable (fun x : EuclideanSpace ℝ (Fin k) × I =>
        ENNReal.ofReal (Real.exp (dotProduct h (J *ᵥ x.1) - (dotProduct h (J *ᵥ h)) / 2))) :=
      ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp ((hmeas_L h).sub measurable_const))
    have h1 := (integrable_withDensity_iff_integrable_smul₀' hdens_enn.aemeasurable
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)).mp hi
    have h2 := h1.const_mul (Real.exp ((dotProduct h (J *ᵥ h)) / 2))
    refine h2.congr (Eventually.of_forall fun x => ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul, ← mul_assoc, ← Real.exp_add]
    congr 2; ring
  have hexp_eq : ∀ h : EuclideanSpace ℝ (Fin k),
      κdot h = Real.exp (-(dotProduct h (J *ᵥ h)) / 2) *
        ∫ x, Real.exp (dotProduct h (J *ᵥ x.1)) * T x ∂μ₀ := fun h => by
    rw [← hUnbiased h, normalShiftLaw_eq_withDensity hJ h]
    have hdens_enn : Measurable (fun x : EuclideanSpace ℝ (Fin k) × I =>
        ENNReal.ofReal (Real.exp (dotProduct h (J *ᵥ x.1) - (dotProduct h (J *ᵥ h)) / 2))) :=
      ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp ((hmeas_L h).sub measurable_const))
    rw [integral_withDensity_eq_integral_toReal_smul hdens_enn
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    have hcongr : ∀ x : EuclideanSpace ℝ (Fin k) × I,
        (ENNReal.ofReal
            (Real.exp (dotProduct h (J *ᵥ x.1) - (dotProduct h (J *ᵥ h)) / 2))).toReal • T x =
          Real.exp (-(dotProduct h (J *ᵥ h)) / 2) *
            (Real.exp (dotProduct h (J *ᵥ x.1)) * T x) := fun x => by
      rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul, ← mul_assoc, ← Real.exp_add]
      congr 2; ring
    simp_rw [hcongr]
    exact integral_const_mul _ _
  -- Step 2: Integrability of `T x • x.1` under `μ₀`
  have hcoord_int : ∀ j : Fin k, Integrable (fun x => T x * x.1 j) μ₀ := fun j => by
    let e : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 (J⁻¹ *ᵥ Pi.single j (1 : ℝ))
    have heL : ∀ y : EuclideanSpace ℝ (Fin k), dotProduct e (J *ᵥ y) = y j := fun y => by
      have hsym : (J⁻¹)ᵀ = J⁻¹ := hJ.inv.isHermitian.isSymm
      have hJmul : J⁻¹ * J = 1 := Matrix.nonsing_inv_mul J hJ.det_pos.ne'.isUnit
      have h1 : dotProduct (J⁻¹ *ᵥ Pi.single j (1 : ℝ)) (J *ᵥ y) =
          dotProduct (Pi.single j (1 : ℝ)) ((J⁻¹)ᵀ *ᵥ (J *ᵥ y)) := by
        rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]
      calc dotProduct e (J *ᵥ y)
          = dotProduct (J⁻¹ *ᵥ Pi.single j (1 : ℝ)) (J *ᵥ y) := rfl
        _ = dotProduct (Pi.single j (1 : ℝ)) ((J⁻¹)ᵀ *ᵥ (J *ᵥ y)) := h1
        _ = dotProduct (Pi.single j (1 : ℝ)) ((J⁻¹ * J) *ᵥ y) := by
            rw [hsym, Matrix.mulVec_mulVec]
        _ = y j := by rw [hJmul, Matrix.one_mulVec, single_dotProduct, one_mul]
    have hpos := hexp_int e
    have hneg := hexp_int (-e)
    have hpos' : Integrable (fun x => Real.exp (x.1 j) * T x) μ₀ :=
      hpos.congr (Eventually.of_forall fun x => by dsimp only; rw [heL x.1])
    have hneg' : Integrable (fun x => Real.exp (-x.1 j) * T x) μ₀ :=
      hneg.congr (Eventually.of_forall fun x => by
        dsimp only
        have : dotProduct (-e) (J *ᵥ x.1) = -dotProduct e (J *ᵥ x.1) := by
          simp [neg_dotProduct]
        rw [this, heL x.1])
    have hmeas_prod : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin k) × I =>
        T x * x.1 j) μ₀ :=
      (hT.mul (((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp
        continuous_fst).measurable)).aestronglyMeasurable
    refine (hpos'.norm.add hneg'.norm).mono' hmeas_prod (Eventually.of_forall fun x => ?_)
    simp only [Pi.add_apply, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have habs : |x.1 j| ≤ Real.exp (x.1 j) + Real.exp (-x.1 j) := by
      have h1 : x.1 j ≤ Real.exp (x.1 j) := by linarith [Real.add_one_le_exp (x.1 j)]
      have h2 : -x.1 j ≤ Real.exp (-x.1 j) := by linarith [Real.add_one_le_exp (-x.1 j)]
      have h3 : 0 ≤ Real.exp (x.1 j) := (Real.exp_pos _).le
      have h4 : 0 ≤ Real.exp (-x.1 j) := (Real.exp_pos _).le
      rw [abs_le]; constructor <;> linarith
    nlinarith [abs_nonneg (T x)]
  have hm_int : Integrable (fun x => T x • x.1) μ₀ := by
    have hmeas_vec : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin k) × I =>
        T x • x.1) μ₀ :=
      (hT.smul measurable_fst).aestronglyMeasurable
    have hsum_int : Integrable (fun x => ∑ j : Fin k, ‖T x * x.1 j‖) μ₀ := by
      suffices ∀ s : Finset (Fin k),
          Integrable (fun x => ∑ j ∈ s, ‖T x * x.1 j‖) μ₀ from this _
      intro s
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a s ha ih =>
          exact ((hcoord_int a).norm.add ih).congr
            (Eventually.of_forall fun x => by simp [Finset.sum_insert ha])
    refine hsum_int.mono' hmeas_vec (Eventually.of_forall fun x => ?_)
    have hle : ‖T x • x.1‖ ≤ ∑ j : Fin k, ‖(T x • x.1) j‖ := by
      calc ‖T x • x.1‖ = √(∑ j : Fin k, ‖(T x • x.1) j‖ ^ 2) :=
            EuclideanSpace.norm_eq (T x • x.1)
        _ ≤ √((∑ j : Fin k, ‖(T x • x.1) j‖) ^ 2) := by
            refine Real.sqrt_le_sqrt ?_
            exact Finset.sum_sq_le_sq_sum_of_nonneg fun j _ => norm_nonneg _
        _ = ∑ j : Fin k, ‖(T x • x.1) j‖ :=
            Real.sqrt_sq (Finset.sum_nonneg fun j _ => norm_nonneg _)
    simpa [Pi.smul_apply, smul_eq_mul] using hle
  refine ⟨hm_int, fun h => ?_⟩
  -- Step 3: Sequential DCT at `γ n = 1 / (n + 1) → 0⁺`
  have hκ0 : κdot 0 = 0 := by
    have := hhom 0 le_rfl 0
    simpa using this
  have hint0 : ∫ x, T x ∂μ₀ = 0 := by
    rw [hUnbiased 0, hκ0]
  let L : EuclideanSpace ℝ (Fin k) × I → ℝ := fun x => dotProduct h (J *ᵥ x.1)
  let q : ℝ := (dotProduct h (J *ᵥ h)) / 2
  let γ : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hγ_pos : ∀ n : ℕ, 0 < γ n := fun n => by simp only [γ]; positivity
  have hγ_le1 : ∀ n : ℕ, γ n ≤ 1 := fun n => by
    simp only [γ, div_le_one (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hγ_lim : Tendsto γ atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  let F : ℕ → EuclideanSpace ℝ (Fin k) × I → ℝ := fun n x =>
    ((Real.exp (γ n * L x) - 1) / γ n) * T x
  have hF_meas : ∀ n : ℕ, AEStronglyMeasurable (F n) μ₀ := fun n =>
    ((((Real.measurable_exp.comp (measurable_const.mul (hmeas_L h))).sub
      measurable_const).div_const (γ n)).mul hT).aestronglyMeasurable
  have hbound_int : Integrable (fun x =>
      ‖Real.exp (L x) * T x‖ + ‖Real.exp (-L x) * T x‖) μ₀ := by
    have h1 := (hexp_int h).norm
    have h2 : Integrable (fun x => ‖Real.exp (-L x) * T x‖) μ₀ :=
      ((hexp_int (-h)).congr (Eventually.of_forall fun x => by
        simp [L, neg_dotProduct])).norm
    exact h1.add h2
  have hF_bound : ∀ n : ℕ, ∀ᵐ x ∂μ₀, ‖F n x‖ ≤
      ‖Real.exp (L x) * T x‖ + ‖Real.exp (-L x) * T x‖ := fun n =>
    Eventually.of_forall fun x => by
      simp only [F, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      have h := abs_exp_sub_one_div_le (hγ_pos n) (hγ_le1 n) (a := L x)
      nlinarith [abs_nonneg (T x)]
  have hF_lim : ∀ᵐ x ∂μ₀, Tendsto (fun n => F n x) atTop (𝓝 (L x * T x)) :=
    Eventually.of_forall fun x => by
      have hd : HasDerivAt (fun t : ℝ => Real.exp (t * L x)) (L x) 0 := by
        have hlin : HasDerivAt (fun t : ℝ => t * L x) (L x) 0 := by
          simpa using (hasDerivAt_id (0 : ℝ)).mul_const (L x)
        have hcomp := (Real.hasDerivAt_exp (0 * L x)).comp 0 hlin
        simpa [Function.comp_def] using hcomp
      have hslope : Tendsto (fun t : ℝ => (Real.exp (t * L x) - 1) / t)
          (𝓝[≠] 0) (𝓝 (L x)) := by
        have h := hasDerivAt_iff_tendsto_slope.mp hd
        have heq : slope (fun t : ℝ => Real.exp (t * L x)) 0 =
            fun t : ℝ => (Real.exp (t * L x) - 1) / t := by
          ext t; simp [slope_def_field]
        rwa [heq] at h
      have hγ_nhds : Tendsto γ atTop (𝓝[≠] 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hγ_lim
          (Eventually.of_forall fun n => (hγ_pos n).ne')
      exact (hslope.comp hγ_nhds).mul_const (T x)
  have hdct : Tendsto (fun n => ∫ x, F n x ∂μ₀) atTop (𝓝 (∫ x, L x * T x ∂μ₀)) :=
    tendsto_integral_of_dominated_convergence _ hF_meas hbound_int hF_bound hF_lim
  have hκ_eq_n : ∀ n : ℕ,
      κdot h = Real.exp (-(γ n) ^ 2 * q) * ∫ x, F n x ∂μ₀ := fun n => by
    have h1 := hhom (γ n) (hγ_pos n).le h
    have h2 := hexp_eq (γ n • h)
    have hq_eq :
        -(dotProduct (γ n • h).ofLp (J *ᵥ (γ n • h).ofLp)) / 2 = -(γ n) ^ 2 * q := by
      simp only [q, WithLp.ofLp_smul, smul_dotProduct, Matrix.mulVec_smul, dotProduct_smul,
        smul_eq_mul]
      ring
    have hL_eq : ∀ x : EuclideanSpace ℝ (Fin k) × I,
        dotProduct (γ n • h).ofLp (J *ᵥ x.1.ofLp) = γ n * L x := fun x => by
      simp only [L, WithLp.ofLp_smul, smul_dotProduct, smul_eq_mul]
    rw [hq_eq] at h2
    simp_rw [hL_eq] at h2
    have hsub : ∫ x, Real.exp (γ n * L x) * T x ∂μ₀ =
        γ n * ∫ x, F n x ∂μ₀ := by
      have hfn : ∀ x, F n x = (γ n)⁻¹ * (Real.exp (γ n * L x) * T x - T x) := fun x => by
        simp only [F]; field_simp [(hγ_pos n).ne']
      simp_rw [hfn]
      rw [integral_const_mul, integral_sub
        ((hexp_int (γ n • h)).congr (Eventually.of_forall fun x => by dsimp only; rw [hL_eq x]))
        (hInt 0),
        hint0, sub_zero, ← mul_assoc, mul_inv_cancel₀ (hγ_pos n).ne', one_mul]
    rw [hsub] at h2
    have h3 : γ n * κdot h = γ n * (Real.exp (-(γ n) ^ 2 * q) * ∫ x, F n x ∂μ₀) := by
      linarith
    exact mul_left_cancel₀ (hγ_pos n).ne' h3
  have hκ_lim : Tendsto (fun n => Real.exp (-(γ n) ^ 2 * q) * ∫ x, F n x ∂μ₀) atTop
      (𝓝 (∫ x, L x * T x ∂μ₀)) := by
    have hexp_lim : Tendsto (fun n => Real.exp (-(γ n) ^ 2 * q)) atTop (𝓝 1) := by
      have harg : Tendsto (fun n => -(γ n) ^ 2 * q) atTop (𝓝 0) := by
        simpa using ((hγ_lim.pow 2).neg).mul_const q
      have hcomp := (Real.continuous_exp.continuousAt.tendsto).comp harg
      simpa [Function.comp_def, Real.exp_zero] using hcomp
    simpa [one_mul] using hexp_lim.mul hdct
  have hκ_int : κdot h = ∫ x, L x * T x ∂μ₀ := by
    have hconst : Tendsto (fun _ : ℕ => κdot h) atTop (𝓝 (κdot h)) := tendsto_const_nhds
    have hsame : (fun _ : ℕ => κdot h) =
        fun n => Real.exp (-(γ n) ^ 2 * q) * ∫ x, F n x ∂μ₀ :=
      funext hκ_eq_n
    rw [hsame] at hconst
    exact tendsto_nhds_unique hconst hκ_lim
  -- Step 4: Pull the continuous linear functional `v ↦ hᵀ J v` out of the Bochner integral
  let φ : EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun v => dotProduct h (J *ᵥ v)
        map_add' := fun u v => by
          simp [WithLp.ofLp_add, Matrix.mulVec_add, dotProduct_add]
        map_smul' := fun c v => by
          simp [WithLp.ofLp_smul, Matrix.mulVec_smul, dotProduct_smul] }
  have hpull : φ m = ∫ x, φ (T x • x.1) ∂μ₀ :=
    (ContinuousLinearMap.integral_comp_comm φ hm_int).symm
  have hφ_eq : ∀ x : EuclideanSpace ℝ (Fin k) × I, φ (T x • x.1) = L x * T x := fun x => by
    simp only [φ, L, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
      WithLp.ofLp_smul, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, mul_comm]
  simp_rw [hφ_eq] at hpull
  exact hκ_int.trans hpull.symm

end WantedExt.Economics.PositiveHomogeneousUnbiasedEstimator
