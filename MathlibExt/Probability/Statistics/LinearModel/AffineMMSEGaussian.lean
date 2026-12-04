/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.ConditionalExpectation
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Def
public import Mathlib.Probability.Distributions.Gaussian.Real
public import MathlibExt.Probability.Statistics.LinearModel.AffineMMSE
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Independence.Integration

/-!
# Gaussian identification of the affine minimum mean-square-error estimator

For jointly Gaussian square-integrable random vectors `X` and `Y` with positive definite
observation covariance, the affine MMSE residual is uncorrelated with `Y` and therefore
independent of `Y`. Consequently, the affine MMSE predictor agrees almost everywhere with
`E[X | Y]` and attains the minimum mean squared error over all square-integrable measurable
functions of `Y`.

A counterexample with `Y ~ N(0, 1)` and `X = Y^2` shows that the joint Gaussian hypothesis
cannot be dropped.

## References

* B. D. O. Anderson and J. B. Moore, [*Optimal Filtering*][source], §5.2, Theorems 2.1–2.2
  (printed pp. 93–94), nonsingular case.

[source]: https://users.cecs.anu.edu.au/~john/papers/BOOK/B02.PDF#page=103
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix
open scoped Matrix NNReal

namespace MathlibExt.Probability.Statistics.LinearModel.AffineMMSE

private theorem memLp_coord {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {μ : Measure Ω}
    {Z : Ω → Fin n → ℝ} (hZ : MemLp Z 2 μ) (i : Fin n) :
    MemLp (fun ω ↦ Z ω i) 2 μ :=
  hZ.norm.mono' ((continuous_apply i).comp_aestronglyMeasurable hZ.aestronglyMeasurable)
    (ae_of_all _ fun ω ↦ norm_le_pi_norm (Z ω) i)

private theorem hasGaussianLaw_sub_mulVec_prod {Ω : Type*} [MeasurableSpace Ω] {n p : ℕ}
    {μ : Measure Ω} {X : Ω → Fin n → ℝ} {Y : Ω → Fin p → ℝ}
    (hGaussian : HasGaussianLaw (fun ω ↦ (X ω, Y ω)) μ) (K : Matrix (Fin n) (Fin p) ℝ) :
    HasGaussianLaw (fun ω ↦ (X ω - K *ᵥ Y ω, Y ω)) μ := by
  let Lₗ : ((Fin n → ℝ) × (Fin p → ℝ)) →ₗ[ℝ] ((Fin n → ℝ) × (Fin p → ℝ)) :=
    { toFun := fun xy ↦ (xy.1 - K *ᵥ xy.2, xy.2)
      map_add' := fun a b ↦ by
        ext i
        · simp only [Prod.fst_add, Prod.snd_add, Pi.sub_apply, Pi.add_apply, Matrix.mulVec_add]
          ring
        · rfl
      map_smul' := fun c a ↦ by
        ext i
        · simp only [Prod.smul_fst, Prod.smul_snd, Pi.sub_apply, Pi.smul_apply,
            Matrix.mulVec_smul, smul_eq_mul, RingHom.id_apply]
          ring
        · rfl }
  exact hGaussian.map Lₗ.toContinuousLinearMap

private theorem continuous_mulVec_add {n p : ℕ} (K : Matrix (Fin n) (Fin p) ℝ) (b : Fin n → ℝ) :
    Continuous (fun y : Fin p → ℝ ↦ K *ᵥ y + b) :=
  (Matrix.mulVecLin K).toContinuousLinearMap.continuous.add continuous_const

/-- Let `X` and `Y` be jointly Gaussian, measurable, square-integrable real random vectors on a
probability space, with positive definite observation covariance `S = Cov(Y, Y)`. The affine
predictor with slope `K = Cov(X, Y) S⁻¹` and intercept `b₀ = E[X] - K E[Y]` agrees almost everywhere
with the conditional expectation of `X` given `Y`. Its mean squared Euclidean error is therefore
no greater than that of any square-integrable measurable function of `Y`.

Source: B. D. O. Anderson and J. B. Moore, [*Optimal Filtering*][source], §5.2, Theorems 2.1–2.2
(printed pp. 93–94), nonsingular case.

[source]: https://users.cecs.anu.edu.au/~john/papers/BOOK/B02.PDF#page=103 -/
theorem affineMinimumMeanSquareError {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {n p : ℕ} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → Fin n → ℝ) (Y : Ω → Fin p → ℝ)
    (hX : Measurable X) (hY : Measurable Y) (hX₂ : MemLp X 2 μ) (hY₂ : MemLp Y 2 μ)
    (hYY : (crossCovariance μ Y Y).PosDef) (hGaussian : HasGaussianLaw (fun ω => (X ω, Y ω)) μ) :
    let K := slope μ X Y
    let b₀ := intercept μ X Y
    let R₀ := affineResidual X Y K b₀
    (condExp (MeasurableSpace.comap Y inferInstance) μ X =ᵐ[μ]
      fun ω => K *ᵥ Y ω + b₀) ∧
    ∀ f : (Fin p → ℝ) → (Fin n → ℝ), Measurable f → MemLp (f ∘ Y) 2 μ →
      meanSquare μ R₀ ≤ meanSquare μ (fun ω => X ω - f (Y ω)) := by
  let K := slope μ X Y
  let b₀ := intercept μ X Y
  let R₀ := affineResidual X Y K b₀
  have hX_coord : ∀ i, MemLp (fun ω ↦ X ω i) 2 μ := memLp_coord hX₂
  have hY_coord : ∀ j, MemLp (fun ω ↦ Y ω j) 2 μ := memLp_coord hY₂
  obtain ⟨hmean, hcov⟩ := affineMMSE_orthogonality hX_coord hY_coord hYY
  have hmean_i : ∀ i, ∫ ω, R₀ ω i ∂μ = 0 := fun i ↦ by
    have := congrFun hmean i
    simpa [vectorMean, R₀, K, b₀] using this
  have hcov_ij : ∀ i j, cov[fun ω ↦ R₀ ω i, fun ω ↦ Y ω j; μ] = 0 := fun i j ↦ by
    have := congrFun (congrFun hcov i) j
    simpa [crossCovariance, R₀, K, b₀] using this
  let LK : (Fin p → ℝ) →L[ℝ] (Fin n → ℝ) := (Matrix.mulVecLin K).toContinuousLinearMap
  have hKY_memLp : MemLp (fun ω ↦ K *ᵥ Y ω) 2 μ :=
    (hY₂.norm.const_mul ‖LK‖).mono'
      (LK.continuous.comp_aestronglyMeasurable hY₂.aestronglyMeasurable)
      (ae_of_all _ fun ω ↦ LK.le_opNorm (Y ω))
  let Z : Ω → Fin n → ℝ := fun ω ↦ X ω - K *ᵥ Y ω
  have hZ_gauss : HasGaussianLaw (fun ω ↦ (Z ω, Y ω)) μ :=
    hasGaussianLaw_sub_mulVec_prod hGaussian K
  have hZ_memLp : MemLp Z 2 μ := hX₂.sub hKY_memLp
  have hZ_coord : ∀ i, MemLp (fun ω ↦ Z ω i) 2 μ := memLp_coord hZ_memLp
  have hZ_cov : ∀ i j, cov[fun ω ↦ Z ω i, fun ω ↦ Y ω j; μ] = 0 := fun i j ↦ by
    have hEq : (fun ω ↦ R₀ ω i) = (fun ω ↦ Z ω i + (-b₀ i)) := by
      funext ω
      simp only [R₀, Z, affineResidual, Pi.sub_apply, Pi.add_apply]
      ring
    have hc := hcov_ij i j
    rw [hEq, covariance_add_const_left ((hZ_coord i).integrable one_le_two)] at hc
    exact hc
  have hIndepZY : IndepFun Z Y μ :=
    HasGaussianLaw.indepFun_of_covariance_eval (X := fun i ω ↦ Z ω i) (Y := fun j ω ↦ Y ω j)
      hZ_gauss hZ_cov
  have hR₀_eq_sub : R₀ = (fun z ↦ z - b₀) ∘ Z := by
    funext ω i
    simp only [R₀, Z, affineResidual, Function.comp_apply, Pi.sub_apply, Pi.add_apply]
    ring
  have hIndepRY : IndepFun R₀ Y μ := by
    rw [hR₀_eq_sub]
    exact hIndepZY.comp (measurable_id.sub measurable_const) measurable_id
  have hpred_cont : Continuous (fun y : Fin p → ℝ ↦ K *ᵥ y + b₀) :=
    continuous_mulVec_add K b₀
  have hpred_meas : Measurable (fun ω ↦ K *ᵥ Y ω + b₀) := hpred_cont.measurable.comp hY
  have hR₀_meas : Measurable R₀ := hX.sub hpred_meas
  have hpred_memLp : MemLp (fun ω ↦ K *ᵥ Y ω + b₀) 2 μ := hKY_memLp.add (memLp_const b₀)
  have hR₀_memLp : MemLp R₀ 2 μ := hX₂.sub hpred_memLp
  have hR₀_coord : ∀ i, MemLp (fun ω ↦ R₀ ω i) 2 μ := memLp_coord hR₀_memLp
  have hR₀_int : Integrable R₀ μ := hR₀_memLp.integrable one_le_two
  have hpred_int : Integrable (fun ω ↦ K *ᵥ Y ω + b₀) μ := hpred_memLp.integrable one_le_two
  have hR₀_int_zero : ∫ ω, R₀ ω ∂μ = 0 := by
    funext i
    have hcomm :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).integral_comp_comm hR₀_int
    simpa [hmean_i i] using hcomm.symm
  dsimp only
  refine ⟨?_, ?_⟩
  · let mY : MeasurableSpace Ω := MeasurableSpace.comap Y inferInstance
    let mR : MeasurableSpace Ω := MeasurableSpace.comap R₀ inferInstance
    have hleY : mY ≤ mΩ := hY.comap_le
    have hleR : mR ≤ mΩ := hR₀_meas.comap_le
    have hR_sm : StronglyMeasurable[mR] R₀ :=
      (comap_measurable R₀).stronglyMeasurable
    have hpred_sm : StronglyMeasurable[mY] (fun ω ↦ K *ᵥ Y ω + b₀) :=
      (hpred_cont.measurable.comp (comap_measurable Y)).stronglyMeasurable
    have hceR : condExp mY μ R₀ =ᵐ[μ] fun _ ↦ (0 : Fin n → ℝ) := by
      have h := condExp_indep_eq hleR hleY hR_sm hIndepRY
      simpa [hR₀_int_zero] using h
    have hceP : condExp mY μ (fun ω ↦ K *ᵥ Y ω + b₀) = fun ω ↦ K *ᵥ Y ω + b₀ :=
      condExp_of_stronglyMeasurable hleY hpred_sm hpred_int
    have hX_split : X = R₀ + fun ω ↦ K *ᵥ Y ω + b₀ := by
      funext ω i
      simp only [R₀, affineResidual, Pi.add_apply, Pi.sub_apply]
      ring
    conv_lhs => rw [hX_split]
    filter_upwards [condExp_add hR₀_int hpred_int mY, hceR] with ω hadd hR0
    rw [hadd, Pi.add_apply, hR0, hceP, zero_add]
  · intro f hf hfY
    let g : Ω → Fin n → ℝ := fun ω ↦ (K *ᵥ Y ω + b₀) - f (Y ω)
    have hg_memLp : MemLp g 2 μ := hpred_memLp.sub hfY
    have hg_coord : ∀ i, MemLp (fun ω ↦ g ω i) 2 μ := memLp_coord hg_memLp
    have hIndepRg : IndepFun R₀ g μ :=
      hIndepRY.comp measurable_id (hpred_cont.measurable.sub hf)
    have hXf_coord : ∀ i, MemLp (fun ω ↦ (X ω - f (Y ω)) i) 2 μ :=
      memLp_coord (hX₂.sub hfY)
    have hR₀_sq_int : ∀ i, Integrable (fun ω ↦ (R₀ ω i) ^ 2) μ := fun i ↦
      (hR₀_coord i).integrable_sq
    have hg_sq_int : ∀ i, Integrable (fun ω ↦ (g ω i) ^ 2) μ := fun i ↦ (hg_coord i).integrable_sq
    have hcross_int : ∀ i, Integrable (fun ω ↦ R₀ ω i * g ω i) μ := fun i ↦
      (hR₀_coord i).integrable_mul (hg_coord i)
    have hcross_zero : ∀ i, ∫ ω, R₀ ω i * g ω i ∂μ = 0 := fun i ↦ by
      have hi : IndepFun (fun ω ↦ R₀ ω i) (fun ω ↦ g ω i) μ :=
        hIndepRg.comp (measurable_pi_apply i) (measurable_pi_apply i)
      rw [hi.integral_fun_mul_eq_mul_integral (hR₀_coord i).aestronglyMeasurable
        (hg_coord i).aestronglyMeasurable, hmean_i i, zero_mul]
    rw [meanSquare, meanSquare, integral_finsetSum _ fun i _ ↦ hR₀_sq_int i,
      integral_finsetSum _ fun i _ ↦ (hXf_coord i).integrable_sq]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hpoint : (fun ω ↦ ((X ω - f (Y ω)) i) ^ 2) =
        fun ω ↦ ((R₀ ω i) ^ 2 + 2 * (R₀ ω i * g ω i)) + (g ω i) ^ 2 := by
      funext ω
      simp only [R₀, g, affineResidual, Pi.sub_apply, Pi.add_apply]
      ring
    have hterm1 : Integrable (fun ω ↦ (R₀ ω i) ^ 2 + 2 * (R₀ ω i * g ω i)) μ :=
      (hR₀_sq_int i).add ((hcross_int i).const_mul 2)
    rw [hpoint, integral_add hterm1 (hg_sq_int i),
      integral_add (hR₀_sq_int i) ((hcross_int i).const_mul 2), integral_const_mul,
      hcross_zero i, mul_zero, add_zero]
    have hnonneg : 0 ≤ ∫ ω, (g ω i) ^ 2 ∂μ := integral_nonneg fun ω ↦ sq_nonneg _
    linarith

private theorem integral_pow_two_gaussianReal_zero_one :
    ∫ y : ℝ, y ^ 2 ∂gaussianReal 0 1 = 1 := by
  have hvar := variance_fun_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_eq_integral measurable_id'.aemeasurable, integral_id_gaussianReal] at hvar
  simpa using hvar

private theorem integral_pow_three_gaussianReal_zero_one :
    ∫ y : ℝ, y ^ 3 ∂gaussianReal 0 1 = 0 := by
  have hmap : (gaussianReal 0 1).map (fun y : ℝ ↦ -y) = gaussianReal 0 1 := by
    simpa using gaussianReal_map_neg (μ := 0) (v := 1)
  have hsym : ∫ y : ℝ, y ^ 3 ∂gaussianReal 0 1 = ∫ y : ℝ, (-y) ^ 3 ∂gaussianReal 0 1 := by
    conv_lhs => rw [← hmap]
    rw [integral_map (by fun_prop) (by fun_prop)]
  have hneg : (∫ y : ℝ, (-y) ^ 3 ∂gaussianReal 0 1) = -(∫ y : ℝ, y ^ 3 ∂gaussianReal 0 1) := by
    simp_rw [show ∀ y : ℝ, (-y) ^ 3 = -(y ^ 3) by intro y; ring]
    exact integral_neg _
  linarith

private theorem integral_pow_four_gaussianReal_zero_one :
    ∫ y : ℝ, y ^ 4 ∂gaussianReal 0 1 = 3 := by
  have hmgf : ∫ y : ℝ, y ^ 4 ∂gaussianReal 0 1 =
      iteratedDeriv 4 (mgf (fun y : ℝ ↦ y) (gaussianReal 0 1)) 0 := by
    rw [iteratedDeriv_mgf_zero] <;> simp
  rw [hmgf, mgf_fun_id_gaussianReal]
  have hfun : (fun t : ℝ ↦ Real.exp (0 * t + (1 : ℝ≥0) * t ^ 2 / 2)) =
      fun t : ℝ ↦ Real.exp (t ^ 2 / 2) := by
    ext t
    simp
  rw [hfun]
  have hd1 : deriv (fun t : ℝ ↦ Real.exp (t ^ 2 / 2)) =
      fun t : ℝ ↦ t * Real.exp (t ^ 2 / 2) := by
    ext t
    rw [_root_.deriv_exp (by fun_prop)]
    simp only [deriv_div_const, differentiableAt_fun_id, deriv_fun_pow,
      Nat.add_one_sub_one, pow_one, deriv_id'', mul_one, Nat.cast_ofNat]
    ring
  have hd2 : deriv (fun t : ℝ ↦ t * Real.exp (t ^ 2 / 2)) =
      fun t : ℝ ↦ (t ^ 2 + 1) * Real.exp (t ^ 2 / 2) := by
    ext t
    rw [deriv_fun_mul (by fun_prop) (by fun_prop), deriv_id'', hd1]
    ring
  have hd3 : deriv (fun t : ℝ ↦ (t ^ 2 + 1) * Real.exp (t ^ 2 / 2)) =
      fun t : ℝ ↦ (t ^ 3 + 3 * t) * Real.exp (t ^ 2 / 2) := by
    ext t
    rw [deriv_fun_mul (by fun_prop) (by fun_prop), deriv_fun_add (by fun_prop) (by fun_prop),
      deriv_const', deriv_fun_pow (by fun_prop), deriv_id'', hd1]
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_one, add_zero]
    ring
  have hd4 : deriv (fun t : ℝ ↦ (t ^ 3 + 3 * t) * Real.exp (t ^ 2 / 2)) =
      fun t : ℝ ↦ (t ^ 4 + 6 * t ^ 2 + 3) * Real.exp (t ^ 2 / 2) := by
    ext t
    rw [deriv_fun_mul (by fun_prop) (by fun_prop), deriv_fun_add (by fun_prop) (by fun_prop),
      deriv_fun_pow (by fun_prop), deriv_const_mul _ (by fun_prop), deriv_id'', hd1]
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, mul_one]
    ring
  rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one,
    hd1, hd2, hd3, hd4]
  norm_num

/-- With standard normal observation `Y` and target `X = Y²`, the best scalar affine predictor
is the constant `1`, whereas the conditional mean given `Y` is `Y²`. The displayed quadratic
risk identity makes the affine minimizer unique. This illustrates the need for the joint
Gaussian hypothesis in `affineMinimumMeanSquareError`. -/
theorem gaussianSquareAffineCounterexample :
    let μ := gaussianReal 0 1
    let Y : ℝ → ℝ := id
    let X : ℝ → ℝ := fun y => y ^ 2
    (∀ a b : ℝ, (∫ y, (X y - (a * Y y + b)) ^ 2 ∂μ) = 2 + a ^ 2 + (b - 1) ^ 2) ∧
    (condExp (MeasurableSpace.comap Y inferInstance) μ X =ᵐ[μ] X) ∧
    ¬ (X =ᵐ[μ] fun _ => (1 : ℝ)) := by
  let μ := gaussianReal 0 1
  let Y : ℝ → ℝ := id
  let X : ℝ → ℝ := fun y ↦ y ^ 2
  have hint_pow (k : ℕ) : Integrable (fun y : ℝ ↦ y ^ k) μ := by
    cases k with
    | zero => simp
    | succ k =>
      have hmem : MemLp (id : ℝ → ℝ) (k + 1 : ℕ) μ := by
        simpa using memLp_id_gaussianReal ((k + 1 : ℕ) : ℝ≥0)
      have hnorm : Integrable (fun y : ℝ ↦ ‖y‖ ^ (k + 1)) μ :=
        hmem.integrable_norm_pow (Nat.succ_ne_zero k)
      refine hnorm.mono (by fun_prop) (ae_of_all _ fun y ↦ ?_)
      simp [norm_pow]
  have hrisk : ∀ a b : ℝ, (∫ y, (X y - (a * Y y + b)) ^ 2 ∂μ) = 2 + a ^ 2 + (b - 1) ^ 2 := by
    intro a b
    have hexp : (fun y : ℝ ↦ (X y - (a * Y y + b)) ^ 2) =
        fun y : ℝ ↦
          (((y ^ 4 + (-2 * a) * y ^ 3) + (a ^ 2 - 2 * b) * y ^ 2) + (2 * a * b) * y) + b ^ 2 := by
      funext y
      dsimp only [X, Y, id]
      ring
    have h4 : Integrable (fun y : ℝ ↦ y ^ 4) μ := hint_pow 4
    have h3 : Integrable (fun y : ℝ ↦ (-2 * a) * y ^ 3) μ := (hint_pow 3).const_mul _
    have h2 : Integrable (fun y : ℝ ↦ (a ^ 2 - 2 * b) * y ^ 2) μ := (hint_pow 2).const_mul _
    have h1 : Integrable (fun y : ℝ ↦ (2 * a * b) * y) μ := by
      simpa using (hint_pow 1).const_mul (2 * a * b)
    have h0 : Integrable (fun _ : ℝ ↦ b ^ 2) μ := integrable_const _
    have h43 : Integrable (fun y : ℝ ↦ y ^ 4 + (-2 * a) * y ^ 3) μ := h4.add h3
    have h432 : Integrable (fun y : ℝ ↦ (y ^ 4 + (-2 * a) * y ^ 3) + (a ^ 2 - 2 * b) * y ^ 2) μ :=
      h43.add h2
    have h4321 : Integrable (fun y : ℝ ↦
        ((y ^ 4 + (-2 * a) * y ^ 3) + (a ^ 2 - 2 * b) * y ^ 2) + (2 * a * b) * y) μ :=
      h432.add h1
    rw [hexp, integral_add h4321 h0, integral_add h432 h1, integral_add h43 h2, integral_add h4 h3,
      integral_const_mul, integral_const_mul, integral_const_mul,
      integral_const, probReal_univ, one_smul,
      integral_pow_four_gaussianReal_zero_one,
      integral_pow_three_gaussianReal_zero_one,
      integral_pow_two_gaussianReal_zero_one,
      integral_id_gaussianReal]
    ring
  refine ⟨hrisk, ?_, ?_⟩
  · have hcomap : MeasurableSpace.comap Y Real.measurableSpace = Real.measurableSpace := by
      ext s
      simp [MeasurableSpace.measurableSet_comap, Y]
    have hce : condExp (MeasurableSpace.comap Y inferInstance) μ X = X := by
      rw [hcomap]
      exact condExp_of_stronglyMeasurable le_rfl (by fun_prop) (hint_pow 2)
    exact Filter.EventuallyEq.of_eq hce
  · intro hae
    have hzero : ∫ y, (X y - (0 * Y y + 1)) ^ 2 ∂μ = 0 := by
      have hcongr : (fun y ↦ (X y - (0 * Y y + 1)) ^ 2) =ᵐ[μ] fun _ ↦ (0 : ℝ) := by
        filter_upwards [hae] with y hy
        simp [X, hy]
      rw [integral_congr_ae hcongr, integral_zero]
    have htwo := hrisk 0 1
    linarith

end MathlibExt.Probability.Statistics.LinearModel.AffineMMSE
