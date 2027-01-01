/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Statistics.GeneralizedLeastSquares
public import Domains.Biology.StatisticalGenetics.ProximalContamination
public import MathlibExt.Probability.Statistics.LinearModel.Sampling
public import MathlibExt.Probability.Distributions.ChiSquare
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.CDF
public import Mathlib.Analysis.Matrix.PosDef
public import Domains.Biology.StatisticalGenetics.SibPairHasemanElstonWald
public import Domains.Biology.StatisticalGenetics.EffectiveSampleSizeBenchmark
import MathlibExt.Probability.Distributions.GaussianConditioning
import MathlibExt.Probability.Statistics.MultivariateCLTCovarianceMatrix
import Mathlib.Tactic.FieldSimp

/-!
# Effective sample size of a mixed-model association test

The generalized least-squares (GLS) test of a genotype vector `w` against a phenotype with
covariance `V` has sampling variance `1 / (wᵀ V⁻¹ w)`. Dividing the sampling variance `1 / (wᵀ w)`
of the test on unrelated individuals by it gives the effective sample size multiplier.

## Main definitions

* `glsEstimate`: the GLS estimate of the effect of the genotype.
* `essMultiplier`, `effectiveSampleSize`: the multiplier and `N` times it.
* `noncentralChiSquareOne`: the noncentral chi-square law with one degree of freedom.

## Main results

* `effective_sample_size`: the law and power of the mixed-model statistic, the closed forms of the
  ESS multiplier, the mean of `benchmarkMultiplier` over random genotypes, and the spectral forms
  of that mean.

## Implementation notes

* The theorem keeps the full name of the wanted statement it proves, so that its page stays
  linked.
* The GLS estimate is the dot product of the phenotype with the single row of the GLS matrix, so
  its Gaussian law is that of a linear form, and the least-squares estimate is the case `V = 1`.
* The noncentrality `β² / v` determines the mean `β / √v` of the standardized estimate up to sign,
  which its square forgets.
* `V = s A + t I` is diagonal in an eigenbasis of `A`, with entries `s λᵢ + t`; they are nonzero
  because `det V` is.
-/

@[expose] public section

namespace WantedExt.Biology.EffectiveSampleSizeWanted

open Matrix MeasureTheory ProbabilityTheory
open MathlibExt.Probability.Statistics.GeneralizedLeastSquares
open MathlibExt.Probability.Statistics.LinearModel
open MathlibExt.Biology.StatisticalGenetics.ProximalContamination
open WantedExt.Biology.SibPairHasemanElstonWanted (waldNoncentrality)

/-- The generalized least-squares estimate of the effect of the genotype vector `w` on the
phenotype vector `y` under the covariance `V`: the single entry of
`glsMatrix (genotypeDesign w) V *ᵥ y`. -/
noncomputable def glsEstimate {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : Matrix ι ι ℝ) (w y : ι → ℝ) : ℝ :=
  (glsMatrix (genotypeDesign w) V *ᵥ y) 0

/-- The ESS multiplier `samplingVariance 1 w / samplingVariance V w`: the unrelated-regression
sampling variance (identity covariance, unit residual variance) divided by the GLS sampling
variance under `V`. -/
noncomputable def essMultiplier {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : Matrix ι ι ℝ) (w : ι → ℝ) : ℝ :=
  samplingVariance 1 w / samplingVariance V w

/-- The effective sample size: the number of individuals `N` times the ESS multiplier. -/
noncomputable def effectiveSampleSize {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : Matrix ι ι ℝ) (w : ι → ℝ) : ℝ :=
  (Fintype.card ι : ℝ) * essMultiplier V w

/-- The noncentral chi-square law with one degree of freedom and noncentrality `δ`: the law of
the square of a unit-variance Gaussian with mean `√δ`. A negative `δ` gives the central law, as
`√δ = 0` there. -/
noncomputable def noncentralChiSquareOne (δ : ℝ) : Measure ℝ :=
  (gaussianReal (Real.sqrt δ) 1).map (fun z : ℝ => z ^ 2)

section Algebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {V : Matrix ι ι ℝ}

private theorem inv_form_pos (hV : V.PosDef) {w : ι → ℝ} (hw : w ≠ 0) :
    0 < w ⬝ᵥ (V⁻¹ *ᵥ w) := by
  simpa only [star_trivial] using hV.inv.dotProduct_mulVec_pos hw

private theorem gram_apply (V : Matrix ι ι ℝ) (w : ι → ℝ) :
    ((genotypeDesign w)ᵀ * V⁻¹ * genotypeDesign w) 0 0 = w ⬝ᵥ (V⁻¹ *ᵥ w) := by
  rw [Matrix.mul_assoc]
  rfl

private theorem glsEstimate_eq (V : Matrix ι ι ℝ) (w y : ι → ℝ) :
    glsEstimate V w y = (w ⬝ᵥ (V⁻¹ *ᵥ y)) / (w ⬝ᵥ (V⁻¹ *ᵥ w)) := by
  rw [glsEstimate, glsMatrix, ← mulVec_mulVec, ← mulVec_mulVec,
    inv_subsingleton ((genotypeDesign w)ᵀ * V⁻¹ * genotypeDesign w), mulVec_diagonal,
    gram_apply, Ring.inverse_eq_inv', div_eq_inv_mul]
  rfl

private theorem samplingVariance_eq (hV : V.PosDef) (w : ι → ℝ) :
    samplingVariance V w = (w ⬝ᵥ (V⁻¹ *ᵥ w))⁻¹ := by
  rcases eq_or_ne w 0 with rfl | hw
  · have h0 : genotypeDesign (0 : ι → ℝ) = 0 := rfl
    simp [samplingVariance, glsMatrix, h0]
  · have hX : IsUnit ((genotypeDesign w)ᵀ * V⁻¹ * genotypeDesign w) := by
      rw [isUnit_iff_isUnit_det, det_fin_one, gram_apply]
      exact (inv_form_pos hV hw).ne'.isUnit
    rw [samplingVariance]
    dsimp only
    rw [glsMatrix_mul_mul_transpose hV hX, inv_subsingleton, diagonal_apply_eq,
      gram_apply, Ring.inverse_eq_inv']

/-- The sampling variance is the quadratic form of `V` at the row of the GLS matrix. -/
private theorem samplingVariance_eq_form (V : Matrix ι ι ℝ) (w : ι → ℝ) :
    samplingVariance V w =
      glsMatrix (genotypeDesign w) V 0 ⬝ᵥ (V *ᵥ glsMatrix (genotypeDesign w) V 0) := by
  rw [samplingVariance]
  dsimp only
  rw [Matrix.mul_assoc]
  rfl

private theorem samplingVariance_pos (hV : V.PosDef) {w : ι → ℝ} (hw : w ≠ 0) :
    0 < samplingVariance V w := by
  rw [samplingVariance_eq hV]
  exact inv_pos.2 (inv_form_pos hV hw)

private theorem mmChiSq_eq (hV : V.PosDef) {w : ι → ℝ} (hw : w ≠ 0) (y : ι → ℝ) :
    mmChiSq V w y = glsEstimate V w y ^ 2 / samplingVariance V w := by
  have hq := (inv_form_pos hV hw).ne'
  rw [mmChiSq, glsEstimate_eq, samplingVariance_eq hV]
  field_simp

private theorem benchmarkMultiplier_eq_form (hV : V.PosDef) (w : ι → ℝ) :
    benchmarkMultiplier V w = w ⬝ᵥ (V⁻¹ *ᵥ w) / Fintype.card ι := by
  rw [benchmarkMultiplier, samplingVariance_eq hV, one_div, mul_inv, inv_inv, inv_mul_eq_div]

/-- Traces of `V⁻¹` and `V⁻¹ A` for `V = s A + t I`, from the eigenvalues of `A`. -/
private theorem trace_inv_shift {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (hV : V.PosDef)
    {s t : ℝ} (hVA : V = s • A + t • (1 : Matrix ι ι ℝ)) :
    (V⁻¹ * 1).trace = ∑ i, (s * hA.eigenvalues i + t)⁻¹ ∧
      (V⁻¹ * A).trace = ∑ i, hA.eigenvalues i / (s * hA.eigenvalues i + t) := by
  obtain ⟨U, h1, h2, hAd⟩ : ∃ U : Matrix ι ι ℝ, star U * U = 1 ∧ U * star U = 1 ∧
      A = U * diagonal hA.eigenvalues * star U := by
    refine ⟨hA.eigenvectorUnitary, Unitary.coe_star_mul_self _, Unitary.coe_mul_star_self _, ?_⟩
    have h := hA.spectral_theorem
    rwa [Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id, Function.id_comp] at h
  obtain ⟨d, hd⟩ : ∃ d : ι → ℝ, ∀ i, d i = s * hA.eigenvalues i + t := ⟨_, fun _ => rfl⟩
  have hdiag : diagonal d = s • diagonal hA.eigenvalues + t • 1 := by
    ext i j
    rcases eq_or_ne i j with rfl | hij
    · simp [hd]
    · simp [hij]
  have hVd : V = U * diagonal d * star U := by
    rw [hdiag, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, ← hAd,
      Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, h2, hVA]
  have hdet : V.det = ∏ i, d i := by
    rw [hVd, det_mul, det_mul, det_diagonal, mul_right_comm, ← det_mul, h2, det_one, one_mul]
  have hd0 : ∀ i, d i ≠ 0 := fun i hi =>
    hV.det_pos.ne' (hdet.trans (Finset.prod_eq_zero (Finset.mem_univ i) hi))
  have hinv : V⁻¹ = U * diagonal (fun i => (d i)⁻¹) * star U := by
    refine Matrix.inv_eq_right_inv ?_
    have hdd : (fun i => d i * (d i)⁻¹) = fun _ => 1 := funext fun i => mul_inv_cancel₀ (hd0 i)
    calc V * (U * diagonal (fun i => (d i)⁻¹) * star U)
        = U * (diagonal d * (star U * U) * diagonal (fun i => (d i)⁻¹)) * star U := by
          rw [hVd]
          simp only [Matrix.mul_assoc]
      _ = 1 := by
          rw [h1, Matrix.mul_one, diagonal_mul_diagonal, hdd, diagonal_one, Matrix.mul_one, h2]
  have key : ∀ f : ι → ℝ, (V⁻¹ * (U * diagonal f * star U)).trace = ∑ i, (d i)⁻¹ * f i := by
    intro f
    calc (V⁻¹ * (U * diagonal f * star U)).trace
        = (U * (diagonal (fun i => (d i)⁻¹) * (star U * U) * diagonal f * star U)).trace := by
          rw [hinv]
          simp only [Matrix.mul_assoc]
      _ = ∑ i, (d i)⁻¹ * f i := by
          rw [trace_mul_comm, h1, Matrix.mul_one, diagonal_mul_diagonal, Matrix.mul_assoc, h1,
            Matrix.mul_one, trace_diagonal]
  constructor
  · have h := key fun _ => 1
    rw [diagonal_one, Matrix.mul_one, h2] at h
    exact h.trans (Finset.sum_congr rfl fun i _ => by rw [mul_one, hd])
  · have h := key hA.eigenvalues
    rw [← hAd] at h
    exact h.trans (Finset.sum_congr rfl fun i _ => by rw [inv_mul_eq_div, hd])

end Algebra

section Law

variable {ι Ω : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- A linear form of a vector with law `N(m, V)` has law `N(a ⬝ᵥ m, a ⬝ᵥ V a)`. -/
private theorem hasLaw_linearForm [DecidableEq ι] {V : Matrix ι ι ℝ} (hV : V.PosSemidef)
    {m : ι → ℝ} {Y : Ω → ι → ℝ}
    (hY : HasLaw (fun ω => WithLp.toLp 2 (Y ω)) (multivariateGaussian (WithLp.toLp 2 m) V) μ)
    (a : ι → ℝ) :
    HasLaw (fun ω => a ⬝ᵥ Y ω) (gaussianReal (a ⬝ᵥ m) (a ⬝ᵥ (V *ᵥ a)).toNNReal) μ := by
  have hshift : HasLaw (fun x => -WithLp.toLp 2 m + x) (multivariateGaussian 0 V)
      (multivariateGaussian (WithLp.toLp 2 m) V) :=
    ⟨by fun_prop, by rw [MetaMathlibExt.map_add_multivariateGaussian, neg_add_cancel]⟩
  have h := gaussianReal_add_const
    (CDIS.hasLaw_inner_multivariateGaussian hV (hshift.fun_comp hY) (WithLp.toLp 2 a)) (a ⬝ᵥ m)
  rw [zero_add] at h
  refine h.congr (Filter.Eventually.of_forall fun ω => ?_)
  simp only [inner_add_left, inner_neg_left, EuclideanSpace.inner_toLp_toLp, star_trivial]
  ring

/-- For a phenotype with law `N(β w, V)` the GLS estimate has law `N(β, v)`. -/
private theorem hasLaw_glsEstimate [DecidableEq ι] {V : Matrix ι ι ℝ} (hV : V.PosDef)
    {w : ι → ℝ} (hw : w ≠ 0) {β : ℝ} {Y : Ω → ι → ℝ}
    (hY : HasLaw (fun ω => WithLp.toLp 2 (Y ω))
      (multivariateGaussian (WithLp.toLp 2 (β • w)) V) μ) :
    HasLaw (fun ω => glsEstimate V w (Y ω))
      (gaussianReal β (samplingVariance V w).toNNReal) μ := by
  have h := hasLaw_linearForm hV.posSemidef hY (glsMatrix (genotypeDesign w) V 0)
  have hmean : glsMatrix (genotypeDesign w) V 0 ⬝ᵥ (β • w) = β := by
    change glsEstimate V w (β • w) = β
    rw [glsEstimate_eq, mulVec_smul, dotProduct_smul, smul_eq_mul, mul_div_assoc,
      div_self (inv_form_pos hV hw).ne', mul_one]
  rw [hmean, ← samplingVariance_eq_form] at h
  exact h

private theorem variance_glsEstimate [DecidableEq ι] {V : Matrix ι ι ℝ} (hV : V.PosDef)
    {w : ι → ℝ} (hw : w ≠ 0) {β : ℝ} {Y : Ω → ι → ℝ}
    (hY : HasLaw (fun ω => WithLp.toLp 2 (Y ω))
      (multivariateGaussian (WithLp.toLp 2 (β • w)) V) μ) :
    Var[fun ω => glsEstimate V w (Y ω); μ] = samplingVariance V w := by
  rw [(hasLaw_glsEstimate hV hw hY).variance_eq, variance_id_gaussianReal,
    Real.coe_toNNReal _ (samplingVariance_pos hV hw).le]

/-- If `X` has law `N(β, v)` with `v > 0`, then `X² / v` has the noncentral `χ²₁` law with
noncentrality `β² / v`. -/
private theorem hasLaw_sq_div {X : Ω → ℝ} {β v : ℝ} (hv : 0 < v)
    (hX : HasLaw X (gaussianReal β v.toNNReal) μ) :
    HasLaw (fun ω => X ω ^ 2 / v) (noncentralChiSquareOne (β ^ 2 / v)) μ := by
  have hstd : HasLaw (fun ω => X ω / √v) (gaussianReal (β / √v) 1) μ := by
    have h := gaussianReal_div_const hX (√v)
    refine ⟨h.aemeasurable, h.map_eq.trans ?_⟩
    congr 1
    apply NNReal.eq
    rw [NNReal.coe_div, Real.coe_toNNReal _ hv.le, NNReal.coe_one]
    change v / √v ^ 2 = 1
    rw [Real.sq_sqrt hv.le, div_self hv.ne']
  have hsq : HasLaw (fun z : ℝ => z ^ 2) (noncentralChiSquareOne (β ^ 2 / v))
      (gaussianReal (β / √v) 1) := by
    refine ⟨by fun_prop, ?_⟩
    rw [noncentralChiSquareOne, Real.sqrt_div (sq_nonneg β), Real.sqrt_sq_eq_abs]
    rcases abs_choice β with h | h
    · rw [h]
    · rw [h, neg_div, ← gaussianReal_map_neg, Measure.map_map (by fun_prop) (by fun_prop)]
      congr 1
      funext z
      simp
  refine (hsq.fun_comp hstd).congr (Filter.Eventually.of_forall fun ω => ?_)
  simp only [div_pow, Real.sq_sqrt hv.le]

private theorem measure_lt_eq_one_sub_cdf [IsProbabilityMeasure μ] {X : Ω → ℝ} {ν : Measure ℝ}
    (hX : HasLaw X ν μ) (c : ℝ) : (μ {ω | c < X ω}).toReal = 1 - cdf ν c := by
  have hν : IsProbabilityMeasure ν := hX.isProbabilityMeasure_iff.1 inferInstance
  calc (μ {ω | c < X ω}).toReal = ν.real (Set.Iic c)ᶜ := by
        rw [Set.compl_Iic]
        exact hX.measureReal_eq (p := fun x => c < x) measurableSet_Ioi
    _ = 1 - cdf ν c := by rw [probReal_compl_eq_one_sub measurableSet_Iic, cdf_eq_real]

/-- Integrability and mean of the quadratic form of `A` at a mean-zero vector with covariance
matrix `S`. -/
private theorem quadraticForm_mean [IsProbabilityMeasure μ] {W : Ω → ι → ℝ} {S : Matrix ι ι ℝ}
    (hW : ∀ i, MemLp (fun ω => W ω i) 2 μ) (hmean : ∀ i, ∫ ω, W ω i ∂μ = 0)
    (hcov : ∀ i j, cov[fun ω => W ω i, fun ω => W ω j; μ] = S i j) (A : Matrix ι ι ℝ) :
    Integrable (fun ω => W ω ⬝ᵥ (A *ᵥ W ω)) μ ∧
      ∫ ω, W ω ⬝ᵥ (A *ᵥ W ω) ∂μ = (A * S).trace := by
  have hI : ∀ i j, Integrable (fun ω => A i j * (W ω j * W ω i)) μ := fun i j =>
    ((hW j).integrable_mul (hW i)).const_mul _
  have hval : ∀ i j, ∫ ω, W ω j * W ω i ∂μ = S j i := by
    intro i j
    rw [← hcov j i, covariance_eq_sub (hW j) (hW i)]
    simp [hmean]
  have hsum : ∀ ω, W ω ⬝ᵥ (A *ᵥ W ω) = ∑ i, ∑ j, A i j * (W ω j * W ω i) := by
    intro ω
    simp only [dotProduct, mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  simp only [hsum]
  refine ⟨integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hI i j, ?_⟩
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hI i j]
  change _ = ∑ i, (A * S) i i
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => hI i j, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun j _ => by rw [integral_const_mul, hval]

end Law

/-- **Effective sample size of a mixed-model association test.** Let `V` be a positive definite
covariance on a nonempty finite set of `N` individuals and `w ≠ 0` a fixed genotype vector, and
write `q = wᵀV⁻¹w`, `v` for the GLS sampling variance and `vLR` for the sampling variance with
identity covariance. Then `q > 0` and `v = 1/q > 0`, and for every phenotype vector `y` the GLS
estimate is `wᵀV⁻¹y / q` and the mixed-model statistic is the square of the estimate divided by
`v`. For a phenotype `Y ∼ N(βw, V)`, with no intercept or covariates, the estimate has variance
`v`, the statistic has the noncentral `χ²₁` law with noncentrality `β²/v = β²q` (the central
`χ²₁` law when `β = 0`), and for `0 < α < 1` and the central `χ²₁` critical value `c` with
`F_{χ²₁}(c) = 1 - α` the statistic exceeds `c` with probability `1 - F_{χ²₁(β²/v)}(c)`, which is
`α` when `β = 0`; for `Y_LR ∼ N(βw, I)` the least-squares estimate has variance `vLR`.

Further `vLR = 1/(wᵀw)`; the ESS multiplier `vLR/v` equals the ratio of the two noncentralities
for every `β ≠ 0` and equals `q/(wᵀw)`, the effective sample size is `Nq/(wᵀw)`, and the
benchmark multiplier is `q/N`. If `wᵀw = N`, then `vLR = 1/N`, the multiplier is `q/N` and the
effective sample size is `q`; if `|N vLR - 1| ≤ ε` with `ε ≥ 0`, then the multiplier is within
`ε q/N` of `q/N`. For a random genotype `W` with square-integrable, mean-zero coordinates and
covariance matrix `S`, `E[WᵀAW] = tr(AS)` for every matrix `A`, and the benchmark multiplier of
`W` is integrable with mean `tr(V⁻¹S)/N`. If `V = σg²G + σr²I` with `G` symmetric with
eigenvalues `λᵢ`, then `tr(V⁻¹)/N = N⁻¹ ∑ᵢ (σg²λᵢ + σr²)⁻¹`; if `V = σa²K + σr²I` with `K`
positive semidefinite with eigenvalues `λᵢ`, then `tr(V⁻¹K)/N = N⁻¹ ∑ᵢ λᵢ/(σa²λᵢ + σr²)`, which
is `N⁻¹ ∑ᵢ (σa² + σr²/λᵢ)⁻¹` when every `λᵢ` is nonzero.

Source: A. Ziyatdinov, J. Kim, D. Prokopenko, F. Privé, F. Laporte, P.-R. Loh, P. Kraft and
H. Aschard, "Estimating the effective sample size in association studies of quantitative
traits", G3: Genes, Genomes, Genetics (2021), jkab057, Methods Eqs. (1)–(4), (15)–(17),
(22)–(25) and Results Eqs. (26)–(30), https://doi.org/10.1093/g3journal/jkab057. The source does
not prove the relative-error bound or the form of the family trace with zero eigenvalues. -/
public theorem effective_sample_size {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] (V : Matrix ι ι ℝ) (hV : V.PosDef) (w : ι → ℝ) (hw : w ≠ 0) :
    let N : ℝ := Fintype.card ι
    let q := w ⬝ᵥ (V⁻¹ *ᵥ w)
    let v := samplingVariance V w
    let vLR := samplingVariance 1 w
    (0 < q ∧ 0 < v ∧ v = 1 / q) ∧
    (∀ y : ι → ℝ,
      glsEstimate V w y = (w ⬝ᵥ (V⁻¹ *ᵥ y)) / q ∧
      mmChiSq V w y = (glsEstimate V w y) ^ 2 / v) ∧
    (∀ (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (β : ℝ) (Y : Ω → ι → ℝ),
      HasLaw (fun ω => WithLp.toLp 2 (Y ω))
        (multivariateGaussian (WithLp.toLp 2 (β • w)) V) μ →
      Var[fun ω => glsEstimate V w (Y ω); μ] = v ∧
      HasLaw (fun ω => mmChiSq V w (Y ω))
        (noncentralChiSquareOne (waldNoncentrality β v)) μ ∧
      waldNoncentrality β v = β ^ 2 * q ∧
      (β = 0 → HasLaw (fun ω => mmChiSq V w (Y ω)) (chiSquareMeasure 1) μ) ∧
      (∀ (YLR : Ω → ι → ℝ),
        HasLaw (fun ω => WithLp.toLp 2 (YLR ω))
          (multivariateGaussian (WithLp.toLp 2 (β • w)) 1) μ →
        Var[fun ω => olsEstimator (genotypeDesign w) (YLR ω) 0; μ] = vLR) ∧
      (∀ (α c : ℝ), 0 < α → α < 1 → cdf (chiSquareMeasure 1) c = 1 - α →
        (μ {ω | c < mmChiSq V w (Y ω)}).toReal =
          1 - cdf (noncentralChiSquareOne (waldNoncentrality β v)) c ∧
        (β = 0 → (μ {ω | c < mmChiSq V w (Y ω)}).toReal = α))) ∧
    vLR = 1 / (w ⬝ᵥ w) ∧
    (∀ β : ℝ, β ≠ 0 → essMultiplier V w =
      waldNoncentrality β v / waldNoncentrality β vLR) ∧
    essMultiplier V w = q / (w ⬝ᵥ w) ∧
    effectiveSampleSize V w = N * q / (w ⬝ᵥ w) ∧
    benchmarkMultiplier V w = q / N ∧
    (w ⬝ᵥ w = N →
      vLR = 1 / N ∧ essMultiplier V w = q / N ∧ effectiveSampleSize V w = q) ∧
    (∀ ε : ℝ, 0 ≤ ε → |N * vLR - 1| ≤ ε →
      |essMultiplier V w - q / N| ≤ ε * (q / N)) ∧
    (∀ (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (W : Ω → ι → ℝ) (S : Matrix ι ι ℝ),
      (∀ i, MemLp (fun ω => W ω i) 2 μ) →
      (∀ i, ∫ ω, W ω i ∂μ = 0) →
      (∀ i j, cov[fun ω => W ω i, fun ω => W ω j; μ] = S i j) →
      (∀ A : Matrix ι ι ℝ,
        Integrable (fun ω => W ω ⬝ᵥ (A *ᵥ W ω)) μ ∧
        (∫ ω, W ω ⬝ᵥ (A *ᵥ W ω) ∂μ) = (A * S).trace) ∧
      Integrable (fun ω => benchmarkMultiplier V (W ω)) μ ∧
      (∫ ω, benchmarkMultiplier V (W ω) ∂μ) = (V⁻¹ * S).trace / N) ∧
    (∀ (G : Matrix ι ι ℝ) (hG : G.IsHermitian) (σg σr : ℝ),
      V = σg ^ 2 • G + σr ^ 2 • (1 : Matrix ι ι ℝ) →
      (V⁻¹ * (1 : Matrix ι ι ℝ)).trace / N =
        (∑ i, (σg ^ 2 * hG.eigenvalues i + σr ^ 2)⁻¹) / N) ∧
    (∀ (K : Matrix ι ι ℝ) (hK : K.PosSemidef) (σa σr : ℝ),
      V = σa ^ 2 • K + σr ^ 2 • (1 : Matrix ι ι ℝ) →
      (V⁻¹ * K).trace / N =
        (∑ i, hK.isHermitian.eigenvalues i /
          (σa ^ 2 * hK.isHermitian.eigenvalues i + σr ^ 2)) / N ∧
      ((∀ i, hK.isHermitian.eigenvalues i ≠ 0) →
        (V⁻¹ * K).trace / N =
          (∑ i, (σa ^ 2 + σr ^ 2 / hK.isHermitian.eigenvalues i)⁻¹) / N)) := by
  intro N q v vLR
  have hq : 0 < q := inv_form_pos hV hw
  have hv0 : 0 < v := samplingVariance_pos hV hw
  have hv : v = q⁻¹ := samplingVariance_eq hV w
  have hww : 0 < w ⬝ᵥ w := by
    simpa only [inv_one, one_mulVec] using inv_form_pos Matrix.PosDef.one hw
  have hLR : vLR = (w ⬝ᵥ w)⁻¹ := by
    simpa only [inv_one, one_mulVec] using samplingVariance_eq Matrix.PosDef.one w
  have hN : 0 < N := Nat.cast_pos.2 Fintype.card_pos
  have hess : essMultiplier V w = q / (w ⬝ᵥ w) := by
    change vLR / v = q / (w ⬝ᵥ w)
    rw [hLR, hv, div_inv_eq_mul, inv_mul_eq_div]
  have hbench : ∀ u : ι → ℝ, benchmarkMultiplier V u = u ⬝ᵥ (V⁻¹ *ᵥ u) / N :=
    benchmarkMultiplier_eq_form hV
  refine ⟨⟨hq, hv0, by rw [hv, one_div]⟩,
    fun y => ⟨glsEstimate_eq V w y, mmChiSq_eq hV hw y⟩, ?_, by rw [hLR, one_div], ?_, hess, ?_,
    hbench w, ?_, ?_, ?_, ?_, ?_⟩
  · intro Ω _ μ _ β Y hY
    have hstat : HasLaw (fun ω => mmChiSq V w (Y ω))
        (noncentralChiSquareOne (waldNoncentrality β v)) μ :=
      (hasLaw_sq_div hv0 (hasLaw_glsEstimate hV hw hY)).congr
        (Filter.Eventually.of_forall fun ω => mmChiSq_eq hV hw (Y ω))
    have hcentral : β = 0 →
        noncentralChiSquareOne (waldNoncentrality β v) = chiSquareMeasure 1 := by
      intro hβ
      rw [waldNoncentrality, noncentralChiSquareOne, hβ, zero_pow two_ne_zero, zero_div,
        Real.sqrt_zero, gaussianReal_map_sq]
    refine ⟨variance_glsEstimate hV hw hY, hstat,
      by rw [waldNoncentrality, hv, div_inv_eq_mul], fun hβ => hcentral hβ ▸ hstat,
      fun YLR hYLR => variance_glsEstimate Matrix.PosDef.one hw hYLR, fun α c _ _ hc => ?_⟩
    have htail := measure_lt_eq_one_sub_cdf hstat c
    exact ⟨htail, fun hβ => by rw [htail, hcentral hβ, hc, sub_sub_cancel]⟩
  · intro β hβ
    change vLR / v = β ^ 2 / v / (β ^ 2 / vLR)
    have hLR0 : vLR ≠ 0 := (samplingVariance_pos Matrix.PosDef.one hw).ne'
    have hv0' : v ≠ 0 := hv0.ne'
    field_simp
  · change N * essMultiplier V w = N * q / (w ⬝ᵥ w)
    rw [hess, mul_div_assoc]
  · intro h
    refine ⟨by rw [hLR, h, one_div], by rw [hess, h], ?_⟩
    change N * essMultiplier V w = q
    rw [hess, h, mul_div_cancel₀ _ hN.ne']
  · intro ε _ hε
    have hkey : essMultiplier V w - q / N = (N * vLR - 1) * (q / N) := by
      have hN' : N ≠ 0 := hN.ne'
      have h : N * (w ⬝ᵥ w)⁻¹ * (q / N) = q / (w ⬝ᵥ w) := by field_simp
      rw [hess, hLR, sub_mul, one_mul, h]
    rw [hkey, abs_mul, abs_of_pos (div_pos hq hN)]
    exact mul_le_mul_of_nonneg_right hε (div_pos hq hN).le
  · intro Ω _ μ _ W S hW hmean hcov
    have hquad := quadraticForm_mean hW hmean hcov
    simp only [hbench]
    exact ⟨hquad, (hquad V⁻¹).1.div_const N, by rw [integral_div, (hquad V⁻¹).2]⟩
  · intro G hG σg σr hVG
    rw [(trace_inv_shift hG hV hVG).1]
  · intro K hK σa σr hVK
    have h := (trace_inv_shift hK.isHermitian hV hVK).2
    refine ⟨by rw [h], fun hne => ?_⟩
    rw [h]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← inv_div (σa ^ 2 * hK.isHermitian.eigenvalues i + σr ^ 2), add_div,
      mul_div_cancel_right₀ _ (hne i)]

end WantedExt.Biology.EffectiveSampleSizeWanted
