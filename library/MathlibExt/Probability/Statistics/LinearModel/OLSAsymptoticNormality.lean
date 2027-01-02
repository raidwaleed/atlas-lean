/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.LinearModel.OLSConsistency
public import MathlibExt.Probability.Statistics.LinearModel.HeteroskedasticityRobust
public import MathlibExt.Probability.Statistics.MultivariateCLT
public import MathlibExt.Probability.Statistics.Slutsky
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import MathlibExt.Analysis.Matrix.Measurable
import MathlibExt.Probability.Distributions.GaussianConditioning
import MathlibExt.Probability.Statistics.MultivariateCLTCovarianceMatrix

/-!
# Asymptotic normality of OLS with i.i.d. rows (Atlas ST05.T02)

Stacked on ST05.T01 (`OLSConsistency`): same random-design model, i.i.d.
rows `(xᵢ, uᵢ)`, observed responses `yᵢ = xᵢ ⬝ᵥ β + uᵢ`, moment exogeneity
`𝔼[x₀ u₀] = 0`, nonsingular population Gram `Q = 𝔼[x₀ x₀ᵀ]`, plus
square-integrability of the score `x₀ u₀`. Then
`√n (β̂ₙ - β) →ᵈ N(0, Q⁻¹ Ω Q⁻¹)` with `Ω = 𝔼[(x₀ u₀)(x₀ u₀)ᵀ]`
the sandwich (meat) matrix `popScoreCov`.

Proof route (the CLT and Slutsky are not reproved): the covariance-matrix CLT
`CDIS.tendstoInDistribution_multivariate_clt` gives
`√n • (n⁻¹ ∑ xᵢ uᵢ) →ᵈ N(0, Ω)`; ST05.T01 (`tendsto_sampleGram_ae`) gives
`Q̂ₙ → Q` a.s., hence `Q̂ₙ⁻¹ → Q⁻¹` in probability, entrywise in `k → k → ℝ`;
Slutsky (`TendstoInDistribution.continuous_comp_prodMk_of_tendstoInMeasure_const`
with `g (v, A) = A *ᵥ v`) sends `Q̂ₙ⁻¹ *ᵥ (√n • n⁻¹ ∑ xᵢ uᵢ)` to the image of `N(0, Ω)`
under `Q⁻¹`, which is `N(0, Q⁻¹ Ω Q⁻¹)` by
`MetaMathlibExt.map_toEuclideanLin_multivariateGaussian` (`Q` is symmetric). By
`olsSeqEstimator_eq` the discrepancy `√n (β̂ₙ - β) - Q̂ₙ⁻¹ *ᵥ (√n • n⁻¹ ∑ xᵢ uᵢ)` is `0`
whenever `Q̂ₙ` is a unit. Almost surely `det Q̂ₙ → det Q ≠ 0`, so `Q̂ₙ` is a unit for all large
`n`; hence the discrepancy tends to `0` almost surely, and therefore in probability;
`tendstoInDistribution_of_tendstoInMeasure_sub` closes the argument.

`popScoreCov` abbreviates the population HC0 meat `hc0PopMeat` of `HeteroskedasticityRobust`
(`popScoreCov_eq_hc0PopMeat` is `rfl`), and `popScoreCov_sandwich_eq_hc0PopSandwich` identifies
the limit covariance with `hc0PopSandwich`, whose robust Wald theorem `tendsto_coverage_hc0Wald`
assumes asymptotic normality of a linear contrast (`hAN`); deriving that contrast form from this
theorem is not done here. On the way, `popGram_transpose` shows that the population Gram matrix is
symmetric.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory Filter Finset

open scoped Function Topology

namespace MathlibExt.Probability.Statistics.LinearModel

/-- For a measure `μ`, the population score second-moment matrix `Ω a b = ∫ u₀² x₀ a x₀ b ∂μ`,
the meat of the sandwich covariance `Q⁻¹ Ω Q⁻¹`. When `μ` is a probability measure, the score
`x₀ u₀` is square-integrable and `𝔼[x₀ u₀] = 0`, it is the covariance matrix of the score.
The frozen ST05.T02 statement keeps this name; it is an
abbreviation for the population HC0 meat `hc0PopMeat`, `𝔼[u₀² x₀ x₀ᵀ]`, the same matrix written
with `u₀²` (`popScoreCov_apply` gives the score form of the entries). -/
noncomputable abbrev popScoreCov {k : Type*} [Fintype k] {Ω : Type*} [MeasurableSpace Ω]
    (X0 : Ω → (k → ℝ)) (U0 : Ω → ℝ) (μ : Measure Ω) : Matrix k k ℝ :=
  hc0PopMeat X0 U0 μ

/-- The entries of `popScoreCov` in score form: `Ω a b = 𝔼[(x₀ u₀) a * (x₀ u₀) b]`. -/
theorem popScoreCov_apply {k : Type*} [Fintype k] {Ω : Type*} [MeasurableSpace Ω]
    (X0 : Ω → (k → ℝ)) (U0 : Ω → ℝ) (μ : Measure Ω) (a b : k) :
    popScoreCov X0 U0 μ a b = ∫ ω, ((U0 ω) • X0 ω) a * ((U0 ω) • X0 ω) b ∂μ := by
  simp only [popScoreCov, hc0PopMeat, Matrix.of_apply]
  congr 1
  funext ω
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

/-! ### Proof steps -/

private lemma popScoreCov_posSemidef_and_clt {k : Type*} [Fintype k] [DecidableEq k]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → (k → ℝ)} {U : ℕ → Ω → ℝ}
    (hindep : iIndepFun (fun (i : ℕ) (ω : Ω) => (X i ω, U i ω)) μ)
    (hident : ∀ i, IdentDistrib (fun ω => (X i ω, U i ω)) (fun ω => (X 0 ω, U 0 ω)) μ μ)
    (hintScore : Integrable (fun ω => U 0 ω • X 0 ω) μ)
    (hmeanScore : ∫ ω, U 0 ω • X 0 ω ∂μ = 0)
    (hscore2 : MemLp (fun ω => U 0 ω • X 0 ω) 2 μ) :
    (popScoreCov (X 0) (U 0) μ).PosSemidef ∧
      TendstoInDistribution
        (fun (n : ℕ) ω => √(n : ℝ) •
          ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, WithLp.toLp 2 (U i ω • X i ω)))
        atTop (id : EuclideanSpace ℝ k → EuclideanSpace ℝ k) (fun _ => μ)
        (multivariateGaussian 0 (popScoreCov (X 0) (U 0) μ)) := by
  let S : ℕ → Ω → EuclideanSpace ℝ k := fun i ω => WithLp.toLp 2 (U i ω • X i ω)
  let L := (EuclideanSpace.equiv k ℝ).symm.toContinuousLinearMap
  have hS : MemLp (S 0) 2 μ := L.comp_memLp' hscore2
  have hmean : ∫ ω, S 0 ω ∂μ = 0 := by
    change (∫ ω, L (U 0 ω • X 0 ω) ∂μ) = 0
    rw [L.integral_comp_comm hintScore, hmeanScore, map_zero]
  -- The score has mean zero, so its second-moment matrix is its covariance matrix.
  have hcov : popScoreCov (X 0) (U 0) μ = CDIS.covMatrix (fun i ω => S 0 ω i) μ := by
    have hzero (i : k) : ∫ ω, S 0 ω i ∂μ = 0 := by
      have h := (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm (hS.integrable one_le_two)
      rw [hmean, map_zero] at h
      exact h
    ext i j
    rw [popScoreCov_apply]
    simp only [CDIS.covMatrix, Matrix.of_apply, covariance, hzero, sub_zero]
    rfl
  rw [hcov]
  refine ⟨CDIS.covMatrix_posSemidef (CDIS.memLp_two_coord_comp hS), ?_⟩
  have hg : Measurable (fun p : (k → ℝ) × ℝ => WithLp.toLp 2 (p.2 • p.1)) := by fun_prop
  have hindep' : iIndepFun S μ :=
    hindep.comp (fun _ p => WithLp.toLp 2 (p.2 • p.1)) (fun _ => hg)
  have hident' : ∀ i, IdentDistrib (S i) (S 0) μ μ := fun i => (hident i).comp hg
  have hclt := CDIS.tendstoInDistribution_multivariate_clt (X := S) hS hindep' hident' HasLaw.id
  simpa only [hmean, smul_zero, sub_zero, smul_smul, ← div_eq_mul_inv, Real.sqrt_div_self]
    using hclt

/-- If every pair `(X i, U i)` is identically distributed to `(X 0, U 0)`, then the whole sequence
of pairs is an a.e.-measurable function of the sample point. -/
private lemma aemeasurable_rows {k Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : ℕ → Ω → (k → ℝ)} {U : ℕ → Ω → ℝ}
    (hident : ∀ i, IdentDistrib (fun ω => (X i ω, U i ω)) (fun ω => (X 0 ω, U 0 ω)) μ μ) :
    AEMeasurable (fun ω i => (X i ω, U i ω)) μ :=
  aemeasurable_pi_iff.mpr fun i => (hident i).aemeasurable_fst

/-- For identically distributed rows, the sample Gram matrix `n⁻¹ ∑ᵢ<n xᵢ xᵢᵀ` is
a.e.-measurable. -/
private lemma aemeasurable_sampleGram {k : Type*} {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → (k → ℝ)} {U : ℕ → Ω → ℝ}
    (hident : ∀ i, IdentDistrib (fun ω => (X i ω, U i ω)) (fun ω => (X 0 ω, U 0 ω)) μ μ)
    (n : ℕ) :
    AEMeasurable (fun ω => (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n,
      Matrix.vecMulVec (X i ω) (X i ω)) μ := by
  have hX (i : ℕ) : Measurable (fun r : ℕ → (k → ℝ) × ℝ => (r i).1) := (measurable_pi_apply i).fst
  simpa only [Function.comp_def, olsSampleGram] using
    (measurable_olsSampleGram hX n).comp_aemeasurable (aemeasurable_rows hident)

private lemma aemeasurable_sampleGram_inv {k : Type*} [Fintype k] [DecidableEq k] {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → (k → ℝ)} {U : ℕ → Ω → ℝ}
    (hident : ∀ i, IdentDistrib (fun ω => (X i ω, U i ω)) (fun ω => (X 0 ω, U 0 ω)) μ μ)
    (n : ℕ) :
    AEMeasurable (fun ω => fun a b =>
      ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Matrix.vecMulVec (X i ω) (X i ω))⁻¹ a b) μ :=
  MathlibExt.Analysis.Matrix.Measurable.measurable_matrix_inv.comp_aemeasurable
    (aemeasurable_sampleGram hident n)

/-- If the rows `(X i, U i)` are mutually independent and identically distributed, then the
regressors `X i` are pairwise independent and each `X i` has the same distribution as `X 0`. -/
private lemma pairwise_indep_identDistrib_regressors {k : Type*} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : ℕ → Ω → (k → ℝ)} {U : ℕ → Ω → ℝ}
    (hindep : iIndepFun (fun (i : ℕ) (ω : Ω) => (X i ω, U i ω)) μ)
    (hident : ∀ i, IdentDistrib (fun ω => (X i ω, U i ω)) (fun ω => (X 0 ω, U 0 ω)) μ μ) :
    Pairwise ((· ⟂ᵢ[μ] ·) on X) ∧ ∀ i, IdentDistrib (X i) (X 0) μ μ :=
  ⟨fun _ _ hij => (hindep.comp (fun _ => Prod.fst) (fun _ => measurable_fst)).indepFun hij,
    fun i => (hident i).comp measurable_fst⟩

private lemma tendstoInMeasure_sampleGram_inv {k : Type*} [Fintype k] [DecidableEq k]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → (k → ℝ)} {U : ℕ → Ω → ℝ}
    (hindep : iIndepFun (fun (i : ℕ) (ω : Ω) => (X i ω, U i ω)) μ)
    (hident : ∀ i, IdentDistrib (fun ω => (X i ω, U i ω)) (fun ω => (X 0 ω, U 0 ω)) μ μ)
    (hintGram : ∀ a b, Integrable (fun ω => X 0 ω a * X 0 ω b) μ)
    (hQ : IsUnit (popGram (X 0) μ)) :
    TendstoInMeasure μ (fun (n : ℕ) ω => fun a b =>
        ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Matrix.vecMulVec (X i ω) (X i ω))⁻¹ a b)
      atTop (fun _ => fun a b => (popGram (X 0) μ)⁻¹ a b) := by
  obtain ⟨hPair, hidentX⟩ := pairwise_indep_identDistrib_regressors hindep hident
  refine tendstoInMeasure_of_tendsto_ae
    (fun n => (aemeasurable_sampleGram_inv hident n).aestronglyMeasurable) ?_
  filter_upwards [tendsto_olsSampleGram_inv_ae hPair hidentX hintGram hQ] with ω hω
  exact tendsto_pi_nhds.mpr fun a => tendsto_pi_nhds.mpr fun b =>
    tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hω a) b

private lemma s5b_eq_on_unit {k : Type*} [Fintype k] [DecidableEq k]
    {Ω : Type*} {X : ℕ → Ω → (k → ℝ)} {U : ℕ → Ω → ℝ}
    (β : k → ℝ) (n : ℕ) (ω : Ω)
    (hU : IsUnit ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n,
      Matrix.vecMulVec (X i ω) (X i ω))) :
    WithLp.toLp 2 (√(n : ℝ) • (olsSeqEstimator X
        (fun i ω => X i ω ⬝ᵥ β + U i ω) n ω - β)) =
      WithLp.toLp 2 (Matrix.of (fun a b => ((n : ℝ)⁻¹ •
        ∑ i ∈ Finset.range n, Matrix.vecMulVec (X i ω) (X i ω))⁻¹ a b) *ᵥ
        WithLp.ofLp (√(n : ℝ) • ((n : ℝ)⁻¹ •
          ∑ i ∈ Finset.range n, WithLp.toLp 2 (U i ω • X i ω)))) := by
  have h : (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, (X i ω ⬝ᵥ β + U i ω) • X i ω =
      ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Matrix.vecMulVec (X i ω) (X i ω)) *ᵥ β +
        (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, U i ω • X i ω := by
    simp only [Matrix.smul_mulVec, Matrix.sum_mulVec, Matrix.vecMulVec_mulVec, op_smul_eq_smul,
      add_smul, Finset.sum_add_distrib, smul_add]
  rw [olsSeqEstimator_eq, h, Matrix.mulVec_add, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hU), Matrix.one_mulVec,
    add_sub_cancel_left, ← Matrix.mulVec_smul]
  simp only [WithLp.ofLp_smul, WithLp.ofLp_sum]
  rfl

private lemma aemeasurable_sqrt_smul_olsSeqEstimator_sub {k : Type*} [Fintype k] [DecidableEq k]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → (k → ℝ)} {U : ℕ → Ω → ℝ}
    (β : k → ℝ)
    (hident : ∀ i, IdentDistrib (fun ω => (X i ω, U i ω)) (fun ω => (X 0 ω, U 0 ω)) μ μ)
    (n : ℕ) :
    AEMeasurable (fun ω => WithLp.toLp 2 ((√(n : ℝ)) •
      (olsSeqEstimator X (fun i ω => X i ω ⬝ᵥ β + U i ω) n ω - β))) μ := by
  have hX (i : ℕ) : Measurable (fun r : ℕ → (k → ℝ) × ℝ => (r i).1) := (measurable_pi_apply i).fst
  have hY (i : ℕ) : Measurable (fun r : ℕ → (k → ℝ) × ℝ => (r i).1 ⬝ᵥ β + (r i).2) :=
    ((continuous_id.dotProduct continuous_const).measurable.comp (hX i)).add
      (measurable_pi_apply i).snd
  have hOLS : AEMeasurable
      (fun ω => olsSeqEstimator X (fun i ω => X i ω ⬝ᵥ β + U i ω) n ω) μ := by
    simpa only [Function.comp_def, olsSeqEstimator] using
      (measurable_olsSeqEstimator hX hY n).comp_aemeasurable (aemeasurable_rows hident)
  have hCont : Continuous (WithLp.toLp 2 : (k → ℝ) → WithLp 2 (k → ℝ)) := by fun_prop
  exact hCont.measurable.comp_aemeasurable
    ((hOLS.sub aemeasurable_const).const_smul (√(n : ℝ)))

private lemma map_mulVec_inv_multivariateGaussian {k : Type*} [Fintype k] [DecidableEq k]
    {Q M : Matrix k k ℝ} (hQ : Qᵀ = Q) (hM : M.PosSemidef) :
    (multivariateGaussian (0 : EuclideanSpace ℝ k) M).map
        (fun v => WithLp.toLp 2 (Q⁻¹ *ᵥ WithLp.ofLp v)) =
      multivariateGaussian 0 (Q⁻¹ * M * Q⁻¹) := by
  have hMap := MetaMathlibExt.map_toEuclideanLin_multivariateGaussian
    (Q⁻¹) (0 : EuclideanSpace ℝ k) hM
  rwa [map_zero, Matrix.transpose_nonsing_inv, hQ] at hMap

/-- **For a finite type $k$, a measurable space $\Omega$, a map $X_0 : \Omega \to \mathbb R^k$ and a
measure $\mu$ on $\Omega$, the population Gram matrix with entries
$Q_{ab} = \int X_0(\omega)_a X_0(\omega)_b \, d\mu(\omega)$ is symmetric.**

Source: derived here. -/
lemma popGram_transpose {k : Type*} [Fintype k] {Ω : Type*} [MeasurableSpace Ω]
    (X0 : Ω → (k → ℝ)) (μ : Measure Ω) : (popGram X0 μ)ᵀ = popGram X0 μ := by
  ext a b
  simp only [popGram, Matrix.transpose_apply, Matrix.of_apply]
  congr 1
  funext ω
  ring

/-- **Asymptotic normality of OLS**: under the ST05.T01 hypotheses plus
square-integrability of the score, the OLS sequence computed from the
observed responses `yᵢ = xᵢ ⬝ᵥ β + uᵢ` satisfies: `√n (β̂ₙ - β)` converges in
distribution to `N(0, Q⁻¹ Ω Q⁻¹)`. -/
theorem tendstoInDistribution_sqrt_mul_olsSeqEstimator_sub
    {k : Type*} [Fintype k] [DecidableEq k]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → (k → ℝ)} {U : ℕ → Ω → ℝ} (β : k → ℝ)
    (hindep : iIndepFun (fun (i : ℕ) (ω : Ω) => (X i ω, U i ω)) μ)
    (hident : ∀ i, IdentDistrib (fun ω => (X i ω, U i ω))
      (fun ω => (X 0 ω, U 0 ω)) μ μ)
    (hintGram : ∀ a b, Integrable (fun ω => X 0 ω a * X 0 ω b) μ)
    (hintScore : Integrable (fun ω => (U 0 ω) • X 0 ω) μ)
    (hmeanScore : ∫ ω, (U 0 ω) • X 0 ω ∂μ = 0)
    (hscore2 : MemLp (fun ω => (U 0 ω) • X 0 ω) 2 μ)
    (hQ : IsUnit (popGram (X 0) μ)) :
    TendstoInDistribution
      (fun (n : ℕ) ω => WithLp.toLp 2 ((√(n : ℝ)) •
        (olsSeqEstimator X (fun i ω => X i ω ⬝ᵥ β + U i ω) n ω - β)))
      atTop (id : EuclideanSpace ℝ k → EuclideanSpace ℝ k) (fun _ => μ)
      (multivariateGaussian (0 : EuclideanSpace ℝ k)
        ((popGram (X 0) μ)⁻¹ * (popScoreCov (X 0) (U 0) μ) * (popGram (X 0) μ)⁻¹)) := by
  have hg : Continuous (fun p : EuclideanSpace ℝ k × (k → k → ℝ) =>
      WithLp.toLp 2 (Matrix.of p.2 *ᵥ WithLp.ofLp p.1)) := by
    fun_prop
  obtain ⟨hM, hXZ⟩ := popScoreCov_posSemidef_and_clt hindep hident hintScore hmeanScore hscore2
  have hS := (hXZ.continuous_comp_prodMk_of_tendstoInMeasure_const hg
    (tendstoInMeasure_sampleGram_inv hindep hident hintGram hQ)
    (aemeasurable_sampleGram_inv hident)).congr_hasLaw
      ⟨by fun_prop, map_mulVec_inv_multivariateGaussian (popGram_transpose (X 0) μ) hM⟩ HasLaw.id
  have hMeas := aemeasurable_sqrt_smul_olsSeqEstimator_sub β hident
  refine tendstoInDistribution_of_tendstoInMeasure_sub _ _ hS (tendstoInMeasure_of_tendsto_ae
    (fun n => ((hMeas n).sub (hS.forall_aemeasurable n)).aestronglyMeasurable) ?_) hMeas
  -- Almost surely the sample Gram matrix is eventually invertible, and then both sides agree.
  obtain ⟨hPair, hidentX⟩ := pairwise_indep_identDistrib_regressors hindep hident
  filter_upwards [tendsto_sampleGram_ae hPair hidentX hintGram] with ω hω
  have hdet := ((continuous_id.matrix_det.tendsto _).comp hω).eventually_ne
    ((Matrix.isUnit_iff_isUnit_det _).mp hQ).ne_zero
  exact tendsto_const_nhds.congr' (hdet.mono fun n h => (sub_eq_zero.mpr (s5b_eq_on_unit β n ω
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr h)))).symm)

/-! ### Relation to the HC0 sandwich of `HeteroskedasticityRobust` -/

/-- `popScoreCov` is the population HC0 meat `hc0PopMeat`, by definition. -/
theorem popScoreCov_eq_hc0PopMeat {k : Type*} [Fintype k] {Ω : Type*} [MeasurableSpace Ω]
    (X0 : Ω → (k → ℝ)) (U0 : Ω → ℝ) (μ : Measure Ω) :
    popScoreCov X0 U0 μ = hc0PopMeat X0 U0 μ :=
  rfl

/-- For any `X0`, `U0` and `μ`, the matrix `Q⁻¹ Ω Q⁻¹`, with `Q = popGram X0 μ` and
`Ω = popScoreCov X0 U0 μ`, is the population HC0 sandwich `hc0PopSandwich`. -/
theorem popScoreCov_sandwich_eq_hc0PopSandwich {k : Type*} [Fintype k] [DecidableEq k]
    {Ω : Type*} [MeasurableSpace Ω] (X0 : Ω → (k → ℝ)) (U0 : Ω → ℝ) (μ : Measure Ω) :
    (popGram X0 μ)⁻¹ * popScoreCov X0 U0 μ * (popGram X0 μ)⁻¹ = hc0PopSandwich X0 U0 μ := by
  rw [hc0PopSandwich, popScoreCov_eq_hc0PopMeat, Matrix.transpose_nonsing_inv, popGram_transpose]

end MathlibExt.Probability.Statistics.LinearModel
