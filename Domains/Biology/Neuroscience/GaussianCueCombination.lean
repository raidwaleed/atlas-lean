/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Statistics.MetaAnalysis
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence

/-!
# Maximum-likelihood combination of independent Gaussian cues

Formalization of the Ernst–Banks (2002) maximum-likelihood integration of $n \ge 1$ independent
Gaussian sensory cues $X_i = S + \varepsilon_i$ with $\varepsilon_i \sim \mathcal{N}(0, \sigma_i^2)$
and $\sigma_i > 0$.
-/

@[expose] public section

namespace WantedExt.Biology.GaussianCueCombinationWanted

open MeasureTheory ProbabilityTheory
open MathlibExt.Probability.Statistics.MetaAnalysis

private theorem sum_inv_pos {n : ℕ} (hn : 0 < n) (σ : Fin n → ℝ) (hσ : ∀ i, 0 < σ i) :
    0 < ∑ i, (σ i ^ 2)⁻¹ :=
  Finset.sum_pos (fun i _ => inv_pos.2 (sq_pos_of_pos (hσ i)))
    ⟨⟨0, hn⟩, Finset.mem_univ _⟩

private theorem likelihood_eq_const_mul_exp {n : ℕ} (σ : Fin n → ℝ) (_ : ∀ i, 0 < σ i)
    (x : Fin n → ℝ) (s : ℝ) :
    (∏ i, gaussianPDFReal s (Real.toNNReal (σ i ^ 2)) (x i)) =
      (∏ i, (√(2 * Real.pi * σ i ^ 2))⁻¹) *
        Real.exp (-((∑ i, (x i - s) ^ 2 * (σ i ^ 2)⁻¹) / 2)) := by
  have hpdf : ∀ i, gaussianPDFReal s (Real.toNNReal (σ i ^ 2)) (x i) =
      (√(2 * Real.pi * σ i ^ 2))⁻¹ * Real.exp (-((x i - s) ^ 2 / (2 * σ i ^ 2))) := by
    intro i
    have hnn : (Real.toNNReal (σ i ^ 2) : ℝ) = σ i ^ 2 :=
      Real.coe_toNNReal _ (sq_nonneg _)
    rw [gaussianPDFReal_def, hnn]
    dsimp only
    rw [neg_div]
  rw [Finset.prod_congr rfl fun i _ => hpdf i, Finset.prod_mul_distrib, ← Real.exp_sum]
  congr 2
  rw [Finset.sum_neg_distrib, Finset.sum_div, neg_inj]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

private theorem sum_sq_mul_inv_complete_square {n : ℕ} (hn : 0 < n) (σ : Fin n → ℝ)
    (hσ : ∀ i, 0 < σ i) (x : Fin n → ℝ) (s : ℝ) :
    let w := inverseVarianceWeights (fun i => σ i ^ 2)
    let s₀ := ∑ i, w i * x i
    ∑ i, (x i - s) ^ 2 * (σ i ^ 2)⁻¹ =
      (∑ i, (x i - s₀) ^ 2 * (σ i ^ 2)⁻¹) + (∑ i, (σ i ^ 2)⁻¹) * (s - s₀) ^ 2 := by
  intro w s₀
  have hS : (∑ i, (σ i ^ 2)⁻¹) ≠ 0 := (sum_inv_pos hn σ hσ).ne'
  have hw_sum : ∑ i, w i = 1 :=
    sum_inverseVarianceWeights (fun i => sq_pos_of_pos (hσ i)) hn
  have hcross : ∑ i, (x i - s₀) * (σ i ^ 2)⁻¹ = 0 := by
    have h1 : ∀ i, (x i - s₀) * (σ i ^ 2)⁻¹ =
        (∑ j, (σ j ^ 2)⁻¹) * (w i * x i - w i * s₀) := by
      intro i
      simp only [w, inverseVarianceWeights]
      field_simp [hS]
    simp_rw [h1]
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_mul, hw_sum, one_mul,
      sub_self, mul_zero]
  have hid : ∀ i, (x i - s) ^ 2 * (σ i ^ 2)⁻¹ =
      (x i - s₀) ^ 2 * (σ i ^ 2)⁻¹ + 2 * (s₀ - s) * ((x i - s₀) * (σ i ^ 2)⁻¹) +
        (σ i ^ 2)⁻¹ * (s - s₀) ^ 2 := by
    intro i; ring
  simp_rw [hid, Finset.sum_add_distrib, ← Finset.mul_sum, hcross, mul_zero, add_zero]
  congr 1
  rw [← Finset.sum_mul]

/-- Maximum-likelihood combination of independent Gaussian cues. On a probability space,
let `n ≥ 1`, let `S` be the true environmental parameter, and let the independent errors
`ε i` have laws `N(0, σ i ^ 2)` with `σ i > 0`. Set `X i = S + ε i`, use the normalized
inverse-variance weights, and form their weighted estimate. For each observation outcome,
this estimate uniquely maximizes the product of the Gaussian densities over all real
candidate parameters. It is unbiased and Gaussian with variance `(∑ i, (σ i ^ 2)⁻¹)⁻¹`.
For `n ≥ 2`, this variance is strictly smaller than every cue variance; for two distinct
cues `V` and `H` when `n = 2`, it equals
`σ V ^ 2 * σ H ^ 2 / (σ V ^ 2 + σ H ^ 2)`. Every real coefficient vector summing to one
gives an unbiased linear estimate with variance at least that of this estimate.
`HasLaw` includes almost-everywhere measurability; the second parameter of `gaussianReal`
and `gaussianPDFReal` is the nonnegative variance.

Source: M. O. Ernst and M. S. Banks, "Humans integrate visual and haptic information in a
statistically optimal fashion", Nature 415 (2002), 429–433,
https://doi.org/10.1038/415429a, Equations 1–3, pp. 429–430, and the lowest-variance
property on p. 430. -/
public theorem maximum_likelihood_gaussian_cue_combination
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (n : ℕ) (hn : 0 < n) (S : ℝ) (σ : Fin n → ℝ) (hσ : ∀ i, 0 < σ i)
    (ε : Fin n → Ω → ℝ)
    (hlaw : ∀ i, HasLaw (ε i) (gaussianReal 0 (Real.toNNReal (σ i ^ 2))) P)
    (hind : iIndepFun ε P) :
    let X : Fin n → Ω → ℝ := fun i ω => S + ε i ω
    let w := inverseVarianceWeights (fun i => σ i ^ 2)
    let estimate : Ω → ℝ := fun ω => ∑ i, w i * X i ω
    let combinedVariance : ℝ := (∑ i, (σ i ^ 2)⁻¹)⁻¹
    let likelihood : (Fin n → ℝ) → ℝ → ℝ :=
      fun x s => ∏ i, gaussianPDFReal s (Real.toNNReal (σ i ^ 2)) (x i)
    (∀ ω s,
      likelihood (fun i => X i ω) s ≤ likelihood (fun i => X i ω) (estimate ω) ∧
      (likelihood (fun i => X i ω) s = likelihood (fun i => X i ω) (estimate ω) ↔
        s = estimate ω)) ∧
    (∫ ω, estimate ω ∂P) = S ∧
    HasLaw estimate (gaussianReal S (Real.toNNReal combinedVariance)) P ∧
    Var[estimate; P] = combinedVariance ∧
    (2 ≤ n → ∀ i, combinedVariance < σ i ^ 2) ∧
    (n = 2 → ∀ V H : Fin n, V ≠ H →
      combinedVariance = (σ V ^ 2 * σ H ^ 2) / (σ V ^ 2 + σ H ^ 2)) ∧
    (∀ a : Fin n → ℝ, (∑ i, a i) = 1 →
      let linearEstimate : Ω → ℝ := fun ω => ∑ i, a i * X i ω
      (∫ ω, linearEstimate ω ∂P) = S ∧ Var[estimate; P] ≤ Var[linearEstimate; P]) := by
  intro X w estimate combinedVariance likelihood
  have hvpos : ∀ i, 0 < σ i ^ 2 := fun i => sq_pos_of_pos (hσ i)
  have hS_pos : 0 < ∑ i, (σ i ^ 2)⁻¹ := sum_inv_pos hn σ hσ
  have hw_sum : ∑ i, w i = 1 := sum_inverseVarianceWeights hvpos hn
  have hε_L2 : ∀ i, MemLp (ε i) 2 P := fun i => (hlaw i).memLp (memLp_id_gaussianReal 2)
  have hε_int : ∀ i, Integrable (ε i) P := fun i => (hε_L2 i).integrable one_le_two
  have hε_mean : ∀ i, (∫ ω, ε i ω ∂P) = 0 := fun i => by
    rw [(hlaw i).integral_eq, integral_id_gaussianReal]
  have hε_var : ∀ i, Var[ε i; P] = σ i ^ 2 := fun i => by
    rw [(hlaw i).variance_eq, variance_id_gaussianReal, Real.coe_toNNReal _ (sq_nonneg _)]
  have hX_L2 : ∀ i, MemLp (X i) 2 P := fun i => (memLp_const S).add (hε_L2 i)
  have hX_int : ∀ i, Integrable (X i) P := fun i => (hX_L2 i).integrable one_le_two
  have hX_ind : Pairwise fun i j => X i ⟂ᵢ[P] X j := fun i j hij =>
    (hind.indepFun hij).comp (measurable_const_add S) (measurable_const_add S)
  have hX_var : ∀ i, Var[X i; P] = σ i ^ 2 := fun i => by
    have h := variance_const_add (hε_L2 i).aestronglyMeasurable S
    change Var[X i; P] = Var[ε i; P] at h
    rw [h, hε_var i]
  have hlin_int : ∀ a : Fin n → ℝ,
      (∫ ω, (∑ i, a i * X i ω) ∂P) = (∑ i, a i) * S := by
    intro a
    rw [integral_finsetSum _ fun i _ => (hX_int i).const_mul (a i)]
    have hterm : ∀ i, (∫ ω, a i * X i ω ∂P) = a i * S := by
      intro i
      rw [integral_const_mul]
      have : (∫ ω, X i ω ∂P) = S := by
        simp only [X]
        rw [integral_add (integrable_const S) (hε_int i), integral_const, smul_eq_mul,
          probReal_univ, one_mul, hε_mean i, add_zero]
      rw [this]
    simp_rw [hterm, ← Finset.sum_mul]
  have hest_int : (∫ ω, estimate ω ∂P) = S := by
    simpa [estimate, hw_sum] using hlin_int w
  have hest_var_eq : Var[estimate; P] = combinedVariance := by
    have hopt := variance_inverseVariance_le hX_L2 hX_ind (fun i => by rw [hX_var]; exact hvpos i)
      hw_sum
    have hw_eq : inverseVarianceWeights (fun j => Var[X j; P]) = w := by
      ext i; simp only [w, hX_var]
    rw [hw_eq] at hopt
    simpa [estimate, combinedVariance, hX_var] using hopt.1
  have hest_law : HasLaw estimate (gaussianReal S (Real.toNNReal combinedVariance)) P := by
    have hY_gauss : ∀ i, HasGaussianLaw (fun ω => w i * ε i ω) P := fun i =>
      (gaussianReal_const_mul (hlaw i) (w i)).hasGaussianLaw
    have hY_ind : iIndepFun (fun i ω => w i * ε i ω) P :=
      hind.comp (fun i x => w i * x) fun i => measurable_const_mul _
    have hG := hY_ind.hasGaussianLaw_fun_sum hY_gauss
    have hsum_eq : estimate = fun ω => S + ∑ i, w i * ε i ω := by
      ext ω
      simp only [estimate, X, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hw_sum, one_mul]
    have hsum_meas : AEMeasurable (fun ω => ∑ i, w i * ε i ω) P :=
      Finset.aemeasurable_fun_sum _ fun i _ => (hlaw i).aemeasurable.const_mul (w i)
    have hsum_mean : (∫ ω, (∑ i, w i * ε i ω) ∂P) = 0 := by
      rw [integral_finsetSum _ fun i _ => (hε_int i).const_mul (w i)]
      simp [integral_const_mul, hε_mean]
    have hsum_var : Var[fun ω => ∑ i, w i * ε i ω; P] = combinedVariance := by
      have hvc := variance_const_add hsum_meas.aestronglyMeasurable S (μ := P)
      rw [← hsum_eq] at hvc
      exact hvc.symm.trans hest_var_eq
    have hsum_law : HasLaw (fun ω => ∑ i, w i * ε i ω)
        (gaussianReal 0 (Real.toNNReal combinedVariance)) P := by
      refine ⟨hsum_meas, ?_⟩
      rw [hG.map_eq_gaussianReal, hsum_mean, hsum_var]
    simpa [hsum_eq, add_zero] using gaussianReal_const_add hsum_law S
  refine ⟨?_, hest_int, hest_law, hest_var_eq, ?_, ?_, ?_⟩
  · intro ω s
    set x : Fin n → ℝ := fun i => X i ω
    have hC_pos : 0 < ∏ i, (√(2 * Real.pi * σ i ^ 2))⁻¹ :=
      Finset.prod_pos fun i _ =>
        inv_pos.2 (Real.sqrt_pos.2 (mul_pos (mul_pos two_pos Real.pi_pos) (hvpos i)))
    have hlik : ∀ t, likelihood x t = (∏ i, (√(2 * Real.pi * σ i ^ 2))⁻¹) *
        Real.exp (-((∑ i, (x i - estimate ω) ^ 2 * (σ i ^ 2)⁻¹ +
          (∑ i, (σ i ^ 2)⁻¹) * (t - estimate ω) ^ 2) / 2)) := by
      intro t
      have h1 := likelihood_eq_const_mul_exp σ hσ x t
      have h2 := sum_sq_mul_inv_complete_square hn σ hσ x t
      change likelihood x t = _ at h1
      change ∑ i, (x i - t) ^ 2 * (σ i ^ 2)⁻¹ =
        (∑ i, (x i - estimate ω) ^ 2 * (σ i ^ 2)⁻¹) +
          (∑ i, (σ i ^ 2)⁻¹) * (t - estimate ω) ^ 2 at h2
      rw [h1, h2]
    have hle : likelihood x s ≤ likelihood x (estimate ω) := by
      rw [hlik s, hlik (estimate ω)]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC_pos.le
      have hsq : 0 ≤ (∑ i, (σ i ^ 2)⁻¹) * (s - estimate ω) ^ 2 :=
        mul_nonneg hS_pos.le (sq_nonneg _)
      linarith
    refine ⟨hle, ?_⟩
    constructor
    · intro heq
      rw [hlik s, hlik (estimate ω), mul_right_inj' hC_pos.ne', Real.exp_eq_exp] at heq
      have h0 : (∑ i, (σ i ^ 2)⁻¹) * (s - estimate ω) ^ 2 = 0 := by linarith
      rcases mul_eq_zero.mp h0 with hS0 | hsq0
      · exact absurd hS0 hS_pos.ne'
      · exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
    · intro hs
      rw [hs]
  · intro hn2 i
    let j : Fin n := if i.val = 0 then ⟨1, hn2⟩ else ⟨0, hn⟩
    have hj : j ≠ i := by
      intro hji
      have hval := congrArg Fin.val hji
      by_cases hi0 : i.val = 0
      · simp only [j, hi0, ↓reduceIte] at hval; omega
      · simp only [j, hi0, ↓reduceIte] at hval; omega
    have hlt : (σ i ^ 2)⁻¹ < ∑ k, (σ k ^ 2)⁻¹ := by
      have hsub : ({i, j} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
      have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ =>
        (inv_pos.2 (hvpos k)).le
      rw [Finset.sum_pair hj.symm] at hle
      linarith [inv_pos.2 (hvpos j)]
    exact ((inv_lt_inv₀ (sum_inv_pos hn σ hσ) (inv_pos.2 (hvpos i))).2 hlt).trans_eq
      (inv_inv _)
  · intro hn2 V H hVH
    subst hn2
    have hsum2 : ∑ i : Fin 2, (σ i ^ 2)⁻¹ = (σ V ^ 2)⁻¹ + (σ H ^ 2)⁻¹ := by
      have huniv : (Finset.univ : Finset (Fin 2)) = {V, H} := by
        ext i
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
        fin_cases i <;> fin_cases V <;> fin_cases H <;> simp_all
      rw [huniv, Finset.sum_pair hVH]
    simp only [combinedVariance, hsum2]
    have hV0 : σ V ≠ 0 := (hσ V).ne'
    have hH0 : σ H ≠ 0 := (hσ H).ne'
    have hVH_sum : σ V ^ 2 + σ H ^ 2 ≠ 0 := (add_pos (hvpos V) (hvpos H)).ne'
    field_simp [hV0, hH0, hVH_sum]
    ring
  · intro a ha linearEstimate
    refine ⟨by simpa [linearEstimate, ha] using hlin_int a, ?_⟩
    have hopt := variance_inverseVariance_le hX_L2 hX_ind
      (fun i => by rw [hX_var]; exact hvpos i) ha
    simpa [hest_var_eq, combinedVariance, linearEstimate, hX_var] using hopt.2

end WantedExt.Biology.GaussianCueCombinationWanted
