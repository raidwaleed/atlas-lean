/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Neuroscience.GaussianCueCombination

/-!
# Tests for `maximum_likelihood_gaussian_cue_combination`

Positive nonzero test on $n = 2$ independent Gaussian cues (e.g. visual $\sigma_0 = 1$ and haptic
$\sigma_1 = 2$) and a genuine negative boundary test showing that dropping independence
(`iIndepFun`) invalidates the variance optimality inequality.
-/

namespace WantedExt.Biology.GaussianCueCombinationWanted.Test

open MeasureTheory ProbabilityTheory

/-- Positive nonzero test: for $n = 2$, $\sigma_0 = 1$, $\sigma_1 = 2$, the combined variance is
$1^2 \cdot 2^2 / (1^2 + 2^2) = 4/5 > 0$, strictly less than both $\sigma_0^2 = 1$ and
$\sigma_1^2 = 4$, and any unbiased linear combination has variance at least $4/5$. -/
public theorem gaussianCueCombination_two_cues_nonzero
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ε : Fin 2 → Ω → ℝ)
    (hlaw : ∀ i : Fin 2, HasLaw (ε i) (gaussianReal 0 (Real.toNNReal ((![1, 2] i : ℝ) ^ 2))) P)
    (hind : iIndepFun ε P) :
    let σ : Fin 2 → ℝ := ![1, 2]
    let X : Fin 2 → Ω → ℝ := fun i ω => 3 + ε i ω
    let w := MathlibExt.Probability.Statistics.MetaAnalysis.inverseVarianceWeights
      (fun i => σ i ^ 2)
    let estimate : Ω → ℝ := fun ω => ∑ i, w i * X i ω
    Var[estimate; P] = 4 / 5 ∧
      (4 / 5 : ℝ) < σ 0 ^ 2 ∧ (4 / 5 : ℝ) < σ 1 ^ 2 ∧
      (∫ ω, estimate ω ∂P) = 3 := by
  have h := maximum_likelihood_gaussian_cue_combination P 2 (by decide) 3 ![1, 2]
    (fun i => by fin_cases i <;> norm_num) ε hlaw hind
  rcases h with ⟨_, hmean, _, hvar, hlt, htwo, _⟩
  have hcomb : (∑ i : Fin 2, ((![1, 2] i : ℝ) ^ 2)⁻¹)⁻¹ = 4 / 5 := by
    rw [htwo rfl 0 1 (by decide)]
    norm_num
  refine ⟨hvar.trans hcomb, ?_, ?_, hmean⟩
  · have hlt0 := hlt (by decide) 0
    rw [hcomb] at hlt0
    simpa using hlt0
  · have hlt1 := hlt (by decide) 1
    rw [hcomb] at hlt1
    simpa using hlt1

/-- Genuine negative boundary test: dropping only the independence hypothesis (`iIndepFun`)
invalidates the theorem. On the probability space `(ℝ, gaussianReal 0 1)`, two identically
distributed cues `ε 0 = id` and `ε 1 = -id` both have law `N(0, 1)`, yet `a = (1/2, 1/2)` gives
a zero-variance linear estimate `linearEstimate = S` (`Var = 0 < 1/2 = combinedVariance`). -/
public theorem gaussianCueCombination_requires_independence :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (ε : Fin 2 → Ω → ℝ),
      (∀ i : Fin 2, HasLaw (ε i) (gaussianReal 0 (Real.toNNReal ((1 : ℝ) ^ 2))) P) ∧
      let X : Fin 2 → Ω → ℝ := fun i ω => 3 + ε i ω
      let linearEstimate : Ω → ℝ := fun ω => (1 / 2 : ℝ) * X 0 ω + (1 / 2 : ℝ) * X 1 ω
      Var[linearEstimate; P] < (∑ _i : Fin 2, ((1 : ℝ) ^ 2)⁻¹)⁻¹ := by
  refine ⟨ℝ, inferInstance, gaussianReal 0 1, inferInstance,
    fun i ω => if i = 0 then ω else -ω, ?_, ?_⟩
  · intro i
    fin_cases i
    · refine ⟨aemeasurable_id, ?_⟩
      simp [one_pow, Real.toNNReal_one]
    · have hneg0 := gaussianReal_neg (μ := 0) (v := 1)
        (⟨aemeasurable_id, by simp⟩ :
          HasLaw (id : ℝ → ℝ) (gaussianReal 0 1) (gaussianReal 0 1))
      simp only [neg_zero] at hneg0
      have hneg : HasLaw (fun ω : ℝ => -ω) (gaussianReal 0 1) (gaussianReal 0 1) :=
        ⟨hneg0.aemeasurable, by simpa [Pi.neg_def] using hneg0.map_eq⟩
      simpa [one_pow, Real.toNNReal_one] using hneg
  · have hconst : (fun ω : ℝ => (1 / 2 : ℝ) * (3 + ω) + (1 / 2 : ℝ) * (3 + -ω)) =
        fun _ => (3 : ℝ) := by
      ext ω; ring
    have hvar0 : Var[fun ω : ℝ => (1 / 2 : ℝ) * (3 + ω) + (1 / 2 : ℝ) * (3 + -ω);
        gaussianReal 0 1] = 0 := by
      rw [hconst]
      simp [variance, evariance]
    change Var[fun ω : ℝ => (1 / 2 : ℝ) * (3 + ω) + (1 / 2 : ℝ) * (3 + -ω);
      gaussianReal 0 1] < _
    rw [hvar0]
    norm_num

end WantedExt.Biology.GaussianCueCombinationWanted.Test
