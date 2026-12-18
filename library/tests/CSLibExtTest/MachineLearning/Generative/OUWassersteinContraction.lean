/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Generative.OUWassersteinContraction

@[expose] public section

set_option autoImplicit false

namespace Cslib.MachineLearning.ScoreDiffusion.Tests

open MeasureTheory ProbabilityTheory
open MathlibExt.MeasureTheory.OptimalTransport.Wasserstein
open scoped ENNReal

/-- Positive check of `ouMarginal_wasserstein_two_contraction` in dimension `d = 2` at `t = 1`
with `p = Dirac 0` and `q = γ` (the standard Gaussian): verifies the contraction inequality,
Gaussian stationarity, and the explicit second-moment upper bound `exp (-1) * √2`. -/
example :
    let E := EuclideanSpace ℝ (Fin 2)
    let γ : ProbabilityMeasure E := ⟨stdGaussian E, inferInstance⟩
    let p : ProbabilityMeasure E := ⟨Measure.dirac 0, inferInstance⟩
    let marginal (μ : ProbabilityMeasure E) (t : ℝ) : ProbabilityMeasure E :=
      ⟨ouMarginal (μ : Measure E) t, inferInstance⟩
    wasserstein 2 (marginal p 1) (marginal γ 1) ≤
        ENNReal.ofReal (Real.exp (-1)) * wasserstein 2 p γ ∧
      (∀ t : ℝ, 0 ≤ t → marginal γ t = γ) ∧
      ENNReal.ofReal (Real.exp (-1)) * wasserstein 2 p γ ≤
        ENNReal.ofReal (Real.exp (-1) * Real.sqrt ((∫ x, ‖x‖ ^ 2 ∂(p : Measure E)) + 2)) := by
  obtain ⟨hcon, huniq, hmix⟩ := ouMarginal_wasserstein_two_contraction 2 (by norm_num)
  refine ⟨hcon _ _ 1 zero_le_one (integrable_dirac (by norm_num)) ?_,
    (huniq _).2 rfl, (hmix _ 1 zero_le_one (integrable_dirac (by norm_num))).2⟩
  have hnorm : (fun x : EuclideanSpace ℝ (Fin 2) => ‖x‖ ^ 2) =
      fun x => ∑ i : Fin 2, (x i) ^ 2 := by
    ext x
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.norm_eq_abs, sq_abs]
  rw [hnorm]
  refine integrable_finsetSum _ fun i _ => ?_
  change Integrable (fun x : EuclideanSpace ℝ (Fin 2) =>
    ((EuclideanSpace.proj i) x) ^ 2) (stdGaussian _)
  exact (IsGaussian.memLp_dual (stdGaussian (EuclideanSpace ℝ (Fin 2)))
    (EuclideanSpace.proj i) 2 (by simp)).integrable_sq

/-- Negative boundary check: dropping the stationarity hypothesis fails for `p = Dirac 0` in
dimension `d = 2`, because `Dirac 0 ≠ stdGaussian` (`ouMarginal (Dirac 0) 1 ≠ Dirac 0` by
characterizing `stdGaussian` via `charFun`). -/
example :
    (⟨Measure.dirac 0, inferInstance⟩ : ProbabilityMeasure (EuclideanSpace ℝ (Fin 2))) ≠
      ⟨stdGaussian (EuclideanSpace ℝ (Fin 2)), inferInstance⟩ := by
  intro hp
  have h0 : (Measure.dirac (0 : EuclideanSpace ℝ (Fin 2))) = stdGaussian _ :=
    congrArg ProbabilityMeasure.toMeasure hp
  have hcf := congrArg (fun μ : Measure (EuclideanSpace ℝ (Fin 2)) =>
    charFun μ (EuclideanSpace.single 0 1)) h0
  rw [charFun_dirac, charFun_stdGaussian] at hcf
  simp only [inner_zero_left, Complex.ofReal_zero, zero_mul, Complex.exp_zero] at hcf
  have he1 : ‖(EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2))‖ = 1 := by simp
  rw [he1] at hcf
  have hexp : (-↑(1 : ℝ) ^ 2 / 2 : ℂ) = ((-1 / 2 : ℝ) : ℂ) := by norm_num
  rw [hexp, ← Complex.ofReal_exp] at hcf
  have hre := congrArg Complex.re hcf
  simp only [Complex.one_re, Complex.ofReal_re] at hre
  have hlt : Real.exp (-(1 : ℝ) / 2) < 1 := Real.exp_lt_one_iff.2 (by norm_num)
  linarith

end Cslib.MachineLearning.ScoreDiffusion.Tests
