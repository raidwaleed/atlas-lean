/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationGenetics.HudsonExample
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Tactic.NormNum
import MathlibExt.Probability.MarkovChain.RandomTargetLemma

/-! # Tests for the two-copy Hudson counterexample -/

open MeasureTheory ProbabilityTheory
open MathlibExt.Biology.PopulationGenetics.ADMIXTOOLS
open MathlibExt.Biology.PopulationGenetics.FStatistics
open MathlibExt.Biology.PopulationGenetics.WrightFisherChain
open MathlibExt.Probability.FiniteMarkovChain
open Domains.Biology.PopulationGenetics.HudsonExample

-- The two short edges overstate the population ratio by exactly one eighth.
example :
    let K := finiteChainKernel (wrightFisher 2)
    let μ := K 1 ⊗ₘ K
    let p : Fin 3 → Fin 3 × Fin 3 → ℝ :=
      ![fun _ => 1 / 2, fun z => (bernstein.z z.1 : ℝ), fun z => (bernstein.z z.2 : ℝ)]
    let F := fun i j => f2 μ p i j / (∫ z, hudsonDen (p i z) (p j z) ∂μ)
    F 0 1 + F 1 2 - F 0 2 = 1 / 8 := by
  intro K μ p F
  have h : F 0 1 = 1 / 4 ∧ F 1 2 = 1 / 4 ∧ F 0 2 = 3 / 8 := two_copy_failure.2.2.2.2.1
  rw [h.1, h.2.1, h.2.2]
  norm_num

-- Check WrightFisherChain.heterozygosity at both generations under the same joint law.
example :
    let K := finiteChainKernel (wrightFisher 2)
    let μ := K 1 ⊗ₘ K
    (∫ z, heterozygosity 2 z.1 ∂μ) = 1 / 4 ∧ (∫ z, heterozygosity 2 z.2 ∂μ) = 1 / 8 := by
  intro K μ
  have step (i : Fin 3) : (∫ j, heterozygosity 2 j ∂K i) =
      (1 - 1 / (2 : ℝ)) * heterozygosity 2 i := by
    rw [show K = finiteChainKernel (wrightFisher 2) from rfl,
      StochasticMatrix.integral_finiteChainKernel, sum_prob_mul_heterozygosity]
    norm_num
  simp only [μ, Measure.integral_compProd .of_finite, integral_const, probReal_univ, one_smul,
    step, integral_const_mul]
  norm_num [heterozygosity, coe_z]
