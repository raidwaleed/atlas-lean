/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.ADMIXTOOLS
public import Domains.Biology.PopulationGenetics.WrightFisherChain
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import MathlibExt.Probability.MarkovChain.RandomTargetLemma

/-!
# Nonadditivity of the population Hudson ratio

The joint law of the middle and final counts uses the neutral Wright–Fisher kernel twice.
The second draw starts from the first draw's count, not from the ancestral frequency.
-/

open MeasureTheory ProbabilityTheory
open MathlibExt.Biology.PopulationGenetics.ADMIXTOOLS
open MathlibExt.Biology.PopulationGenetics.FStatistics
open MathlibExt.Biology.PopulationGenetics.WrightFisherChain
open MathlibExt.Probability.FiniteMarkovChain

namespace Domains.Biology.PopulationGenetics.HudsonExample

/-- **Hudson $F_{ST}$ need not add along a neutral lineage.** The ancestral allele frequency
is fixed at $1/2$ (population 0). Take one neutral Wright–Fisher generation on each edge,
with two gene copies in each population: ancestral (0), middle (1), and final (2). Write
$d(X,Y)=\mathbb E[(p_X-p_Y)^2]$ and $D(X,Y)=\mathbb E[p_X(1-p_Y)+p_Y(1-p_X)]$.
The population Hudson ratio is $d/D$ for positive $D$, not an average of sitewise ratios.

In edge order $(0,1),(1,2),(0,2)$ the values of $d$ are $1/8,1/16,3/16$ and those of
$D$ are $1/2,1/4,1/2$, all positive. Thus $f_2$ adds along the path, but the Hudson ratios
$1/4,1/4,3/8$ do not. This example is derived here using `FStatistics.f2`,
`ADMIXTOOLS.hudsonDen` and `WrightFisherChain.wrightFisher`.

Source: B. M. Peter, *Admixture, population structure, and F-statistics*, Genetics 202
(2016), 1485–1501, <https://doi.org/10.1534/genetics.115.183913> (not read; unverified).
Bibliographic background only. -/
public theorem two_copy_failure :
    let K := finiteChainKernel (wrightFisher 2)
    let μ := K 1 ⊗ₘ K
    let p : Fin 3 → Fin 3 × Fin 3 → ℝ :=
      ![fun _ => 1 / 2, fun z => (bernstein.z z.1 : ℝ), fun z => (bernstein.z z.2 : ℝ)]
    let d := f2 μ p
    let D := fun i j => ∫ z, hudsonDen (p i z) (p j z) ∂μ
    let F := fun i j => d i j / D i j
    IsProbabilityMeasure μ ∧
      (d 0 1 = 1 / 8 ∧ d 1 2 = 1 / 16 ∧ d 0 2 = 3 / 16) ∧
      (D 0 1 = 1 / 2 ∧ D 1 2 = 1 / 4 ∧ D 0 2 = 1 / 2) ∧
      (0 < D 0 1 ∧ 0 < D 1 2 ∧ 0 < D 0 2) ∧
      (F 0 1 = 1 / 4 ∧ F 1 2 = 1 / 4 ∧ F 0 2 = 3 / 8) ∧
      d 0 2 = d 0 1 + d 1 2 ∧ F 0 2 ≠ F 0 1 + F 1 2 := by
  intro K μ p d D F
  have eval (f : Fin 3 × Fin 3 → ℝ) : (∫ z, f z ∂μ) =
      f (0, 0) / 4 + f (1, 0) / 8 + f (1, 1) / 4 + f (1, 2) / 8 + f (2, 2) / 4 := by
    rw [show μ = K 1 ⊗ₘ K from rfl, Measure.integral_compProd .of_finite]
    simp only [K, StochasticMatrix.integral_finiteChainKernel]
    norm_num [Fin.sum_univ_succ, wrightFisher_prob, coe_z]
    ring
  refine ⟨inferInstance, ?_⟩
  norm_num [F, d, D, f2, hudsonDen, eval, p, coe_z]

end Domains.Biology.PopulationGenetics.HudsonExample
