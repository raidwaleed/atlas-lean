/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.StatisticalGenetics.EffectSizeAlphaModel
import Domains.Biology.StatisticalGenetics.FisherDecomposition
import Domains.Biology.PopulationGenetics.Selection
import Mathlib.Tactic.NormNum

/-!
# Checks for the alpha model and the underdominant genotype fitnesses

A one-locus trait value; the mean squared effect and the expected heritability of a variant whose
effect is `3` at every frequency; the alpha model with constant `1` for every exponent; and the
underdominant genotype fitnesses with `V_S = 5` and `β = 1`, so `s_ud = -1/10`. One generation of
diploid viability selection with these fitnesses takes the derived frequency `1/4` to `37/154`,
a change of `s_ud x (1 - x) (1 - 2x) / w̄ = -3/308` with `w̄ = 1 + 2 s_ud x (1 - x) = 77/80`.
-/

open MeasureTheory Set
open Domains.Biology.StatisticalGenetics.EffectSizeAlphaModel
open MathlibExt.Biology.StatisticalGenetics.FisherDecomposition (biallelicFreq)
open MathlibExt.Biology.PopulationGenetics.Classical.QuantMutationSelection (Params)
open MathlibExt.Biology.PopulationGenetics.Selection (diploidSelect)

namespace DomainsTest.Biology.StatisticalGenetics.EffectSizeAlphaModel

-- One locus with effect `2`, genotypes `1` and `0`, and noise `1/2`.
example : traitValue (L := 1) (fun _ => 2) (fun _ => 1) (fun _ => 0) (1 / 2) = 5 / 2 := by
  norm_num [traitValue]

-- An effect of `3` at every frequency has mean squared effect `9`.
example (x : ℝ) : meanSqEffect (fun _ => Measure.dirac (3 : ℝ)) x = 9 := by
  norm_num [meanSqEffect]

-- Its expected heritability at frequency `1/4` is `2 (1/4) (3/4) 9 = 27/8`.
example : expectedHeritability (fun _ => Measure.dirac (3 : ℝ)) (1 / 4) = 27 / 8 := by
  norm_num [expectedHeritability]

-- Effects of size `√((x (1 - x))^α)` give the alpha model with constant `1`.
example (α : ℝ) :
    IsAlphaModel (fun x => Measure.dirac (Real.sqrt ((x * (1 - x)) ^ α))) α := by
  refine ⟨1, one_pos, fun x hx => ?_⟩
  have h : 0 ≤ (x * (1 - x)) ^ α :=
    Real.rpow_nonneg (mul_nonneg hx.1.le (sub_nonneg.mpr hx.2.le)) α
  simp [meanSqEffect, Real.sq_sqrt h]

/-- Selection width `5`; the mutation parameters play no part here. -/
private noncomputable def width5 : Params :=
  ⟨5, 1 / 2, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩

-- With `β = 1` and `V_S = 5`, `s_ud = -1/10`.
example : underdominanceCoeff width5 1 = -1 / 10 := by
  norm_num [underdominanceCoeff, width5]

-- At frequency `1/2` the heterozygote has fitness `1` and each homozygote `1 + s_ud`.
example : underdominantFitness width5 1 (1 / 2) true false = 1 ∧
    underdominantFitness width5 1 (1 / 2) true true = 9 / 10 := by
  norm_num [underdominantFitness, underdominanceCoeff, width5]

-- One generation of viability selection takes the derived frequency `1/4` to `37/154`.
example : diploidSelect (biallelicFreq (1 / 4)) (underdominantFitness width5 1 (1 / 4)) true =
    37 / 154 := by
  norm_num [diploidSelect, MathlibExt.Biology.PopulationGenetics.Selection.marginalFitness,
    MathlibExt.Biology.PopulationGenetics.Selection.diploidMeanFitness, biallelicFreq,
    underdominantFitness, underdominanceCoeff, width5, Fintype.sum_bool]

end DomainsTest.Biology.StatisticalGenetics.EffectSizeAlphaModel
