/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationGenetics.PoissonMutationTrajectory
import MathlibExt.Probability.Distributions.PoissonKernel

/-! # Boundary cases for Poisson mutation trajectories -/

open MeasureTheory ProbabilityTheory Domains.Biology.PopulationGenetics
open WantedExt.Biology.PoissonMutationSelectionWanted

-- Starting at zero, only the new mutations enter the first census.
example : generation 1 (1 / 2) (Measure.dirac 0) = poissonMeasure 1 := by
  have h := (poisson_mutation_trajectory 1 (1 / 2) 0 (by norm_num) (by norm_num) (by norm_num)
    le_rfl (poissonMeasure (Real.toNNReal 0)) rfl 1).2.1
  norm_num [poissonMeasure_zero] at h
  exact h

-- Without new mutations, two rounds of selection reduce the mean from four to one.
example : (generation 0 (1 / 2))^[2] (poissonMeasure 4) = poissonMeasure 1 := by
  have h := (poisson_mutation_trajectory 0 (1 / 2) 4 le_rfl (by norm_num) (by norm_num)
    (by norm_num) (poissonMeasure (Real.toNNReal 4)) rfl 2).2.1
  norm_num at h
  exact h

-- When both rates vanish, fitness is one at every census.
example (t : ℕ) : (∫ k, fitness (1 / 2) k ∂(generation 0 (1 / 2))^[t] (Measure.dirac 0)) = 1 := by
  simpa [poissonMeasure_zero] using poisson_mutation_mean_fitness 0 (1 / 2) 0 le_rfl
    (by norm_num) (by norm_num) le_rfl (poissonMeasure (Real.toNNReal 0)) rfl t

example (t : ℕ) : (generation 1 (1 / 2))^[t] (poissonMeasure 2) = poissonMeasure 2 := by
  have h := poisson_mutation_equilibrium_iterate 1 (1 / 2) (by norm_num) (by norm_num)
    (by norm_num) (poissonMeasure (Real.toNNReal (1 / (1 / 2)))) rfl t
  norm_num at h
  exact h
