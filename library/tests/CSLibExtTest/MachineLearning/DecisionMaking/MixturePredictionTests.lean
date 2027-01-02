/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.DecisionMaking.MixturePrediction

/-!
# Tests for the mixture prediction of a finite class

The examples hold for finitely many candidates with densities along a run:

* with one candidate the mixture predicts as that candidate at every round whose likelihood is
  positive and finite; this example assumes those two conditions;
* when every candidate gives the density $1$ to every outcome, the mixture does too; this example
  assumes at least one candidate;
* the likelihood the mixture gives to a run of no round is $1$; this example assumes at least one
  candidate and that their number is finite.
-/

namespace Cslib.MachineLearning.DecisionMaking.MixturePredictionTest

open Finset Cslib.MachineLearning.DecisionMaking
open scoped ENNReal

/-- With one candidate the mixture predicts as that candidate. The example assumes the
likelihood of the first rounds positive and finite. -/
example {ι : Type} [Fintype ι] [Unique ι] (x : ι → ℕ → ℝ≥0∞) (t : ℕ)
    (h0 : prefixLikelihood x default t ≠ 0) (htop : prefixLikelihood x default t ≠ ⊤) :
    mixturePrediction x t = x default t := by
  rw [mixturePrediction, Finset.univ_unique, Finset.sum_singleton, mixtureWeight,
    Finset.univ_unique, Finset.sum_singleton, ENNReal.div_self h0 htop, one_mul]

/-- When every candidate gives the density $1$ to every outcome, so does the mixture. The example
assumes at least one candidate. -/
example {ι : Type} [Fintype ι] [Nonempty ι] (t : ℕ) :
    mixturePrediction (fun (_ : ι) (_ : ℕ) ↦ (1 : ℝ≥0∞)) t = 1 := by
  have hcard : (Fintype.card ι : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos_iff.2 ‹Nonempty ι›).ne'
  have hpre : ∀ (i : ι) (s : ℕ),
      prefixLikelihood (fun (_ : ι) (_ : ℕ) ↦ (1 : ℝ≥0∞)) i s = 1 := fun i s ↦ by
    simp [prefixLikelihood]
  simp only [mixturePrediction, mixtureWeight, hpre, mul_one]
  rw [← ENNReal.sum_div, sum_const, card_univ, nsmul_eq_mul, mul_one,
    ENNReal.div_self hcard (by simp)]

/-- The likelihood the mixture gives to a run of no round is $1$. The example assumes at least
one candidate. -/
example {ι : Type} [Fintype ι] [Nonempty ι] (x : ι → ℕ → ℝ≥0∞) :
    ∏ t ∈ range 0, mixturePrediction x t = 1 := by
  simp

end Cslib.MachineLearning.DecisionMaking.MixturePredictionTest
