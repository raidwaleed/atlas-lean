/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.PACLearning.RealizableEpsilonNet

/-!
# Tests for the ε-net bound for consistent hypotheses

The class of all binary classifiers on a two-point set has finite VC dimension $d$, measurable
misclassification sets and pointwise separable 0-1 losses. With $\varepsilon = 1/2$ and $16$ draws
from any law, the outer probability that some classifier makes no error on the sample and has error
probability at least $1/2$ is at most $2 \sum_{j \le d} \binom{32}{j} 2^{-4}$.

Every hypothesis is proved.
-/

namespace CSLibExtTest.MachineLearning.RealizableEpsilonNetTests

open MeasureTheory Real Cslib.MachineLearning.PACLearning
open MathlibExt.Probability.UniformLawsWanted (PointwiseSeparable)

-- The class of all binary classifiers on a two-point set.
private abbrev H : ConceptClass (Fin 2) Bool := Set.univ

-- It has finite VC dimension.
private theorem hasFiniteVCDim_H : HasFiniteVCDim H :=
  hasFiniteVCDim_iff.2 ⟨2, fun W _ ↦ by simpa using W.card_le_univ⟩

-- Its 0-1 losses are pointwise separable: the whole class is countable.
private theorem pointwiseSeparable_H :
    PointwiseSeparable fun (h : H) ↦ zeroOneLoss (h : Fin 2 → Bool) :=
  ⟨Set.univ, Set.countable_univ, fun h ↦ ⟨fun _ ↦ h, fun _ ↦ Set.mem_univ _,
    fun _ ↦ tendsto_const_nhds⟩⟩

/-- Sixteen draws at accuracy one half. -/
example (D : Measure (Fin 2 × Bool)) [IsProbabilityMeasure D] :
    (Measure.pi fun _ : Fin 16 ↦ D) {S | ∃ h ∈ H, (∀ k, h (S k).1 = (S k).2) ∧
        1 / 2 ≤ D.real {z | h z.1 ≠ z.2}} ≤
      ENNReal.ofReal (2 * (∑ j ∈ Finset.range (vcDim H + 1), ((2 * 16).choose j : ℝ)) *
        (2 : ℝ) ^ (-(1 / 2 * (16 : ℕ) / 2 : ℝ))) :=
  measure_exists_consistent_le hasFiniteVCDim_H (fun _ _ ↦ MeasurableSet.of_discrete)
    pointwiseSeparable_H D (by norm_num) (by norm_num)

end CSLibExtTest.MachineLearning.RealizableEpsilonNetTests
