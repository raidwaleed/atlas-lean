/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.PACLearning.VCUniformConvergence

/-!
# Tests for the uniform convergence of classes of finite VC dimension

The class of all binary classifiers on a two-point set has VC dimension $d = 2$, measurable
misclassification sets and pointwise separable 0-1 losses (it is finite), so:

* it has the uniform convergence property with sample size
  $\lceil 50000\,(d + \log(2/\delta))/\varepsilon^2 \rceil$ for $\varepsilon, \delta \in (0, 1)$;
* its agnostic sample complexity is at most
  $\max(1, \lceil 200000\,(d + \log(2/\delta))/\varepsilon^2 \rceil)$ for
  $\varepsilon, \delta \in (0, 1)$;
* on $10$ draws from any law, with probability at least $1/2$ every classifier has empirical risk
  within $(28 + 72\sqrt d)/\sqrt{10} + \sqrt{\log 4/20}$ of its risk.

Every hypothesis is proved.
-/

namespace CSLibExtTest.MachineLearning.VCUniformConvergenceTests

open MeasureTheory Real Cslib.MachineLearning.PACLearning
open MathlibExt.Probability.UniformLawsWanted (PointwiseSeparable)

-- The class of all binary classifiers on a two-point set.
private abbrev H : ConceptClass (Fin 2) Bool := Set.univ

-- It has finite VC dimension.
private theorem hasFiniteVCDim_H : HasFiniteVCDim H :=
  hasFiniteVCDim_iff.2 ⟨2, fun W _ ↦ by simpa using W.card_le_univ⟩

-- Its misclassification sets are measurable.
private theorem measurableSet_H : ∀ h ∈ H, MeasurableSet {p : Fin 2 × Bool | h p.1 ≠ p.2} :=
  fun _ _ ↦ MeasurableSet.of_discrete

-- Its 0-1 losses are pointwise separable: the whole class is countable.
private theorem pointwiseSeparable_H :
    PointwiseSeparable fun (h : H) ↦ zeroOneLoss (h : Fin 2 → Bool) :=
  ⟨Set.univ, Set.countable_univ, fun h ↦ ⟨fun _ ↦ h, fun _ ↦ Set.mem_univ _,
    fun _ ↦ tendsto_const_nhds⟩⟩

/-- The class of all classifiers on two points has uniform convergence. -/
example : IsUniformConvergenceBound (fun (h : H) ↦ zeroOneLoss (h : Fin 2 → Bool))
    (fun ε δ ↦ ⌈50000 * (vcDim H + log (2 / δ)) / ε ^ 2⌉₊) :=
  isUniformConvergenceBound_of_hasFiniteVCDim hasFiniteVCDim_H measurableSet_H pointwiseSeparable_H

/-- Its agnostic sample complexity. -/
example (ε δ : Set.Ioo (0 : NNReal) 1) :
    sampleComplexity IsPACLearnerFor H ε δ Set.univ ≤
      max 1 ⌈200000 * (vcDim H + log (2 / (δ : ℝ))) / (ε : ℝ) ^ 2⌉₊ :=
  sampleComplexity_le_of_hasFiniteVCDim hasFiniteVCDim_H measurableSet_H pointwiseSeparable_H ε δ

/-- Ten draws with confidence one half. -/
example (D : Measure (Fin 2 × Bool)) [IsProbabilityMeasure D] :
    1 - 1 / 2 ≤ (Measure.pi fun _ : Fin 10 ↦ D).real {S | IsRepresentative
      (fun (h : H) ↦ zeroOneLoss (h : Fin 2 → Bool)) D S
      ((28 + 72 * √(vcDim H)) / √10 + √(log (2 / (1 / 2)) / (2 * 10)))} := by
  have := measureReal_isRepresentative_zeroOneLoss_ge hasFiniteVCDim_H measurableSet_H
    pointwiseSeparable_H D (m := 10) (δ := 1 / 2) ⟨by norm_num, by norm_num⟩
  simpa using this

end CSLibExtTest.MachineLearning.VCUniformConvergenceTests
