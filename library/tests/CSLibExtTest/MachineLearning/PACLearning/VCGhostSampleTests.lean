/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.PACLearning.VCGhostSample

/-!
# Tests for the ghost sample and the growth function

The class of all binary classifiers on a set of $4$ points, with two draws from any law:

* the expected uniform deviation is at most the expected deviation between two samples;
* the latter is at most $\sqrt{2 \log(2\tau(4))/2}$, with $\tau$ the growth function of the class;
* the expected uniform deviation is at most $(4 + 2\sqrt{\log \tau(4)})/\sqrt 4$.

Every hypothesis is proved.
-/

namespace CSLibExtTest.MachineLearning.VCGhostSampleTests

open MeasureTheory Real Cslib.MachineLearning.PACLearning
open MathlibExt.Probability.UniformLawsWanted

-- The class of all binary classifiers on a set of 4 points.
private abbrev H : ConceptClass (Fin 4) Bool := Set.univ

-- Its misclassification sets are measurable.
private theorem measurableSet_H : ∀ h ∈ H, MeasurableSet {p : Fin 4 × Bool | h p.1 ≠ p.2} :=
  fun _ _ ↦ MeasurableSet.of_discrete

-- Its 0-1 losses are pointwise separable: the whole class is countable.
private theorem pointwiseSeparable_H :
    PointwiseSeparable fun (h : H) ↦ zeroOneLoss (h : Fin 4 → Bool) :=
  ⟨Set.univ, Set.countable_univ, fun h ↦ ⟨fun _ ↦ h, fun _ ↦ Set.mem_univ _,
    fun _ ↦ tendsto_const_nhds⟩⟩

-- The domain has 4 points.
private theorem card_four : ∃ u : Finset (Fin 4), u.card = 2 * 2 := ⟨Finset.univ, by simp⟩

/-- The ghost-sample bound for two draws. -/
example (D : Measure (Fin 4 × Bool)) [IsProbabilityMeasure D] :
    ∫ x, uniformDeviation D (fun (h : H) ↦ zeroOneLoss (h : Fin 4 → Bool)) (n := 2)
        (by norm_num) x ∂(Measure.pi fun _ : Fin 2 ↦ D) ≤
      ∫ p, ghostDeviation (fun (h : H) ↦ zeroOneLoss (h : Fin 4 → Bool)) p.1 p.2
        ∂((Measure.pi fun _ : Fin 2 ↦ D).prod (Measure.pi fun _ : Fin 2 ↦ D)) :=
  integral_uniformDeviation_le_integral_ghostDeviation D
    (fun _ ↦ measurable_of_countable _) (fun h z ↦ by
      simp only [zeroOneLoss, Set.indicator_apply, Set.mem_Icc]
      split_ifs <;> norm_num) pointwiseSeparable_H (by norm_num)

/-- The growth-function bound on the ghost deviation for two draws. -/
example (D : Measure (Fin 4 × Bool)) [IsProbabilityMeasure D] :
    ∫ p, ghostDeviation (fun (h : H) ↦ zeroOneLoss (h : Fin 4 → Bool)) p.1 p.2
        ∂((Measure.pi fun _ : Fin 2 ↦ D).prod (Measure.pi fun _ : Fin 2 ↦ D)) ≤
      √(2 * log (2 * growthFunction H (2 * 2)) / 2) := by
  simpa using integral_ghostDeviation_zeroOneLoss_le measurableSet_H pointwiseSeparable_H D
    (m := 2) (by norm_num) card_four

/-- The expected uniform deviation for two draws. -/
example (D : Measure (Fin 4 × Bool)) [IsProbabilityMeasure D] :
    ∫ x, uniformDeviation D (fun (h : H) ↦ zeroOneLoss (h : Fin 4 → Bool)) (n := 2)
        (by norm_num) x ∂(Measure.pi fun _ : Fin 2 ↦ D) ≤
      (4 + 2 * √(log (growthFunction H (2 * 2)))) / √(2 * 2) := by
  simpa using integral_uniformDeviation_zeroOneLoss_le measurableSet_H pointwiseSeparable_H D
    (m := 2) (by norm_num) card_four

end CSLibExtTest.MachineLearning.VCGhostSampleTests
