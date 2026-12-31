/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.PointProcess.BoundedVoid

open MathlibExt MeasureTheory Set

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  (μ : Measure Ω) (ν : Measure Ω') [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

-- The test set is unbounded and the sample spaces need not be the same.
example (N : Ω → Measure ℝ) (M : Ω' → Measure ℝ)
    (hN : ∀ A : Set ℝ, MeasurableSet A → MeasurableSet {w | N w A = 0})
    (hM : ∀ A : Set ℝ, MeasurableSet A → MeasurableSet {w | M w A = 0})
    (h : ∀ B : Set ℝ, MeasurableSet B → Bornology.IsBounded B →
      μ {w | N w B = 0} = ν {w | M w B = 0}) :
    μ {w | N w univ = 0} = ν {w | M w univ = 0} :=
  void_probability_eq_of_bounded μ ν N M hN hM h univ .univ

-- The zero processes meet all the point-process hypotheses, even on an empty space.
example {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompleteSpace X]
    [TopologicalSpace.SeparableSpace X] (A : Set X) (hA : MeasurableSet A) :
    μ {_w | (0 : Measure X) A = 0} = ν {_w | (0 : Measure X) A = 0} := by
  have hcount : ∃ m : ℕ → Measure X, (0 : Measure X) = Measure.sum m ∧
      ∀ i B, MeasurableSet B → ∃ k : ℕ, m i B = k :=
    ⟨fun _ => 0, by simp, fun _ _ _ => ⟨0, by simp⟩⟩
  exact point_process_void_probability_eq_of_bounded μ ν (fun _ => 0) (fun _ => 0)
    (fun _ _ => measurable_const) (fun _ _ => measurable_const) (fun _ => hcount)
    (fun _ => hcount) (by simp) (by simp) (by simp) (by simp) (by simp) A hA
