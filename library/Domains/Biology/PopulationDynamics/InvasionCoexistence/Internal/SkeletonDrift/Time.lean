/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.PopulationDynamics.InvasionCoexistence.Internal.Semigroup
public import Mathlib.Probability.Kernel.MeasurableIntegral

/-!
# Measurability in time of the transition laws
-/

@[expose] public section

namespace PopulationDynamics.Invasion.EcologicalCoefficients.Internal

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal

variable {n m : ℕ} {d : EcologicalCoefficients n m} {K : ℝ≥0 → Kernel (State n m) (State n m)}

/- For a fixed start, the law at time `t` depends measurably on `t`. -/
private theorem measurable_time (hd : Regular d) (hK : Solves d K) (z : State n m) :
    Measurable fun t : ℝ≥0 => K t z := by
  have := hK.markov
  exact .measure_of_isPiSystem_of_isProbabilityMeasure (S := {s | IsOpen s})
    BorelSpace.measurable_eq isPiSystem_isOpen fun O hO =>
      (lowerSemicontinuous_time hd hK z hO).measurable

/- The laws from one start, as a kernel from real times. -/
private noncomputable def timeKernel (hd : Regular d) (hK : Solves d K) (z : State n m) :
    Kernel ℝ (State n m) :=
  ⟨fun s => K s.toNNReal z, (measurable_time hd hK z).comp measurable_real_toNNReal⟩

/- The expectation of a measurable function depends measurably on the time. -/
theorem stronglyMeasurable_time (hd : Regular d) (hK : Solves d K) (z : State n m)
    {f : State n m → ℝ} (hf : Measurable f) :
    StronglyMeasurable fun s : ℝ => ∫ y, f y ∂K s.toNNReal z :=
  hf.stronglyMeasurable.integral_kernel (κ := timeKernel hd hK z)

/- A bounded observable has an interval integrable expectation. -/
theorem intervalIntegrable_time (hd : Regular d) (hK : Solves d K) (z : State n m)
    {f : State n m → ℝ} (hf : Measurable f) {C : ℝ} {a b : ℝ}
    (hC : ∀ s ∈ uIoc a b, |∫ y, f y ∂K s.toNNReal z| ≤ C) :
    IntervalIntegrable (fun s : ℝ => ∫ y, f y ∂K s.toNNReal z) volume a b := by
  rw [intervalIntegrable_iff]
  refine Measure.integrableOn_of_bounded (M := C) (by simp)
    (stronglyMeasurable_time hd hK z hf).aestronglyMeasurable ?_
  exact (ae_restrict_mem measurableSet_uIoc).mono hC

end PopulationDynamics.Invasion.EcologicalCoefficients.Internal
