/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import MathlibExt.GameTheory.FairDivision.MeasurablePartitions
import MathlibExt.MeasureTheory.Measure.StandardIsomorphism

/-!
# Tests for the values of the pieces of a partition

The first player values only `(0, 1]` and the second only `(1, 2]`, each with Lebesgue measure.

* The cake can be cut into two pieces that both players value at `1 / 3` and `2 / 3`.
* Some partition into two pieces gives each player a piece worth more than `1 / 2`.
-/

namespace MathlibExtTest.GameTheory.FairDivision.MeasurablePartitions

open MeasureTheory Set MathlibExt.GameTheory.FairDivision.MeasurablePartitions

private noncomputable def value : Fin 2 → Measure ℝ :=
  ![volume.restrict (Ioc 0 1), volume.restrict (Ioc 1 2)]

private instance (i : Fin 2) : IsProbabilityMeasure (value i) := by
  constructor
  fin_cases i <;> norm_num [value]

private theorem isAtomless_value (i : Fin 2) : IsAtomless (value i) := by
  have : NullSingletonClass (value i) := by
    fin_cases i
    exacts [inferInstanceAs (NullSingletonClass (volume.restrict (Ioc (0 : ℝ) 1))),
      inferInstanceAs (NullSingletonClass (volume.restrict (Ioc (1 : ℝ) 2)))]
  exact MathlibExt.StandardProbabilitySpace.isAtomless_of_nullSingletonClass _

example : ∃ A : Fin 2 → Set ℝ, IsPartition A ∧ ∀ i,
    (value i).real (A 0) = 1 / 3 ∧ (value i).real (A 1) = 2 / 3 := by
  obtain ⟨A, hA, h⟩ := (dubins_spanier value isAtomless_value).2.1 2 ![1 / 3, 2 / 3]
    (fun j => by fin_cases j <;> norm_num) (by rw [Fin.sum_univ_two]; norm_num)
  exact ⟨A, hA, fun i => ⟨h i 0, h i 1⟩⟩

example : ∃ A : Fin 2 → Set ℝ, IsPartition A ∧ ∀ i, 1 / 2 < (value i).real (A i) := by
  have hne : value 0 ≠ value 1 := fun h => by
    have h1 := congrArg (fun μ : Measure ℝ => μ (Ioc 0 1)) h
    norm_num [value, Ioc_inter_Ioc] at h1
  obtain ⟨A, hA, h⟩ := (dubins_spanier value isAtomless_value).2.2.1 ⟨0, 1, hne⟩
  exact ⟨A, hA, fun i => by simpa using h i⟩

end MathlibExtTest.GameTheory.FairDivision.MeasurablePartitions
