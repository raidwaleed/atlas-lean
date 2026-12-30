/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.MarkovChain.HarrisRecurrence

/-!
# Tests for Harris recurrence on a general state space
-/

namespace MathlibExtTest.Probability.MarkovChain.HarrisRecurrence

open MeasureTheory ProbabilityTheory MathlibExt.Probability.HarrisRecurrence

-- A path at `true` at time `0` and at `false` afterwards is in `{true}` at no time `n ≥ 1`: it
-- never returns and has no visits.
example : numVisits {true} (measurableSet_singleton true) (fun n => decide (n = 0)) = 0 := by
  simp only [numVisits, Set.encard_eq_zero, Set.eq_empty_iff_forall_notMem, Set.mem_ofPred_eq,
    Set.mem_singleton_iff, decide_eq_true_eq, not_and]
  omega

example : returnTime {true} (measurableSet_singleton true) (fun n => decide (n = 0)) = ⊤ := by
  simp only [returnTime, hittingAfter, Set.mem_singleton_iff, decide_eq_true_eq]
  split_ifs with h
  · obtain ⟨j, hj1, hj0⟩ := h
    simp only [Set.mem_singleton_iff, decide_eq_true_eq] at hj0
    omega
  · rfl

-- A path in `{true}` exactly at time `1` returns at time `1`.
example : returnTime {true} (measurableSet_singleton true) (fun n => decide (n = 1)) = 1 := by
  simp only [returnTime, hittingAfter, Set.mem_singleton_iff, decide_eq_true_eq]
  split_ifs with h
  · have : {i : ℕ | 1 ≤ i ∧ i = 1} = {1} := by
      ext i
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      omega
    rw [this, csInf_singleton]
    rfl
  · exact absurd ⟨1, le_rfl, rfl⟩ h

-- A path that stays in a set visits it infinitely often.
example (x : Bool) : numVisits {x} (measurableSet_singleton x) (fun _ => x) = ⊤ := by
  simp only [numVisits, Set.mem_singleton_iff, and_true]
  exact Set.Infinite.encard_eq (Set.Ici_infinite 1)

-- On a one-point space, the point mass is a maximal irreducibility measure of the identity
-- kernel, and the identity kernel is positive Harris recurrent.
private theorem isMaxIrreducibilityMeasure_id :
    IsMaxIrreducibilityMeasure (Kernel.id : Kernel Unit Unit) (Measure.dirac ()) := by
  have hN := (MarkovChain.irreducibilityPetiteSetsAperiodicity Unit Kernel.id).2
  refine ⟨inferInstance, (hN.2.1 _).mpr ⟨Measure.dirac_ne_zero, fun A hA hψ x => ?_⟩,
    fun φ _ _ s hs => ?_⟩
  · have hA' : A = Set.univ := by
      ext u
      simp only [Set.mem_univ, iff_true]
      by_contra hu
      have : () ∉ A := hu
      rw [Measure.dirac_apply' _ hA] at hψ
      simp [this] at hψ
    subst hA'
    rw [hN.1]
    have : {ω : ℕ → Unit | ∃ n : ℕ, 1 ≤ n ∧ ω n ∈ Set.univ} = Set.univ := by
      ext ω
      simp only [Set.mem_univ, and_true, Set.mem_ofPred_eq, iff_true]
      exact ⟨1, le_rfl⟩
    rw [this, measure_univ]
    exact one_pos
  · have hs' : s = ∅ := by
      ext u
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hu
      simp [Measure.dirac_apply_of_mem (show () ∈ s from hu)] at hs
    simp [hs']

private theorem isHarrisRecurrent_id :
    IsHarrisRecurrent (Kernel.id : Kernel Unit Unit) (Measure.dirac ())
      isMaxIrreducibilityMeasure_id := by
  intro A hA hψ x
  have hA' : A = Set.univ := by
    ext u
    simp only [Set.mem_univ, iff_true]
    by_contra hu
    have : () ∉ A := hu
    rw [Measure.dirac_apply' _ hA] at hψ
    simp [this] at hψ
  subst hA'
  have : {ω : ℕ → Unit | numVisits Set.univ hA ω = ⊤} = Set.univ := by
    ext ω
    simp only [numVisits, Set.mem_univ, and_true, Set.mem_ofPred_eq, iff_true]
    exact Set.Infinite.encard_eq (Set.Ici_infinite 1)
  rw [this, measure_univ]

example : IsPositiveHarrisRecurrent (Kernel.id : Kernel Unit Unit) (Measure.dirac ())
    isMaxIrreducibilityMeasure_id isHarrisRecurrent_id :=
  ⟨Measure.dirac (), inferInstance, by
    simp [Kernel.Invariant, Measure.dirac_bind (Kernel.measurable _), Kernel.id_apply]⟩

end MathlibExtTest.Probability.MarkovChain.HarrisRecurrence
