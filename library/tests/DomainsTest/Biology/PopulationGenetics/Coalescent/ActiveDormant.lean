/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationGenetics.Coalescent.ActiveDormant

open Finset MeasureTheory ProbabilityTheory
open Domains.Biology.PopulationGenetics.Coalescent.EwensFreezeMerge
open Domains.Biology.PopulationGenetics.Coalescent.ActiveDormant
open scoped ENNReal NNReal

noncomputable section

variable {c K : ℝ}

-- The two attainable counts for a sample of one label.
private def dormant : State 1 := ⟨⊥, ∅, empty_subset _⟩

example :
    generator 1 c K (initial 1) dormant = c ∧ generator 1 c K dormant (initial 1) = c * K := by
  simp +decide [generator]

example :
    let a := Set.rangeFactorization counts (initial 1)
    let d := Set.rangeFactorization counts dormant
    countGenerator 1 c K a d = c ∧ countGenerator 1 c K d a = c * K := by
  have ha : counts (initial 1) = (1, 0) := by simp [counts, initial, frozen]
  have hd : counts dormant = (0, 1) := by simp [counts, dormant, frozen]
  norm_num [countGenerator, Set.rangeFactorization, ha, hd, Nat.choose]

-- Only an active pair can merge into one active block.
private def bothDormant : State 2 := ⟨⊥, ∅, empty_subset _⟩

private def merged : State 2 :=
  ⟨⊤, (⊤ : Finpartition (univ : Finset (Fin 2))).parts, Subset.refl _⟩

example : generator 2 c K (initial 2) merged = 1 ∧ generator 2 c K bothDormant merged = 0 := by
  simp +decide [generator]

-- The count projection preserves unit mass for every starting partition.
example (hc : 0 < c) (hK : 0 < K) {k : ℕ} (s : State k) :
    IsProbabilityMeasure
      ((seedBank hc hK s).map fun x t => Set.rangeFactorization counts (x t)) := by
  obtain ⟨h, hlaw⟩ := counts_path_law hc hK s
  rw [hlaw]
  apply pathMeasure_probability h (fun _ => ENNReal.toReal_nonneg)
  rw [sum_eq_single_of_mem (Set.rangeFactorization counts s) (mem_univ _)]
  · simp [PMF.pure_apply]
  · intro i _ hi
    simp [PMF.pure_apply, hi]

-- From two active singleton blocks the actual path expectation does not involve c.
example (hc : 0 < c) (hK : 0 < K) :
    ∫⁻ ω, ctmcHittingTime (generator 2 c K) (initial 2) {t | #t.partition.parts = 1} ω
        ∂ctmcInputMeasure (isRateMatrix_generator 2 hc hK) =
      ENNReal.ofReal (((1 + K) / K) ^ 2) := by
  simpa [initial] using (two_lineage_mean hc hK).1 (initial 2)
