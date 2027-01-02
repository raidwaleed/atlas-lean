/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.OnlinePrefixErrors
import CSLibExt.MachineLearning.Halving

/-!
# Tests for the expected errors of the hypotheses of an online learner

The halving algorithm started from all classifiers on $\{0, 1\}$ makes at most $2$ mistakes on
every sequence they realize. So for every law $D$ realized by them, on $m$ independent draws from
$D$, the sum over $t \le m$ of the expected errors of its hypotheses after $t$ examples is at most
$2$, and their average is at most $2/(m + 1)$.

The example assumes that $D$ is realized by the class; every other hypothesis is proved.
-/

namespace CSLibExtTest.MachineLearning.OnlinePrefixErrorsTests

open MeasureTheory Cslib.MachineLearning Cslib.MachineLearning.OnlineClassification
open Cslib.MachineLearning.PACLearning
open scoped ENNReal

-- The halving algorithm on all classifiers on `Bool` makes at most two mistakes.
private theorem mistakes_halving_le (S : List (Bool × Bool))
    (hS : Realizable (↑(Finset.univ : Finset (Bool → Bool))) (fun t : Fin S.length ↦ S[t])) :
    mistakes (Halving.halvingPredict Finset.univ) S ≤ 2 := by
  obtain ⟨c, hc, hcS⟩ := hS
  have hreal : ∃ c ∈ (Finset.univ : Finset (Bool → Bool)), ∀ e ∈ S, c e.1 = e.2 :=
    ⟨c, Finset.mem_univ c, fun e he ↦ by
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
      exact (hcS ⟨j, hj⟩).symm⟩
  have h := Halving.halving_mistakes_bound _ S hreal
  rw [halvingMistakes_eq_mistakes] at h
  have hcard : (Finset.univ : Finset (Bool → Bool)).card = 2 ^ 2 := by decide
  rw [hcard] at h
  exact (Nat.pow_le_pow_iff_right (by norm_num)).1 h

/-- For a probability law $D$ realized by the class of all classifiers on $\{0, 1\}$ and $m$
independent draws from $D$, the expected errors of the hypotheses of the halving algorithm on that
class after $0, 1, \dots, m$ examples add up to at most $2$, and their mean is at most
$2/(m + 1)$. -/
example (D : Measure (Bool × Bool)) [IsProbabilityMeasure D]
    (hD : D ∈ realizableFamily (↑(Finset.univ : Finset (Bool → Bool)))) (m : ℕ) :
    ∑ t ∈ Finset.range (m + 1), ∫⁻ S, error D (Halving.halvingPredict Finset.univ
        ((List.ofFn S).take t)) ∂(Measure.pi fun _ : Fin m ↦ D) ≤ 2 ∧
      (∑ t ∈ Finset.range (m + 1), ∫⁻ S, error D (Halving.halvingPredict Finset.univ
        ((List.ofFn S).take t)) ∂(Measure.pi fun _ : Fin m ↦ D)) / (m + 1) ≤ 2 / (m + 1) := by
  have := sum_lintegral_error_take_le (fun n ↦ measurable_of_countable _) mistakes_halving_le D hD m
  exact_mod_cast this

end CSLibExtTest.MachineLearning.OnlinePrefixErrorsTests
