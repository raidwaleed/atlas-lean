/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.ExtremaTicketMeanPartition
import Mathlib.Tactic

/-! # Partition-valued mean gaps behind extrema tickets

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.2.3, pp. 22–23. Vadhan repeats independent randomized decisions. At every cutoff this model takes both extreme outcomes of two independent but not necessarily identical sources. -/

namespace ExtremaTicketMeanPartitionTest
open MathlibExt.Probability.ExtremaTicketMeanPartition

example : ticket (1/5) (2/5) = ticket (2/5) (1/5) ∧
    ticket (1/5) (2/5) ≠ ticket (1/4) (7/20) := by norm_num [ticket]

-- Against a point mass at zero, the mean of a law with unbounded support is the sum of its tails.
example (u : ℕ → ℝ) (nonneg : ∀ n, 0 ≤ u n) (unit : HasSum u 1)
    (mean : Summable fun n : ℕ ↦ n * u n) :
    ∑' n : ℕ, n * u n = ∑' k, (1 - ∑ n ∈ Finset.range (k + 1), u n) := by
  have zero : (fun n : ℕ ↦ (n : ℝ) * if n = 0 then 1 else 0) = fun _ ↦ 0 := by
    funext n; split_ifs with h <;> simp [h]
  have gap := (mean_gap u (fun n ↦ if n = 0 then 1 else 0)
    (fun n ↦ ⟨nonneg n, by split_ifs <;> norm_num⟩) ⟨unit, hasSum_ite_eq 0 1⟩
    ⟨mean, by rw [zero]; exact summable_zero⟩).2
  simpa using gap

end ExtremaTicketMeanPartitionTest
