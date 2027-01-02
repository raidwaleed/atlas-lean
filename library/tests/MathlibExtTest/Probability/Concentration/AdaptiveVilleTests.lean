/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Probability.Concentration.AdaptiveVille

/-!
# Tests for the maximal inequality along an adaptive discrete process

Fair coins, each new coordinate a fair coin whatever the history, and the stake of a gambler who
doubles it on heads and loses it on tails: for every $c$, $c$ times the probability that the
stake reaches $c$ within $n$ coins is at most the initial stake $1$.

Every hypothesis is proved.
-/

namespace MathlibExtTest.Probability.AdaptiveVilleTests

open ProbabilityTheory.AdaptiveCount
open scoped ENNReal

-- A fair coin.
private noncomputable def coin : PMF Bool :=
  PMF.ofFintype (fun _ ↦ 2⁻¹) (by rw [Fintype.sum_bool]; exact ENNReal.inv_two_add_inv_two)

-- The kernel that draws a fair coin at every step.
private noncomputable def coins (n : ℕ) : (t : Fin n) → (Fin t → Bool) → PMF Bool :=
  fun _ _ ↦ coin

-- The stake: doubled on heads, lost on tails.
private noncomputable def stake : (k : ℕ) → (Fin k → Bool) → ℝ≥0∞ :=
  fun _ h ↦ ∏ j, if h j then 2 else 0

/-- Within $n$ fair coins, $c$ times the probability that the stake reaches $c$ is at most $1$. -/
example (n : ℕ) (c : ℝ≥0∞) :
    c * (historyLaw (coins n) n le_rfl).toOuterMeasure
        {h | ∃ k, ∃ hk : k ≤ n, c ≤ stake k (fun j ↦ h (Fin.castLE hk j))} ≤ 1 := by
  have h := mul_toOuterMeasure_exists_le_le (coins n) stake (fun k hk h _ ↦ by
    rw [PMF.expectENN_eq_sum, Fintype.sum_bool]
    simp only [stake, Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, coins, coin,
      PMF.ofFintype_apply, ↓reduceIte, Bool.false_eq_true, mul_zero, add_zero]
    rw [mul_comm, mul_assoc, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top,
      mul_one]) c
  simpa [stake] using h

end MathlibExtTest.Probability.AdaptiveVilleTests
