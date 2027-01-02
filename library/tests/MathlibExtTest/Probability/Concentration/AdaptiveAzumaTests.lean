/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Probability.Concentration.AdaptiveAzuma

/-!
# Tests for the Azuma–Hoeffding inequality along an adaptive discrete process

For $n$ fair coins, each new coordinate a fair coin whatever the history, the number of heads $N$
satisfies $\Pr[|N - n/2| \ge \varepsilon] \le 2 e^{-2 \varepsilon^2 / n}$ for every
$\varepsilon \ge 0$.

The example assumes $\varepsilon \ge 0$; every other hypothesis is proved.
-/

namespace MathlibExtTest.Probability.AdaptiveAzumaTests

open ProbabilityTheory.AdaptiveCount Finset Real
open scoped ENNReal

-- A fair coin.
private noncomputable def coin : PMF Bool :=
  PMF.ofFintype (fun _ ↦ 2⁻¹) (by rw [Fintype.sum_bool]; exact ENNReal.inv_two_add_inv_two)

-- The kernel that draws a fair coin at every step.
private noncomputable def coins (n : ℕ) : (t : Fin n) → (Fin t → Bool) → PMF Bool :=
  fun _ _ ↦ coin

-- The number of heads minus half the length.
private noncomputable def heads : (k : ℕ) → (Fin k → Bool) → ℝ :=
  fun k h ↦ (∑ j, if h j then (1 : ℝ) else 0) - k / 2

-- One more coin changes the number of heads minus half the length by one half.
private theorem heads_snoc (k : ℕ) (h : Fin k → Bool) (x : Bool) :
    heads (k + 1) (Fin.snoc h x) = heads k h + (if x then 1 else 0) - 1 / 2 := by
  simp only [heads, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
  push_cast
  ring

-- The number of heads minus half the length is a martingale.
private theorem isMartingale_heads (n : ℕ) : IsMartingale (coins n) heads := by
  rw [isMartingale_iff]
  intro k hk h _
  refine ⟨Summable.of_finite, ?_⟩
  rw [tsum_fintype, Fintype.sum_bool, heads_snoc, heads_snoc]
  simp only [coins, coin, PMF.ofFintype_apply, ↓reduceIte, Bool.false_eq_true,
    ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  ring

/-- For $\varepsilon \ge 0$, the number of heads of $n$ fair coins is at distance at least
$\varepsilon$ from $n/2$ with probability at most $2 e^{-2\varepsilon^2/n}$. -/
example (n : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    (historyLaw (coins n) n le_rfl).toOuterMeasure
        {h | ε ≤ |heads n h - heads 0 Fin.elim0|} ≤
      2 * ENNReal.ofReal (exp (-2 * ε ^ 2 / n)) := by
  have h := toOuterMeasure_abs_ge_le (coins n) (isMartingale_heads n) (fun _ ↦ 1)
    (fun k hk h _ ↦ ⟨heads k h - 1 / 2, heads k h + 1 / 2, by norm_num, fun x _ ↦ by
      rw [heads_snoc]
      cases x <;> constructor <;> norm_num <;> linarith⟩) hε
  simpa using h

end MathlibExtTest.Probability.AdaptiveAzumaTests
