/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.StatisticalGenetics.HeritabilityBias
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for `Domains.Biology.StatisticalGenetics.HeritabilityBias`

1. Positive nonzero tests (`test_heritability_bias_positive`, `test_heritability_bias_at_zero`):
   - For $\psi = 2, \sigma = 1$ ($a = 2 > 0$), verifies strict positivity of `truncationBias 2 1`,
     the Steinsaltz–Dahl–Wachter upper bound
     $\frac{1}{4\sqrt{2\pi}} e^{-2}$, and the strict comparison
     `truncationBias 2 1 / Φ 2 < discardingBias 2 1`.
   - For $\psi = 0, \sigma = 3$, verifies the exact values
     `truncationBias 0 3 = 3 / √(2π)` and `discardingBias 0 3 = 2 * truncationBias 0 3`.
2. Genuine negative boundary test (`test_boundary_zero_sigma_breaks_strict_positivity`):
   - Drops only `0 < σ` (taking $\psi = 1 > 0, \sigma = 0$), where `truncationBias 1 0 = 0` and
     `discardingBias 1 0 = 0`, violating both `0 < truncationBias ψ σ` and
     `truncationBias ψ σ / Φ a < discardingBias ψ σ`.
-/

open MeasureTheory ProbabilityTheory
open WantedExt.Biology.HeritabilityBiasWanted

namespace DomainsTest.Biology.StatisticalGenetics.HeritabilityBias

/-- Positive nonzero test for $\psi = 2, \sigma = 1$: truncation bias is strictly positive,
bounded above by $\frac{1}{4\sqrt{2\pi}} e^{-2}$, and strictly smaller than
$\Phi(2) \cdot \mathrm{discardingBias}(2, 1)$. -/
theorem test_heritability_bias_positive :
    0 < truncationBias 2 1 ∧
      truncationBias 2 1 ≤ 1 / (Real.sqrt (2 * Real.pi) * 4) * Real.exp (-2) ∧
      truncationBias 2 1 / cdf (gaussianReal 0 1) 2 < discardingBias 2 1 := by
  have h := heritability_bias_truncation_discarding 2 1 (by norm_num) one_pos
  have h2 : (2 : ℝ) / 1 = 2 := by norm_num
  have hpos := h.2.1 (by norm_num)
  have hstrict := h.2.2.2.2.2.2.2 (by norm_num)
  refine ⟨hpos.1, ?_, ?_⟩
  · convert hpos.2 using 2 <;> norm_num
  · simpa [h2] using hstrict

/-- Positive nonzero test at $\psi = 0, \sigma = 3$: exact values and doubling of bias under
discarding. -/
theorem test_heritability_bias_at_zero :
    truncationBias 0 3 = 3 / Real.sqrt (2 * Real.pi) ∧
      discardingBias 0 3 = 2 * truncationBias 0 3 := by
  have h := heritability_bias_truncation_discarding 0 3 le_rfl (by norm_num)
  exact ⟨h.2.2.1 rfl, (h.2.2.2.2.2.2.1 rfl).2⟩

/-- Genuine negative boundary test: dropping only `0 < σ` (keeping `0 < ψ = 1`) collapses both
biases to `0`, falsifying both `0 < truncationBias 1 0` and
`truncationBias 1 0 / Φ (1 / 0) < discardingBias 1 0`. -/
theorem test_boundary_zero_sigma_breaks_strict_positivity :
    ¬ (0 < truncationBias 1 0) ∧
      ¬ (truncationBias 1 0 / cdf (gaussianReal 0 1) (1 / 0) < discardingBias 1 0) := by
  have ht : truncationBias 1 0 = 0 := by
    simp [truncationBias]
  have hd : discardingBias 1 0 = 0 := by
    simp [discardingBias, cond_univ]
  rw [ht, hd]
  norm_num

end DomainsTest.Biology.StatisticalGenetics.HeritabilityBias
