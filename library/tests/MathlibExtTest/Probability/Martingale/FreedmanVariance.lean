/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Probability.Martingale.FreedmanVariance

/-!
# Tests for Freedman's inequality with the predictable quadratic variation inside the bound

The examples take a probability space with a filtration:

* a constant process has zero predictable quadratic variation;
* for a martingale with absolute jumps bounded by $1$, $n\ge1$, $0<\delta\le1$, $L=\log(1/\delta)$
  and $\epsilon=n$, the probability that $|M_n-M_0|$ reaches
  $2\sqrt2\sqrt{V_nL}+2\sqrt{nL}+2L$ is at most $2\delta$;
* for a supermartingale with absolute jumps bounded by $c$ and $0<\epsilon\le nc^2$, the
  one-sided bound at $\delta=1$ is $\log_2(n c^2/\epsilon)+1$.
-/

namespace MeasureTheory.Freedman.FreedmanVarianceTest

open MeasureTheory Real

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℕ mΩ}

/-- A constant process has zero predictable quadratic variation. -/
example (n : ℕ) (ω : Ω) :
    predictableQuadraticVariation μ ℱ (fun _ _ ↦ (0 : ℝ)) n ω = 0 := by
  simp [predictableQuadraticVariation]

/-- For a martingale with absolute jumps bounded by $1$, $n\ge1$, $0<\delta\le1$ and $\epsilon=n$,
the two-sided deviation bound is $2\delta$. -/
example {M : ℕ → Ω → ℝ} (hM : Martingale M ℱ μ)
    (hbd : ∀ k, ∀ᵐ ω ∂μ, |M (k + 1) ω - M k ω| ≤ 1) {n : ℕ} (hn : 1 ≤ n) {δ : ℝ} (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) :
    μ.real {ω | 2 * √2 * √(predictableQuadraticVariation μ ℱ M n ω * log (1 / δ)) +
      2 * √(n * log (1 / δ)) + 2 * 1 * log (1 / δ) ≤ |M n ω - M 0 ω|} ≤ 2 * δ := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h := measureReal_le_abs_sub_le hM zero_le_one hbd hδ hδ1 hn' (le_of_eq (by ring))
  have hJ : logb 2 (n * 1 ^ 2 / n) = 0 := by
    rw [one_pow, mul_one, div_self hn'.ne', logb_one]
  rw [hJ] at h
  simpa using h

/-- For a supermartingale with absolute jumps bounded by $c$, $0<\epsilon\le nc^2$ and $\delta=1$,
the one-sided probability bound $\log_2(n c^2/\epsilon)+1$ is at least $1$. -/
example {M : ℕ → Ω → ℝ} (hM : Supermartingale M ℱ μ) {c : ℝ} (hc : 0 ≤ c)
    (hbd : ∀ k, ∀ᵐ ω ∂μ, |M (k + 1) ω - M k ω| ≤ c) {n : ℕ} {ε : ℝ} (hε : 0 < ε)
    (hεn : ε ≤ n * c ^ 2) :
    μ.real {ω | 2 * √2 * √(predictableQuadraticVariation μ ℱ M n ω * log (1 / 1)) +
      2 * √(ε * log (1 / 1)) + 2 * c * log (1 / 1) ≤ M n ω - M 0 ω} ≤
      (logb 2 (n * c ^ 2 / ε) + 1) * 1 :=
  measureReal_le_sub_le hM hc hbd one_pos le_rfl hε hεn

end MeasureTheory.Freedman.FreedmanVarianceTest
