/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Omics.ZINBCompatibility

/-!
# Examples for zero-inflated negative binomial conditionals

* With both sizes one and both intercepts zero, even two equal slopes of minus one cannot
  give a shared table with positive weights and zero-inflation probabilities below one.
* The product of two unit-size, unit-mean negative binomial masses gives both factorizations
  with zero slopes and zero inflation probabilities.
-/

open ProbabilityTheory Domains.Biology.Omics

example (P : ℕ → ℕ → ℝ) (w v : ℕ → ℝ) (hw : ∀ y, 0 < w y) (hv : ∀ x, 0 < v x)
    (π ρ : ℕ → Set.Icc (0 : ℝ) 1) (hπ : ∀ y, (π y : ℝ) < 1) (hρ : ∀ x, (ρ x : ℝ) < 1)
    (hx : ∀ x y, P x y = w y * (zinbMeasure (π y) 1 (Real.exp (-y : ℝ))).real {x})
    (hy : ∀ x y, P x y = v x * (zinbMeasure (ρ x) 1 (Real.exp (-x : ℝ))).real {y}) :
    False := by
  have h := zinb_compatible_slopes_eq_zero P 1 1 0 0 (-1) (-1) zero_lt_one zero_lt_one
    w v hw hv π ρ hπ hρ (by simpa using hx) (by simpa using hy)
  exact neg_ne_zero.mpr one_ne_zero h.1

example : let w := negBinomialReal 1 1
    (∀ x, 0 < w x) ∧ ∀ x y : ℕ,
      w x * w y = w y * (zinbMeasure 0 1 (Real.exp (0 + 0 * y))).real {x} ∧
      w x * w y = w x * (zinbMeasure 0 1 (Real.exp (0 + 0 * x))).real {y} := by
  refine ⟨fun x => negBinomialReal_pos zero_lt_one zero_lt_one x, ?_⟩
  intro x y
  simp [zinbMeasure_real_singleton _ zero_lt_one zero_le_one, mul_comm]
