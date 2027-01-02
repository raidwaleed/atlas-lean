/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.TranslationMixtures

open MeasureTheory TranslationMixtures Set
open scoped NNReal RealInnerProductSpace

variable (μ : Measure ℝ) [IsProbabilityMeasure μ]

-- Opposite shifts of equal weight cannot cancel, even if the law has no mean.
example : (∑ i : Bool, (1 : ℝ≥0) • μ.map (· + if i then 1 else -1)) ≠
    (∑ _ : Bool, (1 : ℝ≥0)) • μ := by
  intro h
  have e := (fixed_law_iff_zero_shifts μ (fun i : Bool => if i then 1 else -1)
    (fun _ => 1)).1.mp h true zero_lt_one
  exact one_ne_zero e

-- Zero-weight outliers are unconstrained, even when a positive-weight term is present.
example (a : ℝ) :
    (∑ i : Bool, (if i then 1 else 0 : ℝ≥0) • μ.map (· + if i then 0 else a)) = μ := by
  have h := (fixed_law_iff_zero_shifts μ (fun i : Bool => if i then 0 else a)
    (fun i => if i then 1 else 0)).1.mpr (by intro i; cases i <;> simp)
  rw [show (∑ i : Bool, (if i then 1 else 0 : ℝ≥0)) = 1 by simp, one_smul] at h
  exact h

-- Even with zero tolerance the zero kernel gives no normalized law.
example {q n : ℕ} (s₀ b : EuclideanSpace ℝ (Fin q)) (s : Fin n → EuclideanSpace ℝ (Fin q)) :
    ¬ ∃ c : ℝ≥0, IsProbabilityMeasure
      (c • ∑ i with 0 < (0 : ℝ≥0), (0 : ℝ≥0) • μ.map (· - ⟪b, s i - s₀⟫)) := by
  have h := (fixed_slope_kernel_adjustment s₀ s 0 le_rfl (fun _ => 0) (by simp)
    (fun _ => 0) b).2 (fun _ => μ) (fun _ => 0) μ (by simp)
  exact (h.2.1 (by simp)).2.2.2

-- The affine model gives the target at each retained index, not just after mixing.
example {q n : ℕ} (s₀ b : EuclideanSpace ℝ (Fin q)) (s : Fin n → EuclideanSpace ℝ (Fin q))
    {ε : ℝ} (hε : 0 ≤ ε) (K : ℝ → ℝ≥0) (hK : Function.support K ⊆ Icc 0 ε)
    (i : Fin n) (hi : 0 < K ‖s i - s₀‖) :
    (μ.map (⟪b, s i - s₀⟫ + ·)).map (· - ⟪b, s i - s₀⟫) = μ := by
  let g := fun x => ⟪b, x - s₀⟫
  let P := fun x => μ.map (g x + ·)
  have h := (fixed_slope_kernel_adjustment s₀ s ε hε K hK (fun _ => 0) b).2 P g μ
    (fun _ _ => rfl)
  simpa [P, g] using h.2.2 0 b (by simp [g]) i hi
