/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.RandomSubsequence
import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-! # Random subsequences with partial information and exceptional samples -/

open Filter MathlibExt MeasureTheory
open scoped ENNReal Topology

/-- Only the first coordinate is observed. Depending on its parity, the even or the odd
terms vanish, while the other terms may grow without bound. -/
example (μ : Measure (ℕ × ℕ)) [IsProbabilityMeasure μ] (v : EuclideanSpace ℝ (Fin 2)) :
    let X := fun (n : ℕ) (w : ℕ × ℕ) ↦ if n % 2 = w.1 % 2 then 0 else (n : ℝ) • v
    let G := MeasurableSpace.comap (Prod.fst : ℕ × ℕ → ℕ) inferInstance
    ∃ (τ : ℕ → ℕ × ℕ → ℕ) (Y : ℕ × ℕ → EuclideanSpace ℝ (Fin 2)),
      (∀ w, StrictMono (fun k ↦ τ k w)) ∧ (∀ k, Measurable[G] (τ k)) ∧ Measurable[G] Y ∧
      (∀ k, Measurable[G] (fun w ↦ X (τ k w) w)) ∧
      ∀ᵐ w ∂μ, Tendsto (fun k ↦ X (τ k w) w) atTop (𝓝 (Y w)) := by
  intro X
  refine measurable_random_subsequence μ _ 2 X measurable_fst.comap_le ?_ ?_
  · intro n
    have h : Measurable (fun a : ℕ ↦ if n % 2 = a % 2 then 0 else (n : ℝ) • v) :=
      measurable_from_nat
    exact h.comp (comap_measurable Prod.fst)
  · refine ae_of_all μ fun w ↦ lt_of_le_of_lt (liminf_le_of_frequently_le' ?_) ENNReal.zero_lt_top
    refine frequently_atTop.mpr fun n ↦ ⟨2 * n + w.1, by omega, ?_⟩
    simp [X, show (2 * n + w.1) % 2 = w.1 % 2 by omega]

/-- With all mass at `false`, even the indices at the exceptional point `true` increase. -/
example (v : EuclideanSpace ℝ (Fin 1)) :
    let X := fun (n : ℕ) (w : Bool) ↦ if w then (n : ℝ) • v else 0
    ∃ (τ : ℕ → Bool → ℕ) (Y : Bool → EuclideanSpace ℝ (Fin 1)),
      StrictMono (fun k ↦ τ k true) ∧
      Tendsto (fun k ↦ X (τ k false) false) atTop (𝓝 (Y false)) := by
  intro X
  obtain ⟨τ, Y, hτ, _, _, _, h⟩ := measurable_random_subsequence (Measure.dirac false)
    inferInstance 1 X le_rfl (fun _ ↦ measurable_of_finite _) (by simp [ae_dirac_eq, X])
  exact ⟨τ, Y, hτ true, by simpa only [ae_dirac_eq, eventually_pure] using h⟩
