/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Fourier.IntegrableUniqueness

/-! # Tests for uniqueness at angular frequencies -/

open AngularFourier MeasureTheory
open scoped InnerProductSpace

/-- The vanishing criterion accepts the negative angular phase without a `2π` factor. -/
example {n : ℕ} (hn : 1 ≤ n) (f : EuclideanSpace ℝ (Fin n) → ℂ) (hf : Integrable f)
    (h : ∀ ξ, (∫ x, f x * Complex.exp (-Complex.I * (⟪x, ξ⟫_ℝ : ℂ))) = 0) :
    f =ᵐ[volume] 0 := by
  apply (zero_transform_and_ae hn hf).1
  intro ξ
  rw [fourier_eq_integral]
  simpa only [Complex.ofReal_neg, neg_mul, mul_neg, mul_comm] using h ξ

local notation "V" => EuclideanSpace ℝ (Fin 1)

/-- A singleton spike has zero transform but is not the zero function. -/
example :
    let f := ({0} : Set V).indicator (fun _ => (1 : ℂ))
    f 0 ≠ 0 ∧ f =ᵐ[volume] 0 := by
  intro f
  have hf : Integrable f := by
    apply (integrable_indicator_iff (measurableSet_singleton _)).mpr
    exact integrableOn_singleton (hx := by simp)
  have hz (ξ : V) : fourier f ξ = fourier 0 ξ := by
    rw [fourier_eq_integral, fourier_eq_integral]
    apply integral_congr_ae
    have h : ∀ᵐ x : V ∂volume, x ≠ 0 := by simp [ae_iff]
    filter_upwards [h] with x hx
    simp [f, hx]
  exact ⟨by simp [f], (zero_transform_and_ae le_rfl hf).2 0 (integrable_zero _ _ _) hz⟩
