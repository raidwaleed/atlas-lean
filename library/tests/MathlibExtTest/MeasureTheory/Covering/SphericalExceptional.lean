/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic.NormNum
import MathlibExt.MeasureTheory.Covering.SphericalExceptional

/-! # Spherical covers from local integrability -/

open Filter MathlibExt MeasureTheory Metric Set
open scoped Topology ENNReal

/-- The packaged local integrability hypothesis suffices, including at fractional exponents. -/
example (n : ℕ) (s : ℝ) (hs : 0 < s) (hsn : s < n) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (hf : LocallyIntegrable f volume) :
    let E := {x | 0 < limsup (fun r : ℝ ↦
      ENNReal.ofReal ((∫ y in ball x r, |f y|) / r ^ s)) (𝓝[>] 0)}
    ∀ ε δ : ℝ, 0 < ε → 0 < δ →
      ∃ (c : ℕ → EuclideanSpace ℝ (Fin n)) (r : ℕ → ℝ), (∀ j, 0 ≤ r j ∧ r j ≤ δ) ∧
        E ⊆ ⋃ j, ball (c j) (r j) ∧ (∑' j, ENNReal.ofReal ((r j) ^ s)) < ENNReal.ofReal ε := by
  apply spherical_exceptional_null n s hs hsn f hf.aestronglyMeasurable.aemeasurable
  intro K hK
  simpa only [Real.norm_eq_abs] using (hasFiniteIntegral_iff_norm f).mp
    (hf.integrableOn_isCompact hK).2

/-- The constant one on the plane is locally but not globally integrable.
For exponent one the cost is the sum of the radii. -/
example (ε δ : ℝ) (hε : 0 < ε) (hδ : 0 < δ) :
    let V := EuclideanSpace ℝ (Fin 2)
    let E := {x : V | 0 < limsup (fun r : ℝ ↦
      ENNReal.ofReal ((∫ _ in ball x r, (1 : ℝ)) / r)) (𝓝[>] 0)}
    ∃ (c : ℕ → V) (r : ℕ → ℝ), (∀ j, 0 ≤ r j ∧ r j ≤ δ) ∧
      E ⊆ ⋃ j, ball (c j) (r j) ∧ (∑' j, ENNReal.ofReal (r j)) < ENNReal.ofReal ε := by
  have h := spherical_exceptional_null 2 1 zero_lt_one (by norm_num) (fun _ ↦ 1)
    aemeasurable_const (fun K hK ↦ by simpa using (hK.measure_lt_top (μ := volume))) ε δ hε hδ
  simpa only [abs_one, Real.rpow_one] using h
