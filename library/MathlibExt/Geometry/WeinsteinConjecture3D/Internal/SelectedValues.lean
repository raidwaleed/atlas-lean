/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.WeinsteinConjecture3D.Internal.AnalyticLocus
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous

/-!
# Regularity of selected critical values on an interval

Let `F` be a function of a real parameter and of a point of a finite-dimensional space. A continuous
function on an interval that selects a critical value of `F (r, ·)` for each `r`, at a point where
`F` is analytic, is absolutely continuous if the partial derivatives of `F` in the parameter at the
selected points are bounded, and almost everywhere its derivative is this partial derivative.
-/

@[expose] public section

open Set Filter Topology MeasureTheory

namespace MathlibExt.Geometry.WeinsteinConjecture3D.Internal

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

/- **Regularity of a continuous selection of critical values** on an interval. If the partial
derivatives `d` of `F` in the parameter at the selected points are bounded, the selection is
absolutely continuous, and its derivative is `d` almost everywhere. The selected points need not
depend continuously on the parameter, and they may be degenerate. -/
theorem regularity_of_selection {F : ℝ × X → ℝ} {c d : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn c (Icc a b))
    (hsel : ∀ r ∈ Icc a b, ∃ x, AnalyticAt ℝ F (r, x) ∧ (∀ y, fderiv ℝ F (r, x) (0, y) = 0) ∧
      F (r, x) = c r ∧ fderiv ℝ F (r, x) (1, 0) = d r)
    {L : ℝ} (hL : ∀ r ∈ Icc a b, |d r| ≤ L) :
    AbsolutelyContinuousOnInterval c a b ∧ ∀ᵐ r : ℝ, r ∈ Ioo a b → HasDerivAt c (d r) r := by
  classical
  let f : ℝ → ℝ := fun r ↦ c (min r b)
  let d' : ℝ → ℝ := fun r ↦ if r ≤ b then d r else 0
  have hf : ∀ r ≤ b, f r = c r := fun r hr ↦ by simp only [f, min_eq_left hr]
  have hd' : ∀ r ≤ b, d' r = d r := fun r hr ↦ ite_eq_left hr
  let S : Set (ℝ × X) := {z | z.1 ∈ Icc a b ∧ AnalyticAt ℝ F z ∧ (∀ y, fderiv ℝ F z (0, y) = 0) ∧
    F z = c z.1 ∧ fderiv ℝ F z (1, 0) = d z.1}
  have h₁ : AnalyticLocus f d' S Prod.fst F (fun z ↦ fderiv ℝ F z (1, 0)) := by
    refine ⟨fun _ _ ↦ analyticAt_fst, fun z hz ↦ hz.2.1,
      fun z hz ↦ ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : X))).analyticAt _).comp
        hz.2.1.fderiv,
      fun z hz ↦ (hf _ hz.1.2).trans hz.2.2.2.1.symm,
      fun z hz ↦ (hd' _ hz.1.2).trans hz.2.2.2.2.symm, fun z hz ↦ ?_⟩
    refine ContinuousLinearMap.ext fun p ↦ ?_
    have hp : p = p.1 • ((1, 0) : ℝ × X) + (0, p.2) := by ext <;> simp
    rw [fderiv_fst]
    nth_rewrite 1 [hp]
    rw [map_add, map_smul, hz.2.2.1, add_zero]
    simp [mul_comm]
  have h₂ : Sloped f d' (Icc a b) := h₁.sloped.mono fun r hr ↦ by
    obtain ⟨x, hx⟩ := hsel r hr
    exact ⟨(r, x), ⟨hr, hx⟩, rfl⟩
  have h₃ : Sloped f d' (Ioi b) := by
    refine ⟨{Ioi b}, countable_singleton _, by simp, ?_⟩
    rintro S rfl x hx
    have h0 : ∀ y ∈ Ioi b, f y = c b := fun y hy ↦ by
      simp only [f, min_eq_right (le_of_lt hy)]
    rw [show d' x = 0 from ite_eq_right (not_le.2 hx)]
    exact (hasDerivWithinAt_const x (Ioi b) (c b)).congr h0 (h0 x hx)
  have h₄ : HasBranchSlopes f d' a := ((h₂.union h₃).mono fun r hr ↦ by
    rcases le_or_gt r b with h | h
    · exact Or.inl ⟨hr, h⟩
    · exact Or.inr h).branches
  have hfc : ContinuousOn f (Ici a) := hc.comp (continuous_id.min continuous_const).continuousOn
    fun r hr ↦ ⟨le_min hr hab, min_le_right _ _⟩
  obtain ⟨hac, hae⟩ := h₄.regularity hfc fun b' _ ↦ ⟨max L 0, fun r hr ↦ by
    rcases le_or_gt r b with h | h
    · rw [hd' r h]
      exact (hL r ⟨hr.1, h⟩).trans (le_max_left _ _)
    · rw [show d' r = 0 from ite_eq_right (not_le.2 h), abs_zero]
      exact le_max_right _ _⟩
  constructor
  · refine (hac b hab).congr fun r hr ↦ hf r ?_
    rw [uIcc_of_le hab] at hr
    exact hr.2
  · filter_upwards [hae] with r hr hrI
    have h := hr hrI.1
    rw [hd' r hrI.2.le] at h
    exact h.congr_of_eventuallyEq (eventually_of_mem (Iio_mem_nhds hrI.2) fun s hs ↦
      (hf s (le_of_lt hs)).symm)

end MathlibExt.Geometry.WeinsteinConjecture3D.Internal
