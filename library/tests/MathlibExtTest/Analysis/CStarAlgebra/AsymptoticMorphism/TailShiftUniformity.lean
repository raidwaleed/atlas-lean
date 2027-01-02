/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
import MathlibExt.Analysis.CStarAlgebra.AsymptoticMorphism.TailShiftUniformity

/-! # Signed displacements and uniform continuity on a ray -/

open Filter

example {f : ℝ → ℝ} (hf : Continuous f)
    (h : ∀ r ∈ Set.Ioo (0 : ℝ) 1, ∀ᶠ t in atTop, dist (f (t + r)) (f t) ≤ 1) :
    ∃ ρ > 0, ∀ᶠ t in atTop, dist (f (t - ρ / 2)) (f t) ≤ 1 + 1 := by
  obtain ⟨ρ, hρ, htail⟩ :=
    AsymptoticTime.eventually_uniform_translation_bound hf zero_lt_one h
  refine ⟨ρ, hρ, htail.mono fun t ht => ?_⟩
  rw [sub_eq_add_neg]
  exact ht (-(ρ / 2)) (by
    rw [abs_neg, abs_of_pos (half_pos hρ)]
    exact half_lt_self hρ)

example {E : Type*} [PseudoMetricSpace E] {f : ℝ → E} (hf : Continuous f) (a : ℝ)
    (h : ∀ ε > 0, ∃ δ > 0, ∀ r ∈ Set.Ioo (0 : ℝ) δ,
      ∀ᶠ t in atTop, dist (f (t + r)) (f t) ≤ ε) :
    UniformContinuousOn f (Set.Ici a) := by
  apply AsymptoticTime.uniformContinuousOn_Ici_of_eventually_uniform_translation_bound hf a
  intro ε hε
  obtain ⟨δ, hδ, hd⟩ := h (ε / 2) (half_pos hε)
  simpa only [add_halves] using AsymptoticTime.eventually_uniform_translation_bound hf hδ hd
