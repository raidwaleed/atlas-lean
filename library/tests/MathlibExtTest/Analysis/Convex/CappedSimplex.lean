/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Convex.CappedSimplex

open Set MathlibExt

/-- When all costs tie, the attained minimum is the common cost times the prescribed mass. -/
example (d r : ℕ) (hd : 1 ≤ d) (hr : r ≤ d) (t : ℝ) :
    IsLeast ((fun p ↦ ∑ i, t * p i) ''
      {p : Fin d → ℝ | (∀ i, p i ∈ Icc 0 1) ∧ ∑ i, p i = (r : ℝ)}) (r * t) := by
  obtain ⟨_, hmin, _⟩ := capped_simplex_min_hull_extreme d r hd hr
  obtain ⟨S, hS, _, hm⟩ := hmin (fun _ ↦ t)
  simpa only [Finset.sum_const, hS, nsmul_eq_mul] using hm

/-- At total zero, the empty subset gives the only feasible vector. -/
example (d : ℕ) (hd : 1 ≤ d) :
    {p : Fin d → ℝ | (∀ i, p i ∈ Icc 0 1) ∧ ∑ i, p i = 0} = {0} := by
  obtain ⟨_, _, hull, _⟩ := capped_simplex_min_hull_extreme d 0 hd (Nat.zero_le d)
  simpa [Finset.card_eq_zero, Pi.zero_def] using hull

/-- At full total, there is just one extreme point, the all-ones vector. -/
example (d : ℕ) (hd : 1 ≤ d) :
    {p : Fin d → ℝ | (∀ i, p i ∈ Icc 0 1) ∧ ∑ i, p i = (d : ℝ)}.extremePoints ℝ = {1} := by
  obtain ⟨_, _, _, hext⟩ := capped_simplex_min_hull_extreme d d hd le_rfl
  have hall (S : Finset (Fin d)) : S.card = d ↔ S = Finset.univ :=
    ⟨fun h ↦ S.eq_univ_of_card (by simpa using h), fun h ↦ by simp [h]⟩
  simpa [hall, Pi.one_def] using hext
