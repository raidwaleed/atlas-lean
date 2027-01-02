/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.MeasureTheory.TwoPointSections

/-! # Tests for ordered Borel graphs -/

open Set TwoPointSections

/-- An empty projection does not require an inhabitant for either function. -/
example : ∃ f g : (∅ : Set ℝ) → ℝ, Measurable f ∧ Measurable g ∧ ∀ x, f x ≤ g x := by
  have h := (ordered_borel_graphs ∅ MeasurableSet.empty (by simp)).2
  rw [image_empty] at h
  obtain ⟨f, g, hf, hg, hle, _⟩ := h
  exact ⟨f, g, hf, hg, hle⟩

/-- At a single abscissa the ordered graphs recover both prescribed ordinates, even when
the two coincide. -/
example (x a b : ℝ) (hab : a ≤ b) :
    let G : Set (ℝ × ℝ) := {(x, b), (x, a)}
    let S := Prod.fst '' G
    ∃ f g : S → ℝ, Measurable f ∧ Measurable g ∧ ∀ z, f z = a ∧ g z = b := by
  intro G S
  have hG : MeasurableSet G := ((finite_singleton (x, a)).insert (x, b)).measurableSet
  obtain ⟨_, f, g, hf, hg, hle, hgraph⟩ := ordered_borel_graphs G hG (by
    simp only [G, mem_insert_iff, mem_singleton_iff, Prod.mk.injEq]
    grind)
  refine ⟨f, g, hf, hg, fun z => ?_⟩
  have hx : z.val = x := by simpa [S, G] using (show z.val ∈ Prod.fst '' G from z.property)
  have h (y : ℝ) : y = b ∨ y = a ↔ f z = y ∨ g z = y := by
    have he : (z.val, y) ∈ G ↔ (z.val, y) ∈ (range fun u : S => (u.val, f u)) ∪
        (range fun u : S => (u.val, g u)) := Set.ext_iff.mp hgraph _
    simp only [mem_union, mem_range, Prod.mk.injEq, Subtype.coe_inj, exists_eq_left] at he
    simpa [G, hx] using he
  have ha := h a
  have hb := h b
  have hf' := h (f z)
  have hg' := h (g z)
  have := hle z
  grind
