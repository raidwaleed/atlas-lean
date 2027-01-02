/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Complex.HerglotzNevanlinnaRepresentation

/-!
# Tests for real-line representing data
-/

open MathlibExt.Analysis.Complex MeasureTheory UpperHalfPlane

-- The zero measure is allowed, but a real constant is not a strict self-map.
example : HasHerglotzNevanlinnaRepresentation id 0 1 0 := by
  refine ⟨⟨differentiableOn_id, fun _ hz ↦ hz⟩, zero_le_one, ?_, ?_⟩ <;> simp

example : ¬ HasHerglotzNevanlinnaRepresentation (fun _ ↦ 0) 0 0 0 := by
  intro h
  have : 0 < (0 : ℂ).im := h.1.2 (show Complex.I ∈ upperHalfPlaneSet from
    show 0 < Complex.I.im by simp)
  simp at this

-- At a unit atom at `1` the compensator cancels the real constant `1/2`.
example {F : ℂ → ℂ} (hF : IsHerglotzNevanlinna F) :
    HasHerglotzNevanlinnaRepresentation F (1 / 2) 0 (Measure.dirac 1) ↔
      ∀ z ∈ upperHalfPlaneSet, F z = 1 / (1 - z) := by
  rw [hasHerglotzNevanlinnaRepresentation_iff]
  have h := (isHerglotzNevanlinna_iff F).mp hF
  constructor
  · rintro ⟨-, -, hK⟩ z hz
    simpa [one_add_one_eq_two] using (hK z hz).2.2.2
  · intro hK
    refine ⟨le_rfl, integrable_dirac (by simp), fun z hz ↦
      ⟨(h z hz).1, (h z hz).2, integrable_dirac (by simp), ?_⟩⟩
    simp [hK z hz, one_add_one_eq_two]
