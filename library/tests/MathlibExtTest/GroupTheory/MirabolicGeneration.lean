/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.MirabolicGeneration

/-! # The determinant correspondence for positive matrix sizes -/

open Matrix MathlibExt

variable (R : Type*) [CommRing R]

-- Specialize to n by n matrices, retaining both directions and the criterion for the top subgroup.
example (n : ℕ) (hn : 0 < n) :
    let S := (SpecialLinearGroup.toGL : SpecialLinearGroup (Fin n) R →* GL (Fin n) R).range
    let d := GeneralLinearGroup.det (n := Fin n) (R := R)
    (∃ e : Subgroup Rˣ ≃o Set.Ici S,
      (∀ D, (e D).val = D.comap d) ∧ (∀ H, e.symm H = H.val.map d)) ∧
    ∀ H : Subgroup (GL (Fin n) R), S ≤ H → (H = ⊤ ↔ ∀ u : Rˣ, ∃ g ∈ H, d g = u) :=
  @determinant_subgroup_correspondence (Fin n) R _ _ ⟨⟨0, hn⟩⟩ _

-- In size one the inverse sends each determinant preimage back to the original subgroup.
example (D : Subgroup Rˣ) :
    let d := GeneralLinearGroup.det (n := Fin 1) (R := R)
    (D.comap d).map d = D := by
  obtain ⟨e, he, hi⟩ := (determinant_subgroup_correspondence (Fin 1) R).1
  dsimp only
  rw [← he D, ← hi, e.symm_apply_apply]
