/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.Internal.HyperbolicEquations.NetEdge
public import MathlibExt.GroupTheory.TreeAction.Internal.Cocycle

/-!
# Conjugating vertex subgroups to the chosen representatives
-/

@[expose] public section

open MathlibExt.GroupTheory.Shortening.Internal

open Set Filter MulAction

namespace MathlibExt.GroupTheory.TreeAction.Internal

open Approx

variable {G X : Type*} [Group G] {A : Subgroup G} [MulAction A X]

namespace SectionOf

variable (s : SectionOf A X) {N : Approx G}

-- Transport a subgroup of the vertex stabilizer to the chosen representative.
theorem conj_le (x : X) {E : Subgroup G} (h : E ≤ vertex A x) :
    E.map (MulAut.conj (s.t x : G)⁻¹).toMonoidHom ≤ (s.ix x).val := by
  have he : (s.t x)⁻¹ • x = s.r x := inv_smul_eq_iff.mpr (s.back x).symm
  change _ ≤ vertex A (s.r x)
  rw [← he, vertex_conj]
  exact Subgroup.map_mono h

end SectionOf

end MathlibExt.GroupTheory.TreeAction.Internal
