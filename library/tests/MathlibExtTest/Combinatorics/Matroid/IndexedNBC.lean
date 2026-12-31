/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Matroid.IndexedNBC

/-!
# Tests for indexed broken circuit facets
-/

namespace MathlibExtTest.IndexedNBCTests

open IndexedNBC Module Set

/-- With no coordinates the empty facet yields a basis with no vectors. -/
example (L : Submodule ℂ (Fin 0 → ℂ)) (w : Equiv.Perm (Fin 0)) :
    Maximal (· ∈ faces L w) ∅ ∧ Nonempty (Basis (Fin 0) ℂ (Dual ℂ L)) := by
  obtain ⟨_, _, basis, empty⟩ := facet_basis L w (fun i => Fin.elim0 i)
  have hf := (empty rfl ∅).mpr rfl
  obtain ⟨_, _, b, _⟩ := basis ∅ hf
  exact ⟨hf, by simpa using (Nonempty.intro b)⟩

/-- Equal nonzero forms at distinct positions constitute a circuit. In either order,
the later index is forbidden even though its form is identical to the earlier one. -/
example {n : ℕ} (L : Submodule ℂ (Fin n → ℂ)) (w : Equiv.Perm (Fin n))
    (hn : ∀ i, coord L i ≠ 0) (i j : Fin n) (hlt : w i < w j) (he : coord L i = coord L j) :
    ∃ F, Maximal (· ∈ faces L w) F ∧ j ∉ F := by
  have hc : (coordinateMatroid L).IsCircuit {i, j} := by
    rw [Matroid.isCircuit_iff_forall_ssubset, Matroid.dep_iff]
    refine ⟨⟨?_, subset_univ _⟩, ?_⟩
    · intro hi
      have ind : LinearIndepOn ℂ (coord L) {i, j} := hi
      exact hlt.ne (congrArg w (ind.injOn (by simp) (by simp) he))
    · intro S hS
      rcases subset_pair_iff_eq.mp hS.1 with rfl | rfl | rfl | rfl
      · exact linearIndepOn_empty ℂ (coord L)
      · exact (linearIndepOn_singleton_iff ℂ).mpr (hn i)
      · exact (linearIndepOn_singleton_iff ℂ).mpr (hn j)
      · exact (hS.2 Subset.rfl).elim
  obtain ⟨F, hF⟩ := (facet_basis L w hn).2.1
  refine ⟨F, hF, fun hj => hF.prop _ hc i (by simp) ?_ ?_⟩
  · simp [hlt.le]
  · exact sdiff_singleton_subset_iff.mpr (insert_subset (mem_insert _ _)
      (singleton_subset_iff.mpr (mem_insert_of_mem _ hj)))

end MathlibExtTest.IndexedNBCTests
