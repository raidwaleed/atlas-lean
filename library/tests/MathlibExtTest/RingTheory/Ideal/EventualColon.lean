/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RingTheory.Ideal.EventualColon

-- A square-zero ideal need not contain a regular element. The chain starts at the ideal
-- itself, but its positive-index union contains the whole ring already at index two.
example {R : Type*} [CommRing R] [IsNoetherianRing R] (I : Ideal R) (hI : I ^ 2 = ⊥) :
    let C := fun k : ℕ ↦ (I ^ (k + 1)).colon (I ^ k : Ideal R)
    C 0 = I ∧ ∃ N : ℕ, ∀ k ≥ N, C k = ⊤ := by
  intro C
  obtain ⟨h0, N, hN⟩ := EventualColon.stable_power_colons I
  refine ⟨h0, N, fun k hk ↦ ?_⟩
  apply Submodule.coe_eq_univ.mp
  rw [hN k hk]
  apply Set.eq_univ_of_forall
  intro x
  refine Set.mem_iUnion.mpr ⟨1, ?_⟩
  change x ∈ (I ^ 3).colon (I ^ 2 : Ideal R)
  rw [hI, Submodule.colon_bot]
  exact Submodule.mem_top
