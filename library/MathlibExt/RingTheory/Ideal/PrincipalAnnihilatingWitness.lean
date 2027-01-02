/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.Ideal.Maps

/-! # Principal witnesses for annihilating ideals -/

namespace Ideal

/-- In a commutative ring with identity, an ideal $I$ (possibly zero) has nonzero
annihilator iff $I(Ra)=0$ for some $a\ne 0$, and equivalently iff $IJ=0$ for some
nonzero ideal $J$.

Source: [M. Behboodi and Z. Rakeei, *The Annihilating-Ideal Graph of Commutative Rings I*
(arXiv:0808.3187v2 (2011), §0, definition of an annihilating ideal; §1, opening paragraph
and proof of Lemma 1.10)][behboodi2011annihilating]. -/
public lemma annihilator_ne_bot_iff {R : Type*} [CommRing R] (I : Ideal R) :
    (I.annihilator ≠ ⊥ ↔ ∃ a : R, a ≠ 0 ∧ I * span {a} = ⊥) ∧
    (I.annihilator ≠ ⊥ ↔ ∃ J : Ideal R, J ≠ ⊥ ∧ I * J = ⊥) := by
  have h (J : Ideal R) : I * J = ⊥ ↔ J ≤ I.annihilator := by
    rw [mul_comm]
    exact Submodule.le_annihilator_iff.symm
  simp_rw [h, span_singleton_le_iff_mem]
  constructor
  · rw [Submodule.ne_bot_iff]
    exact exists_congr fun _ ↦ and_comm
  · exact ⟨fun hI ↦ ⟨_, hI, le_rfl⟩, fun ⟨_, hJ, hle⟩ ↦ ne_bot_of_le_ne_bot hJ hle⟩

end Ideal
