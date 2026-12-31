/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.FreeByCyclic.TwistedConjugacy
import MathlibExt.GroupTheory.FreeGroup.ConjugacySeparable

/-!
# Tests for the criterion on twisted conjugacy classes

For an inner automorphism the twisted conjugacy classes are translates of conjugacy classes, so the
criterion follows from the conjugacy separability of free groups.
-/

namespace MathlibExtTest.GroupTheory.FreeByCyclic.TwistedConjugacy

open MathlibExt.GroupTheory.KourovkaNotebookShared (IsConjugacySeparable)

example {ι : Type} [Finite ι] (c : FreeGroup ι) : IsConjugacySeparable
    (FreeGroup ι ⋊[zpowersHom _ (MulAut.conj c)] Multiplicative ℤ) := by
  apply FreeGroup.isConjugacySeparable_semidirectProduct_of_twisted
  intro k _ x y h
  have e (w z : FreeGroup ι) : w * x * (((MulAut.conj c) ^ k) w)⁻¹ * z =
      w * (x * c ^ k) * w⁻¹ * (z⁻¹ * c ^ k)⁻¹ := by
    rw [← map_zpow, MulAut.conj_apply]; group
  obtain ⟨w, hw⟩ := isConj_iff.mp (FreeGroup.isConjugacySeparable ι (x * c ^ k) (y * c ^ k)
    fun N hN hf => (h N hN hf).imp fun w hw => by rwa [e, inv_inv] at hw)
  refine ⟨w, ?_⟩
  rw [← mul_inv_eq_one, e, inv_inv, hw, mul_inv_cancel]

end MathlibExtTest.GroupTheory.FreeByCyclic.TwistedConjugacy
